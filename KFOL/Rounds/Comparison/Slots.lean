module

public import KFOL.Rounds.Comparison.Average

/-! # Encoding the unit cube by a probability vector

The distinguished slot carries half the mass. The two slots for a variable
share one equal part of the remaining mass in the proportions z and 1 - z.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Comparison
open GameTheory.Math.Probability

universe u
variable {V : Type u}

abbrev Slot (V : Type u) := Option (V × Bool)

namespace Slot

def pos (a : V) : Slot V := some (a,true)
def neg (a : V) : Slot V := some (a,false)

def scale (V : Type u) [Fintype V] : ℝ := 2 * Fintype.card V

def hit [DecidableEq V] (a x : Slot V) : ℤ := if x = a then 1 else 0

def InCube (z : V → ℝ) : Prop := ∀ a, 0 ≤ z a ∧ z a ≤ 1

variable [Fintype V]

theorem expect_hit [DecidableEq V] (μ : PMF (Slot V)) (a : Slot V) :
    (expect μ fun x => (hit a x : ℝ)) = weights μ a := by
  simp [hit, expect_eq_sum, weights]

omit [Fintype V] in
theorem wnonneg (μ : PMF (Slot V)) (s : Slot V) : 0 ≤ weights μ s :=
  ENNReal.toReal_nonneg

omit [Fintype V] in
theorem wle (μ : PMF (Slot V)) (s : Slot V) : weights μ s ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using μ.coe_le_one s)

theorem ext_nonzero (μ ν : PMF (Slot V))
    (h : ∀ s, weights μ (some s) = weights ν (some s)) : μ = ν := by
  have hs (p : PMF (Slot V)) : (∑ s, weights p s) = 1 :=
    (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights p)).2
  have he := (hs μ).trans (hs ν).symm
  simp only [Fintype.sum_option, h, add_left_inj] at he
  apply weights_injective
  funext s
  cases s with
  | none => exact he
  | some s => exact h s

def code (z : V → ℝ) : Slot V → ℝ
  | none => 1 / 2
  | some (a,true) => z a / scale V
  | some (a,false) => (1 - z a) / scale V

def decode (μ : PMF (Slot V)) (a : V) : ℝ := scale V * weights μ (pos a)

variable [Nonempty V]

theorem scale_pos (V : Type u) [Fintype V] [Nonempty V] : 0 < scale V := by
  exact mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)

theorem code_simplex {z : V → ℝ} (hz : InCube z) : code z ∈ simplexWeights (Slot V) := by
  have hs := scale_pos V
  rw [mem_simplexWeights]
  constructor
  · rintro (_ | ⟨a,_ | _⟩)
    · norm_num [code]
    · exact div_nonneg (sub_nonneg.mpr (hz a).2) hs.le
    · exact div_nonneg (hz a).1 hs.le
  · have hpair (a : V) : code z (some (a,true)) + code z (some (a,false)) =
        1 / scale V := by simp only [code]; ring
    simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, hpair,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (1 / 2 : ℝ) + Fintype.card V * (1 / scale V) = 1
    unfold scale
    have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    field_simp
    ring

theorem code_law {z : V → ℝ} (hz : InCube z) : ∃ μ : PMF (Slot V), weights μ = code z :=
  ⟨PMF.ofSimplex (code_simplex hz), PMF.ofSimplex_toReal _⟩

theorem decoded {z : V → ℝ} {μ : PMF (Slot V)} (h : weights μ = code z) :
    decode μ = z := by
  funext a
  rw [decode, h, pos, code]
  exact mul_div_cancel₀ _ (scale_pos V).ne'

theorem paired (z : V → ℝ) (a : V) :
    scale V * (code z (pos a) + code z (neg a)) = 1 := by
  have hs := (scale_pos V).ne'
  simp only [pos, neg, code]
  field_simp
  ring

theorem encode_of_pairs (μ : PMF (Slot V)) (hzero : weights μ none = 1 / 2)
    (hp : ∀ a, scale V * (weights μ (pos a) + weights μ (neg a)) = 1) :
    InCube (decode μ) ∧ weights μ = code (decode μ) := by
  have hs := scale_pos V
  constructor
  · intro a
    exact ⟨mul_nonneg hs.le (wnonneg μ _), (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (wnonneg μ (neg a))) hs.le).trans (hp a).le⟩
  · funext s
    rcases s with _ | ⟨a,_ | _⟩
    · exact hzero
    · change weights μ (neg a) = (1 - scale V * weights μ (pos a)) / scale V
      rw [eq_div_iff hs.ne']
      linarith [hp a]
    · change weights μ (pos a) = scale V * weights μ (pos a) / scale V
      rw [eq_div_iff hs.ne', mul_comm]

end Slot

end KFOL.Rounds.Game.Comparison
