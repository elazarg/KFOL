module

public import KFOL.Rounds.Comparison.Quadratic
public import KFOL.Rounds.Comparison.Signed

/-! # Feasible slot pairs are exactly encoded solutions -/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Comparison
open GameTheory.Math.Probability Slot

universe u
variable {V E : Type u} [DecidableEq V]

def rowShare (v : V) (y : Slot V) : ℝ :=
  (1 - (hit none y : ℝ) + hit (pos v) y) / 8

def colShare (w : V) (x : Slot V) : ℝ :=
  ((hit (pos w) x : ℝ) + 4 * hit none x) / 8

variable [Fintype V]

theorem expect_row (v : V) (ν : PMF (Slot V)) :
    expect ν (rowShare v) = (1 - weights ν none + weights ν (pos v)) / 8 := by
  unfold rowShare
  simp only [div_eq_inv_mul, expect_const_mul, expect_add (payoffIntegrable_of_finite _ _)
    (payoffIntegrable_of_finite _ _), expect_sub (payoffIntegrable_of_finite _ _)
    (payoffIntegrable_of_finite _ _), expect_constant, expect_hit]

theorem expect_col (w : V) (μ : PMF (Slot V)) :
    expect μ (colShare w) = (weights μ (pos w) + 4 * weights μ none) / 8 := by
  unfold colShare
  simp only [div_eq_inv_mul, expect_const_mul, expect_add (payoffIntegrable_of_finite _ _)
    (payoffIntegrable_of_finite _ _), expect_hit]

def perturb (Q : E → Quadratic V) (M : ℕ) (t : Question V E) (x y : Slot V) : ℝ :=
  (raw Q t x y : ℝ) / (8 * (M : ℝ))

variable (Q : E → Quadratic V) (M : ℕ) [NeZero M]
variable (w : V) (μ ν : PMF (Slot V))

theorem check_zero (t : Question V E) :
    avg μ ν (perturb Q M t) = 0 ↔ (avg μ ν fun x y => (raw Q t x y : ℝ)) = 0 := by
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  unfold perturb
  simp only [div_eq_inv_mul, avg_scale]
  exact mul_eq_zero_iff_left (by positivity)

variable [Nonempty V]

/-- The threshold excludes zero mass on the distinguished row slot.
The anchor then fixes the distinguished column mass and the copy equations
force coincidence, including on that distinguished slot by normalization. -/
theorem feasible_iff :
    Feasible (colShare w) (perturb Q M) (1 / 4) μ ν ↔
      ∃ z, Solution Q z ∧ weights μ = code z ∧ weights ν = code z := by
  rw [Feasible, expect_col]
  simp only [check_zero]
  constructor
  · rintro ⟨hc,ht⟩
    have hp : 0 < weights μ none := by linarith [wle μ (pos w)]
    have ha := ht none
    rw [Question.anchor] at ha
    have hν : weights ν none = 1 / 2 := by
      linarith [(mul_eq_zero.mp ha).resolve_left hp.ne']
    have he : μ = ν := by
      apply ext_nonzero
      intro s
      have hs := ht (some (.inr (.inl s)))
      rw [Question.copy, hν] at hs
      linarith
    subst ν
    have hpairs (a : V) : scale V * (weights μ (pos a) + weights μ (neg a)) = 1 := by
      have hs := ht (some (.inl a))
      rw [Question.pairs, hν] at hs
      linarith
    obtain ⟨hcube,hcode⟩ := encode_of_pairs μ hν hpairs
    refine ⟨Slot.decode μ, ⟨hcube,fun e => ?_⟩, hcode, hcode⟩
    exact (Question.equation Q μ e hν).symm.trans (ht _)
  · rintro ⟨z,⟨_,hz⟩,hμ,hν⟩
    have he : ν = μ := weights_injective (hν.trans hμ.symm)
    subst ν
    have ha : weights μ none = 1 / 2 := congrFun hμ none
    constructor
    · linarith [wnonneg μ (pos w)]
    · rintro (_ | (a | s | e))
      · rw [Question.anchor, ha]
        norm_num
      · rw [Question.pairs, hμ, paired, sub_self, zero_mul]
      · rw [Question.copy,ha]
        ring
      · rw [Question.equation _ _ _ ha, decoded hμ, hz]

theorem solution_iff :
    (∃ μ ν, Feasible (colShare w) (perturb Q M) (1 / 4) μ ν) ↔ ∃ z, Solution Q z := by
  constructor
  · rintro ⟨μ,ν,h⟩
    obtain ⟨z,hz,_⟩ := (feasible_iff ..).mp h
    exact ⟨z,hz⟩
  · rintro ⟨z,hz⟩
    obtain ⟨μ,hμ⟩ := code_law hz.1
    exact ⟨μ,μ,(feasible_iff ..).mpr ⟨z,hz,hμ,hμ⟩⟩

end KFOL.Rounds.Game.Comparison
