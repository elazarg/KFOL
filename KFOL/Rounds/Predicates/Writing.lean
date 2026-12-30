module

public import KFOL.Rounds.Predicates.Announcement

/-! # Every cube witness can be announced

The slot pairs together take half the probability. At most one eighth
is needed for marks. The rest goes on the spare.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison

universe u
variable {U H V E T : Type u}

def propose (μ ν : PMF (Move H V)) : Strategy U H V T
  | none => PMF.pure none
  | some none => μ.map some
  | some (some _) => ν

theorem propose_B (μ ν : PMF (Move H V)) (m : Move H V) :
    weights (propose (U := U) (T := T) μ ν B) (some m) = weights μ m :=
  congrArg ENNReal.toReal (pmf_map_apply_of_injective μ (Option.some_injective _) m)

theorem propose_agree [Fintype U] (μ ν : PMF (Move H V)) :
    Agree (propose (U := U) (T := T) μ ν) := by
  intro x hx
  have h := (independentProduct_support_iff ..).mp hx
  constructor
  · simpa only [propose,A,PMF.support_pure,Set.mem_singleton_iff] using h A
  · obtain ⟨m,_,he⟩ := (PMF.mem_support_map_iff some μ _).mp (h B)
    exact he.symm ▸ Option.some_ne_none _

variable [Fintype H] [Fintype V]

def moves (a : V → ℝ) (s : ℝ) : Move H V → ℝ
  | none => 1 / 2 - Fintype.card H * (α V * s)
  | some (.inl _) => α V * s
  | some (.inr j) => Slot.code a (some j)

theorem moves_simplex [Nonempty V] (hn : Fintype.card H ≤ Fintype.card V)
    {a : V → ℝ} (ha : Slot.InCube a) {s : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) :
    moves (H := H) a s ∈ simplexWeights (Move H V) := by
  have hslots := mem_simplexWeights.mp (Slot.code_simplex ha)
  rw [mem_simplexWeights]
  constructor
  · rintro (_ | (h | j))
    · have hv : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hsize : (Fintype.card H : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
      have hm := mul_le_mul hsize hs.2 hs.1 hv.le
      rw [moves,α,sub_nonneg]
      field_simp
      linarith
    · exact mul_nonneg (α_pos V).le hs.1
    · exact hslots.1 _
  · have ht := hslots.2
    rw [Fintype.sum_option,show Slot.code a none = 1 / 2 from rfl] at ht
    rw [Fintype.sum_option,Fintype.sum_sum_type]
    simp only [moves, Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
    linarith

variable [Fintype U]

theorem System.write (D : System U H V E) (o : U)
    (hn : Fintype.card H ≤ Fintype.card V) {s : ℝ} {z : Laws U H} (h : D.admits o s z) :
    ∃ σ : Strategy U H V T, Agree σ ∧ Announced D o σ ∧ Recorded o D.labels (α V) σ s z := by
  let : Nonempty V := ⟨D.signal⟩
  obtain ⟨a,ha,rfl,hcoord,hshare,hcounter⟩ := h
  let hμ := moves_simplex hn ha.1 (ha.1 D.signal)
  let hν := moves_simplex hn ha.1 (s := 1) ⟨zero_le_one,le_rfl⟩
  let μ := PMF.ofSimplex hμ
  let ν := PMF.ofSimplex hν
  let σ : Strategy U H V T := propose μ ν
  have hb (m : Move H V) :
      weights (σ B) (some m) = moves a (a D.signal) m :=
    (propose_B μ ν m).trans (congrFun (PMF.ofSimplex_toReal hμ) m)
  have hp (i : U) (m : Move H V) :
      weights (σ (P i)) m = moves a 1 m := congrFun (PMF.ofSimplex_toReal hν) m
  have hx : left σ = a := by
    funext v
    rw [left,hb,slot,moves,Slot.code]
    exact mul_div_cancel₀ _ (Slot.scale_pos V).ne'
  have hy : right o σ = a := by
    funext v
    rw [right,hp,slot,moves,Slot.code]
    exact mul_div_cancel₀ _ (Slot.scale_pos V).ne'
  have hm (h : H) (i : U) : weights (σ (P i)) (mark h) = α V := by
    rw [hp,mark,moves,mul_one]
  have hA : Announced D o σ := by
    constructor
    · intro v d
      rw [hb,hp]
      rfl
    · intro v
      rw [hb,hb]
      exact Slot.paired a v
    · intro h
      rw [hb,hy]
      rfl
    · exact hm
    · intro h
      simp only [hx,hcoord,mass]
    · intro h i
      rw [hx,hy,hshare,hcoord]
    · intro h
      rw [hx,hy,hcounter,hcoord]
    · rw [hx]
      exact ha.2
  refine ⟨σ,propose_agree μ ν,hA,⟨?_,hm,?_,?_,?_,?_⟩⟩
  · intro h
    exact hb _
  · intro h
    rw [← hA.copy, Announced.true_slot, hx]
    simp only [System.labels,hcoord]
  · intro h
    rw [← hA.copy, hA.false_slot, hx]
    simp only [System.labels,hcoord]
  · intro h i
    rw [Announced.true_slot,hx]
    simp only [System.labels,hshare]
  · intro h
    rw [Announced.true_slot,hx]
    simp only [System.labels,hcounter]

end KFOL.Rounds.Game.Predicates
