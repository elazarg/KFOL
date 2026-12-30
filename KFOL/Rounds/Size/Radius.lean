module

public import KFOL.Rounds.Size.Threshold
public import KFOL.Rounds.Precision

/-! # The optimal center of a threshold cell

A cell consists of the winner laws dominating a common floor. Spreading
its remaining mass uniformly gives the exact smallest total variation
radius. The farthest-point witnesses can be chosen among the vertices.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability

universe u
variable {R : Type u} [Fintype R]

def radius (t : R → ℝ) := slack t - slack t / Fintype.card R

private theorem near_floor {t : R → ℝ} {p q : PMF R} (hp : ∀ i, t i ≤ weights p i)
    (hq : ∀ i, t i ≤ weights q i) : Precision.Near (slack t) p q := by
  intro S
  have bound (x y : PMF R) (hx : ∀ i, t i ≤ weights x i) (hy : ∀ i, t i ≤ weights y i) :
      (∑ i ∈ S, weights x i) - ∑ i ∈ S, weights y i ≤ slack t := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.sum_le_sum (s := S) (fun i _ => sub_le_sub_left (hy i) (weights x i))).trans
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => sub_nonneg.mpr (hx i))).trans
    rw [Finset.sum_sub_distrib,Precision.mass,slack]
  exact abs_sub_le_iff.mpr ⟨bound p q hp hq,bound q p hq hp⟩

variable [DecidableEq R] {t : R → ℝ}

omit [DecidableEq R] in
private theorem simplex {f : R → ℝ} (hp : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 1) :
    ∃ p : PMF R, weights p = f := by
  have valid := mem_simplexWeights.mpr (show (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1 from ⟨hp,hs⟩)
  exact ⟨PMF.ofSimplex valid,PMF.ofSimplex_toReal valid⟩

variable [Nonempty R]

omit [DecidableEq R] in
private theorem average (t : R → ℝ) :
    (∑ i, (t i + slack t / Fintype.card R)) = 1 := by
  have kp : (0:ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_div_cancel₀ _ kp.ne',slack]
  ring

/-- The center assigns each player one equal part of the unassigned mass.
For every possible true law at least one of those parts is covered. -/
theorem center (hp : ∀ i, 0 ≤ t i) (hs : ∑ i, t i ≤ 1) :
    ∃ q : PMF R, (∀ i, weights q i = t i + slack t / Fintype.card R) ∧
      ∀ p : PMF R, (∀ i, t i ≤ weights p i) → Precision.Near (radius t) p q := by
  let r := slack t / Fintype.card R
  have rp : 0 ≤ r := div_nonneg (sub_nonneg.mpr hs) (Nat.cast_nonneg _)
  obtain ⟨q,hq⟩ := simplex (fun i => add_nonneg (hp i) rp) (average t)
  refine ⟨q,fun i => congrFun hq i,fun p pass => ?_⟩
  have exists_large : ∃ k, t k+r ≤ weights p k := by
    by_contra! bad
    have le := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
      (fun k _ => bad k)
    rw [Precision.mass] at le
    exact le.ne (average t).symm
  obtain ⟨k,hk⟩ := exists_large
  let floor (i : R) := t i + if i = k then r else 0
  have eq : radius t = slack floor := by
    simp [radius,slack,floor,r,Finset.sum_add_distrib]
    ring
  rw [eq]
  apply near_floor
  · intro i
    unfold floor
    split
    · subst i; exact hk
    · rw [add_zero]; exact pass i
  · intro i
    rw [hq]
    unfold floor
    split
    · exact le_rfl
    · exact add_le_add_right rp _

/-- Against any proposed center, allocate the whole slack to one player
whose proposed share does not exceed the equal-slack share. -/
theorem radius_lower (hp : ∀ i, 0 ≤ t i) (hs : ∑ i, t i ≤ 1) (q : PMF R) :
    ∃ (k : R) (p : PMF R), (∀ i, weights p i = t i + if i = k then slack t else 0) ∧
      (∀ i, t i ≤ weights p i) ∧ ∀ ε, Precision.Near ε p q → radius t ≤ ε := by
  have pos : 0 ≤ slack t := sub_nonneg.mpr hs
  have small : ∃ k, weights q k ≤ t k + slack t / Fintype.card R := by
    by_contra! bad
    have le := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
      (fun k _ => bad k)
    rw [average,Precision.mass] at le
    exact lt_irrefl _ le
  obtain ⟨k,hk⟩ := small
  let f (i : R) := t i + if i = k then slack t else 0
  have sum : ∑ i, f i = 1 := by simp [f,Finset.sum_add_distrib,slack]
  have pass (i : R) : t i ≤ f i := by
    apply le_add_of_nonneg_right
    split
    · exact pos
    · exact le_rfl
  obtain ⟨p,hp'⟩ := simplex (fun i => (hp i).trans (pass i)) sum
  refine ⟨k,p,fun i => congrFun hp' i,fun i => by rw [hp']; exact pass i,fun ε near => ?_⟩
  have le := (abs_le.mp (near {k})).2
  rw [Finset.sum_singleton,Finset.sum_singleton,hp'] at le
  simp only [f,ite_true] at le
  unfold radius
  linarith

end KFOL.Rounds.Game.Size
