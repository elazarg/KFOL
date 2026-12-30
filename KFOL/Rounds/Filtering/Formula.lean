module

public import KFOL.Rounds.Filtering.Family

/-! # Closed formulas for every equilibrium law of the ticket family -/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering
open GameTheory.Math.Probability

universe u v
variable {R : Type u} {I : Type v}
variable {i j k : R} {p : I → PMF R} {S T : Finset I} {A : Set (PMF R)} {w : PMF R}

/-- Parallel sum of the shares for one deciding player. The empty sum
gives zero, the share of that player at the mismatch leaf. -/
def parallelShare (p : I → PMF R) (T : Finset I) (a : R) : ℝ :=
  (∑ t ∈ T, (weights (p t) a)⁻¹)⁻¹

/-- All shares, including those of passive players. -/
def formula (i j k : R) (p : I → PMF R) (T : Finset I) (a : R) : ℝ :=
  weights (PMF.pure k) a + vector i j k p T a * parallelShare p T i * parallelShare p T j

theorem parallel_shares (ik : i ≠ k) (jk : j ≠ k) (pos : ∀ t, Positive i j (p t))
    (hw : Eligible i j k w) (eq : transform i j k w = vector i j k p T) :
    weights w i = parallelShare p T i ∧ weights w j = parallelShare p T j := by
  constructor
  · rw [← inv_inv (weights w i), ← transform_second ik jk hw, eq, vector,
      Finset.sum_apply, parallelShare]
    congr 1
    exact Finset.sum_congr rfl (fun t _ => transform_second ik jk (.inr (pos t)))
  · rw [← inv_inv (weights w j), ← transform_first ik jk hw, eq, vector,
      Finset.sum_apply, parallelShare]
    congr 1
    exact Finset.sum_congr rfl (fun t _ => transform_first ik jk (.inr (pos t)))

theorem all_shares (ik : i ≠ k) (jk : j ≠ k) (pos : ∀ t, Positive i j (p t))
    (hw : Eligible i j k w) (eq : transform i j k w = vector i j k p T) :
    weights w = formula i j k p T := by
  obtain ⟨wi,wj⟩ := parallel_shares ik jk pos hw eq
  funext a
  rw [recover ik jk hw a, transform_second ik jk hw, transform_first ik jk hw,
    inv_inv, inv_inv, eq, wi, wj, formula]

namespace Represents

variable (spec : Represents i j k p S A)
include spec

/-- Every prescribed subset gives a genuine equilibrium. -/
theorem realizes (ik : i ≠ k) (jk : j ≠ k) (pos : ∀ t, Positive i j (p t)) (sub : T ⊆ S) :
    ∃ w ∈ A, weights w = formula i j k p T ∧
      weights w i = parallelShare p T i ∧ weights w j = parallelShare p T j := by
  obtain ⟨w,hw,eq⟩ := spec.complete T sub
  have ok := (spec.sound w hw).1
  exact ⟨w,hw,all_shares ik jk pos ok eq,parallel_shares ik jk pos ok eq⟩

/-- Closed formula for the full set of equilibrium laws in any number of roles. -/
theorem formula_iff (ik : i ≠ k) (jk : j ≠ k) (pos : ∀ t, Positive i j (p t)) (w : PMF R) :
    w ∈ A ↔ ∃ T ⊆ S, weights w = formula i j k p T := by
  constructor
  · intro hw
    obtain ⟨ok,T,sub,eq⟩ := spec.sound w hw
    exact ⟨T,sub,all_shares ik jk pos ok eq⟩
  · rintro ⟨T,sub,eq⟩
    obtain ⟨q,hq,qw,_⟩ := spec.realizes ik jk pos sub
    exact (weights_injective (eq.trans qw.symm)).symm ▸ hq

end Represents

variable [Fintype R]

private theorem eq_three (three : Fintype.card R = 3) (ij : i ≠ j)
    (ik : i ≠ k) (jk : j ≠ k) {q : PMF R}
    (hi : weights w i = weights q i) (hj : weights w j = weights q j) : w = q := by
  classical
  have outside (a : R) (ak : a ≠ k) : weights w a = weights q a := by
    by_cases ai : a = i
    · exact ai ▸ hi
    by_cases aj : a = j
    · exact aj ▸ hj
    have bound := Finset.card_le_univ ({a,i,j,k} : Finset R)
    simp [ai,aj,ak,ij,ik,jk,three] at bound
  have total : ∑ a, (weights w a - weights q a) = 0 := by
    rw [Finset.sum_sub_distrib,Precision.mass,Precision.mass,sub_self]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)
    (fun a _ ak => sub_eq_zero.mpr (outside a ak))] at total
  apply weights_injective
  funext a
  by_cases ak : a = k
  · exact ak ▸ sub_eq_zero.mp total
  exact outside a ak

/-- At three roles it suffices to list the two parallel sums. Every
nonempty subset occurs and the losing leaf is the only other law. -/
theorem Represents.three_iff (spec : Represents i j k p S A) (three : Fintype.card R = 3)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (pos : ∀ t, Positive i j (p t)) (w : PMF R) :
    w ∈ A ↔ w = PMF.pure k ∨ ∃ T ⊆ S, T.Nonempty ∧
      weights w i = parallelShare p T i ∧ weights w j = parallelShare p T j := by
  constructor
  · intro hw
    obtain ⟨ok,T,sub,eq⟩ := spec.sound w hw
    rcases T.eq_empty_or_nonempty with rfl | ne
    · exact .inl (transform_injective ik jk ok (.inl rfl) (by rw [eq]; simp [vector]))
    exact .inr ⟨T,sub,ne,parallel_shares ik jk pos ok eq⟩
  · rintro (rfl | ⟨T,sub,_,hi,hj⟩)
    · exact spec.mismatch ik jk
    obtain ⟨q,hq,_,qi,qj⟩ := spec.realizes ik jk pos sub
    exact eq_three three ij ik jk (qi.trans hi.symm) (qj.trans hj.symm) ▸ hq

end KFOL.Rounds.Game.Filtering
