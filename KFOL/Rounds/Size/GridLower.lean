module

public import KFOL.Rounds.Size.Counting

/-! # Worst-case lower bounds at fixed distance from a vertex -/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R] {i j w : R} {m a : ℕ}

private theorem share_grid (pos : 0 < m) (k : ℕ) : OnGrid m ((k:ℝ)/m) := by
  exact ⟨k,by rw [mul_div_cancel₀ _ (by positivity),Int.cast_natCast]⟩

private theorem split_prize (ij : i ≠ j) (iw : i ≠ w) (jw : j ≠ w)
    (pa : 0 < a) (le : 2*a ≤ m) (k : Fin (a+1)) :
    ∃ p : PMF R, (∀ x, OnGrid m (weights p x)) ∧ (∀ x, weights p x ≤ weights p w) ∧
      weights p w = 1-(a:ℝ)/m ∧ weights p i = (k.val:ℝ)/m := by
  have mp : 0 < m := by omega
  have den : (0:ℝ) < m := by exact_mod_cast mp
  have kl : k.val ≤ a := by omega
  let f (x : R) := if x = i then (k.val:ℝ)/m
    else if x = j then ((a-k.val:ℕ):ℝ)/m else if x = w then 1-(a:ℝ)/m else 0
  have vi : f i = (k.val:ℝ)/m := by simp [f]
  have vj : f j = ((a-k.val:ℕ):ℝ)/m := by simp [f,ij.symm]
  have vw : f w = 1-(a:ℝ)/m := by simp [f,iw.symm,jw.symm]
  have b : (a:ℝ)/m ≤ 1/2 := by
    apply (div_le_iff₀ den).mpr
    linarith [show 2*(a:ℝ) ≤ m by exact_mod_cast le]
  have pos (x : R) : 0 ≤ f x := by
    unfold f
    split
    · positivity
    split
    · positivity
    split
    · linarith
    exact le_rfl
  have sum : ∑ x, f x = 1 := by
    have eq : (∑ x ∈ ({i,j,w} : Finset R), f x) = ∑ x, f x := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
      simp [f,hx.1,hx.2.1,hx.2.2]
    rw [← eq,Finset.sum_insert (by simp [ij,iw]),Finset.sum_insert (by simp [jw]),
      Finset.sum_singleton,vi,vj,vw,Nat.cast_sub kl]
    ring
  have valid := mem_simplexWeights.mpr (show (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1 from ⟨pos,sum⟩)
  let p := PMF.ofSimplex valid
  have eq : weights p = f := PMF.ofSimplex_toReal valid
  refine ⟨p,?_,?_,(congrFun eq w).trans vw,(congrFun eq i).trans vi⟩
  · intro x
    rw [eq]
    unfold f
    split
    · exact share_grid mp _
    split
    · exact share_grid mp _
    split
    · exact (share_grid mp _).flip
    exact OnGrid.zero _
  · intro x
    rw [eq,vw]
    unfold f
    split
    · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr kl) den.le).trans (by linarith)
    split
    · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le a k.val))
        den.le).trans (by linarith)
    split <;> linarith

/-- There is a grid law at distance a/m from the nearest vertex requiring
both the reciprocal-distance bound and the counting bound. Arbitrarily
many free public decisions are permitted. -/
theorem grid_lower (order : ExplicitOrder R)
    (ij : i ≠ j) (iw : i ≠ w) (jw : j ≠ w) (pa : 0 < a) (le : 2*a ≤ m)
    (n : ℕ) (many :
      (Fintype.card R + Fintype.card R * Fintype.card R + 1)^(4*n+1) < a+1) :
    ∃ p : PMF R, (∀ x, OnGrid m (weights p x)) ∧ (∀ x, weights p x ≤ weights p w) ∧
      weights p w = 1-(a:ℝ)/m ∧ ∀ G : Game R, small G → G.sequentialValues order = {p} →
        n < pairs G ∧ m ≤ a*(pairs G+1) := by
  choose p grid max pw pi using split_prize ij iw jw pa le
  have mp : 0 < m := by omega
  have den : (0:ℝ) < m := by exact_mod_cast mp
  have inj : Function.Injective p := by
    intro x y eq
    have d := pi x
    rw [eq,pi] at d
    exact Fin.ext (Nat.cast_injective (R := ℝ) ((div_left_inj₀ den.ne').mp d).symm)
  have hard : ∃ k, ¬ ∃ G : Game R, small G ∧ pairs G ≤ n ∧ G.sequentialValues order = {p k} := by
    by_contra easy
    push Not at easy
    apply many.not_ge
    simpa only [Fintype.card_fin] using Counting.forced order p inj easy
  obtain ⟨k,hk⟩ := hard
  refine ⟨p k,grid k,max k,pw k,fun G hg unique => ⟨?_,?_⟩⟩
  · exact lt_of_not_ge fun le => hk ⟨G,hg,le,unique⟩
  obtain ⟨v,hv,all⟩ := select order hg
  rw [unique,Set.mem_singleton_iff] at hv
  subst v
  have loss := all w
  rw [pw,sub_sub_cancel] at loss
  rcases loss with e | e
  · linarith [show (0:ℝ) < (a:ℝ)/m by positivity]
  have u := (div_le_div_iff₀ (by positivity : 0 < (pairs G:ℝ)+1) den).mp e
  rw [one_mul] at u
  exact_mod_cast u

end KFOL.Rounds.Game.Size
