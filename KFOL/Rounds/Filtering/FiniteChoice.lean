module

public import KFOL.Rounds.Filtering.FiniteGate
public import Mathlib.Data.Set.Card

/-! # Joining levels of a common positive coordinate

An auxiliary interior law pays the owner less than every listed law.
It can let the owner select any lower level. The only possible tie
between the two branches then gives the same law on both sides.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering.Implements
open GameTheory.Math.Probability PairGate Scalar
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]
variable {order : ExplicitOrder R} {i : R} {S T : Set (PMF R)} {w : PMF R}

omit [Fintype R] in
private theorem small_choice {G H : Game R} (i : R) (hg : small G) (hh : small H) :
    small (publicChoice i G H) := by
  refine ⟨fun x => by dsimp; split <;> omega,⟨i,i,fun x ne _ => by simp [ne]⟩,?_⟩
  intro a
  dsimp
  split <;> assumption

theorem choose_level (lower : Implements order S) (upper : Implements order (insert w T))
    (floor : ∀ p ∈ S, p = w ∨ weights w i < weights p i)
    (gap : ∀ p ∈ S, ∀ q ∈ T, weights p i < weights q i) :
    Implements order (S ∪ T) := by
  obtain ⟨G,sg,vg⟩ := lower
  obtain ⟨H,sh,vh⟩ := upper
  refine ⟨publicChoice i G H,small_choice i sg sh,?_⟩
  ext v
  rw [sequentialValues_publicChoice_iff,vg,vh]
  constructor
  · rintro ⟨p,hp,q,hq,t,lo,hi,left,right,rfl⟩
    rcases hq with rfl | hq
    · rcases floor p hp with rfl | lt
      · rw [mix_self]; exact .inl hp
      have eq : t = 1 := le_antisymm hi (le_of_not_gt fun h => lt.not_ge (right h))
      subst t
      rw [mix_one]; exact .inl hp
    · have lt := gap p hp q hq
      have eq : t = 0 := le_antisymm (le_of_not_gt fun h => lt.not_ge (left h)) lo
      subst t
      rw [mix_zero]; exact .inr hq
  · rintro (hs | ht)
    · have le : weights w i ≤ weights v i := by
        rcases floor v hs with rfl | lt
        · exact le_rfl
        · exact lt.le
      exact ⟨v,hs,w,.inl rfl,1,zero_le_one,le_rfl,fun _ => le,
        fun h => (lt_irrefl _ h).elim,(mix_one _ _).symm⟩
    · obtain ⟨p,hp⟩ := G.sequentialValues_nonempty order
      rw [vg] at hp
      exact ⟨p,hp,v,.inr ht,0,le_rfl,zero_le_one,fun h => (lt_irrefl _ h).elim,
        fun _ => (gap p hp v ht).le,(mix_zero _ _).symm⟩

theorem auxiliary (order : ExplicitOrder R) (K : 3 ≤ Fintype.card R)
    (finite : S.Finite) (ne : S.Nonempty) (pos : ∀ p ∈ S, 0 < weights p i) :
    ∃ w : PMF R, RationalLaw w ∧ (∀ j, 0 < weights w j) ∧
      ∀ p ∈ S, weights w i < weights p i := by
  obtain ⟨p,hp,least⟩ := Set.exists_min_image S (fun q => weights q i) finite ne
  obtain ⟨r,rl,ru⟩ := exists_rat_btwn (pos p hp)
  have lo : 0 < r := by exact_mod_cast rl
  have hi : r < 1 := by
    have bound : (r:ℝ) < 1 := ru.trans_le (pmf_toReal_apply_le_one p i)
    exact_mod_cast bound
  obtain ⟨j,ji⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card R) i
  let f (x : R) := r/(Fintype.card R:ℚ) + (1-r)*atom j x
  have size : (1:ℚ) ≤ Fintype.card R := by exact_mod_cast (by omega : 1 ≤ Fintype.card R)
  have kp : (0:ℚ) < Fintype.card R := by linarith
  have positive (x : R) : 0 < f x := by
    have rest : 0 ≤ (1-r)*atom j x :=
      mul_nonneg (sub_nonneg.mpr hi.le) (by unfold atom; split <;> norm_num)
    exact add_pos_of_pos_of_nonneg (div_pos lo kp) rest
  have sum : ∑ x, f x = 1 := by
    simp [f,Finset.sum_add_distrib,atom]
    field_simp
    ring
  obtain ⟨ticket⟩ := realize order f (fun x => (positive x).le) sum
  refine ⟨ticket.law,fun x => ⟨f x,ticket.pays x⟩,fun x => ?_,fun q hq => ?_⟩
  · rw [ticket.pays]; exact_mod_cast positive x
  · have le : f i ≤ r := by
      simp only [f,atom_ne (Ne.symm ji),mul_zero,add_zero]
      exact (div_le_iff₀ kp).mpr (by nlinarith)
    rw [ticket.pays]
    exact (show (f i:ℝ) ≤ r by exact_mod_cast le).trans_lt (ru.trans_le (least q hq))

omit [Fintype R] [DecidableEq R] in
/-- Split a varying coordinate into its lowest level and the higher levels. -/
theorem split_at (finite : S.Finite) (ne : S.Nonempty)
    (varies : ¬∀ p ∈ S, ∀ q ∈ S, weights p i = weights q i) :
    ∃ L H : Set (PMF R), L.Nonempty ∧ H.Nonempty ∧ L ⊂ S ∧ H ⊂ S ∧ L ∪ H = S ∧
      (∀ p ∈ L, ∀ q ∈ L, weights p i = weights q i) ∧
      ∀ p ∈ L, ∀ q ∈ H, weights p i < weights q i := by
  obtain ⟨p,hp,least⟩ := Set.exists_min_image S (fun q => weights q i) finite ne
  let L := {q ∈ S | weights q i = weights p i}
  let H := {q ∈ S | weights p i < weights q i}
  have top : H.Nonempty := by
    by_contra empty
    have eq (q) (hq : q ∈ S) : weights q i = weights p i :=
      le_antisymm (le_of_not_gt fun h => empty ⟨q,hq,h⟩) (least q hq)
    exact varies (fun q hq r hr => (eq q hq).trans (eq r hr).symm)
  obtain ⟨u,hu⟩ := top
  refine ⟨L,H,⟨p,hp,rfl⟩,⟨u,hu⟩,⟨fun _ h => h.1,fun sub => hu.2.ne (sub hu.1).2.symm⟩,
    ⟨fun _ h => h.1,fun sub => lt_irrefl _ (sub hp).2⟩,?_,
    fun x hx y hy => hx.2.trans hy.2.symm,fun x hx y hy => hx.2.trans_lt hy.2⟩
  ext x
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hx
    rcases (least x hx).eq_or_lt with e | lt
    · exact .inl ⟨hx,e.symm⟩
    · exact .inr ⟨hx,lt⟩

end KFOL.Rounds.Game.Filtering.Implements
