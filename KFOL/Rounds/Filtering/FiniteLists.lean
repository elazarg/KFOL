module

public import KFOL.Rounds.Filtering.FiniteChoice

/-! # Finite rational law sets with one common positive coordinate

For a varying common coordinate, a public decision joins its lowest
level to the higher levels. Within a single level, split instead at
a varying second coordinate and use the two-player match. Induction
constructs both the requested set and the same set with a fixed
auxiliary law, so both operations use strictly smaller lists.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering
open GameTheory.Math.Probability PairGate Scalar
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]
variable {order : ExplicitOrder R} {S : Set (PMF R)} {i : R}

namespace Implements

omit [Fintype R] [DecidableEq R] in
private theorem coordinate (i : R) (many : ¬ S.Subsingleton) :
    ∃ j, (j = i ∨ (i ≠ j ∧ ∀ p ∈ S, ∀ q ∈ S, weights p i = weights q i)) ∧
      ¬ ∀ p ∈ S, ∀ q ∈ S, weights p j = weights q j := by
  by_cases flat : ∀ p ∈ S, ∀ q ∈ S, weights p i = weights q i
  · have diff : ∃ j, ¬ ∀ p ∈ S, ∀ q ∈ S, weights p j = weights q j := by
      by_contra! constant
      exact many (fun p hp q hq => weights_injective (funext fun x => constant x p hp q hq))
    obtain ⟨j,hj⟩ := diff
    exact ⟨j,.inr ⟨fun eq => hj (eq ▸ flat),flat⟩,hj⟩
  exact ⟨i,.inl rfl,flat⟩

theorem with_auxiliary (order : ExplicitOrder R) (K : 3 ≤ Fintype.card R)
    {w : PMF R} (wr : RationalLaw w) (wp : ∀ x, 0 < weights w x)
    (finite : S.Finite) (ne : S.Nonempty) (rat : ∀ p ∈ S, RationalLaw p)
    (below : ∀ p ∈ S, weights w i < weights p i) :
    Implements order S ∧ Implements order (insert w S) := by
  generalize eq : S.ncard = m
  induction m using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    by_cases single : S.Subsingleton
    · obtain ⟨p,hp⟩ := ne
      have base : Implements order S := by
        rw [single.eq_singleton_of_mem hp]
        exact singleton order (rat p hp)
      obtain ⟨j,ji⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card R) i
      have both := (singleton order wr).union_constant base K ji.symm
        (fun q hq => by rw [Set.mem_singleton_iff.mp hq]; exact ⟨wp i,wp j⟩)
        (fun p hp q hq => by rw [single hp hq]; exact ⟨rfl,rfl⟩) rat
      exact ⟨base,by simpa using both⟩
    have smaller (T : Set (PMF R)) (sub : T ⊂ S) (existsT : T.Nonempty) :
        Implements order T ∧ Implements order (insert w T) := by
      have lt : T.ncard < m := eq ▸ Set.ncard_lt_ncard sub finite
      exact ih T.ncard lt (finite.subset sub.1) existsT
        (fun p hp => rat p (sub.1 hp)) (fun p hp => below p (sub.1 hp)) rfl
    obtain ⟨j,mode,diff⟩ := coordinate i single
    obtain ⟨L,H,neL,neH,subL,subH,union,flat,gap⟩ := split_at finite ne diff
    obtain ⟨lo,lo'⟩ := smaller L subL neL
    obtain ⟨hi,hi'⟩ := smaller H subH neH
    rw [← union]
    rcases mode with same | ⟨ij,fixed⟩
    · subst j
      have floor (p) (hp : p ∈ L) := below p (subL.1 hp)
      refine ⟨lo.choose_level hi' (fun p hp => .inr (floor p hp)) gap,?_⟩
      have bottom (p) (hp : p ∈ insert w L) : p = w ∨ weights w i < weights p i := by
        rcases hp with e | h
        · exact .inl e
        · exact .inr (floor p h)
      have above (p) (hp : p ∈ insert w L) (q) (hq : q ∈ H) :
          weights p i < weights q i := by
        rcases hp with rfl | h
        · exact below q (subH.1 hq)
        · exact gap p h q hq
      simpa only [Set.insert_union] using lo'.choose_level hi' bottom above
    · have constant (p) (hp : p ∈ L) (q) (hq : q ∈ L) :
          weights p i = weights q i ∧ weights p j = weights q j :=
        ⟨fixed p (subL.1 hp) q (subL.1 hq),flat p hp q hq⟩
      have pos (q) (hq : q ∈ H) : 0 < weights q i ∧ 0 < weights q j := by
        obtain ⟨p,hp⟩ := neL
        exact ⟨(wp i).trans (below q (subH.1 hq)),
          lt_of_le_of_lt ENNReal.toReal_nonneg (gap p hp q hq)⟩
      have pos' (q) (hq : q ∈ insert w H) : 0 < weights q i ∧ 0 < weights q j := by
        rcases hq with rfl | h
        · exact ⟨wp i,wp j⟩
        exact pos q h
      have rational (p) (hp : p ∈ L) := rat p (subL.1 hp)
      rw [Set.union_comm L H]
      exact ⟨hi.union_constant lo K ij pos constant rational,
        by simpa only [Set.insert_union] using hi'.union_constant lo K ij pos' constant rational⟩

end Implements

/-- Arbitrary finite nonempty rational lists are implementable as
soon as one role has positive probability throughout the list.
The other coordinates may vanish on arbitrary sublists. -/
theorem finite_common_positive (order : ExplicitOrder R) (K : 3 ≤ Fintype.card R)
    (finite : S.Finite) (ne : S.Nonempty) (rat : ∀ p ∈ S, RationalLaw p)
    (positive : ∀ p ∈ S, 0 < weights p i) :
    ∃ G : Game R, small G ∧ G.sequentialValues order = S := by
  obtain ⟨w,wr,wp,below⟩ := Implements.auxiliary order K finite ne positive
  exact (Implements.with_auxiliary order K wr wp finite ne rat below).1

end KFOL.Rounds.Game.Filtering
