module

public import KFOL.Rounds.Size.BinaryBound
public import KFOL.Rounds.Size.FibonacciLower

/-! # Exact denominator maximum for two players

With at most n simultaneous binary pairs and arbitrary public choices,
the maximum reduced denominator is Fₙ₊₂. The constructive lower bound
uses a single chain and exactly 4n+1 nodes.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory GameTheory.Math.Probability PairGate Scalar
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

namespace Binary

private theorem transfer {i j : R} {ij : i ≠ j} {μ : Profile2 i j}
    {q l r b : PMF R} {A B C D m n s t : ℕ} (card : Fintype.card R ≤ 2)
    (qg : Bound m A (weights q i)) (lg : Bound n B (weights l i))
    (rg : Bound s C (weights r i)) (bg : Bound t D (weights b i))
    (cyc : Alternates i j q l r b)
    (hn : IsNash (stageForm (binarySizes i j) (table i j ij q l r b)).mixed
      (euPreference (fun winner a => winnerPayoff id a winner)) μ) :
    ∃ M, ∀ z, Bound (1+m+n+s+t) M
      (weights ((independentProduct μ).bind (table i j ij q l r b)) z) := by
  let p := (independentProduct μ).bind (table i j ij q l r b)
  have e : weights p i*(weights q i+weights b i-weights r i-weights l i) =
      weights q i*weights b i-weights r i*weights l i := by
    obtain ⟨row,col⟩ := best_responses hn
    have h := (cyc.indifferent row col).1
    unfold p
    rw [coordinate,eval,← h,show ∀ x y, avg x y y = y by intros; unfold avg; ring]
    unfold avg at h ⊢
    linear_combination (weights q i-weights r i) * h
  obtain ⟨M,hit⟩ := Bound.stage qg lg rg bg cyc.row_ne e ENNReal.toReal_nonneg
    (pmf_toReal_apply_le_one p i)
  have all : ({i,j} : Finset R) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa [ij] using card)
  have total := Lottery.total p
  rw [← all,Finset.sum_pair ij] at total
  refine ⟨M,fun z => ?_⟩
  change Bound _ _ (weights p z)
  have hz := Finset.mem_univ z
  rw [← all,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact hit
  · rw [show weights p z = 1-weights p i by linarith]
    exact hit.flip

end Binary

theorem Reduced.binary {G : Game R} {p : PMF R} (h : Reduced G p)
    (card : Fintype.card R ≤ 2) :
    ∃ M, ∀ i, Binary.Bound (pairs G) M (weights p i) := by
  induction h with
  | leaf x =>
    refine ⟨1,fun i => ?_⟩
    by_cases ix : i = x
    · rw [show weights (PMF.pure x) i = 1 by simp [weights,ix]]
      exact ⟨by decide,OnGrid.one _,zero_le_one,le_rfl,by norm_num [Binary.F],
        by norm_num [Binary.F],by norm_num [Binary.F]⟩
    · rw [show weights (PMF.pure x) i = 0 by simp [weights,ix]]
      exact ⟨by decide,OnGrid.zero _,le_rfl,zero_le_one,by norm_num [Binary.F],
        by norm_num [Binary.F],by norm_num [Binary.F]⟩
  | @node i j G L T B q l r b ij _ _ _ _ cyc _ hn A B C D =>
    obtain ⟨_,a⟩ := A
    obtain ⟨_,c⟩ := C
    obtain ⟨_,e⟩ := B
    obtain ⟨_,d⟩ := D
    rw [pairs_gate ij]
    exact Binary.transfer card (a i) (e i) (c i) (d i) cyc hn

/-- Even without uniqueness there is a law whose denominator is
at most Fₙ₊₂ and whose two numerators are at most Fₙ₊₁. -/
theorem two_selected_denominator (order : ExplicitOrder R) {G : Game R}
    (card : Fintype.card R ≤ 2) (hg : small G) :
    ∃ p ∈ G.sequentialValues order, ∃ M : ℕ, 0 < M ∧ M ≤ Nat.fib (pairs G+2) ∧
      ∀ i, OnGrid M (weights p i) ∧ (M:ℝ)*weights p i ≤ Nat.fib (pairs G+1) := by
  obtain ⟨p,hp,H,r,le⟩ := prune order hg
  obtain ⟨M,all⟩ := r.binary card
  have pos : 0 < Fintype.card R := by
    by_contra! zero
    have empty : (Finset.univ : Finset R) = ∅ := Finset.card_eq_zero.mp (by simp; omega)
    have bad := Lottery.total p
    simp [empty] at bad
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp pos
  have ub : M ≤ Nat.fib (pairs H+2) := Nat.cast_le.mp (all i).den
  refine ⟨p,hp,M,(all i).pos,ub.trans (Nat.fib_mono (by omega)),fun j =>
    ⟨(all j).grid,(all j).num.trans ?_⟩⟩
  exact Nat.cast_le.mpr (Nat.fib_mono (by omega))

/-- The exact maximum for either designated player. -/
theorem two_digit_exact (order : ExplicitOrder R) (card : Fintype.card R ≤ 2)
    {i j : R} (ij : i ≠ j) (n : ℕ) :
    IsGreatest {d : ℕ | ∃ G : Game R, ∃ p, small G ∧ pairs G ≤ n ∧
      G.sequentialValues order = {p} ∧ Lowest (weights p i) d} (Nat.fib (n+2)) := by
  constructor
  · obtain ⟨G,p,hg,count,_,law,d,_⟩ := two_digit_lower ij n
    exact ⟨G,p,hg,count.le,law order,d⟩
  · rintro d ⟨G,p,hg,count,law,low⟩
    obtain ⟨q,hq,M,pos,ub,g⟩ := two_selected_denominator order card hg
    rw [law,Set.mem_singleton_iff] at hq
    subst q
    exact (Nat.le_of_dvd pos (low.divides (g i).1)).trans (ub.trans (Nat.fib_mono (by omega)))

end KFOL.Rounds.Game.Size
