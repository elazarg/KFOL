module

public import KFOL.Rounds.Size.FibonacciBounds

/-! # Three-player upper bound on the digits of forced lotteries

The two determinant denominators supply a common denominator because
there is at most one inactive player. Only one denominator in any
pair of distinct coordinates can require their full product.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory GameTheory.Math.Probability PairGate Scalar
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

namespace Fibonacci

structure Bounded (p : PMF R) (n : ℕ) where
  d : R → ℕ
  pos : ∀ i, 0 < d i
  grid : ∀ i, OnGrid (d i) (weights p i)
  single : ∀ i, d i ≤ 2^L n
  pair : ∀ i j, i ≠ j → d i*d j ≤ 2^S n
  common : ∃ D, 0 < D ∧ D ≤ 2^L n ∧ ∀ i, OnGrid D (weights p i)

variable {i j : R} {v : PMF R} {X Y k : ℕ}

private theorem others (card : Fintype.card R ≤ 3) (ij : i ≠ j)
    (gx : OnGrid X (weights v i)) (gy : OnGrid Y (weights v j)) (z : R) :
    OnGrid (X*Y) (weights v z) := by
  have a : OnGrid (X*Y) (weights v i) := by rw [mul_comm]; exact gx.scale _
  have b := gy.scale X
  by_cases zi : z = i
  · exact zi.symm ▸ a
  by_cases zj : z = j
  · exact zj.symm ▸ b
  have all : ({z,i,j} : Finset R) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa [zi,zj,ij] using card)
  have total : ∑ t, weights v t = 1 :=
    (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights v)).2
  rw [← all] at total
  simp [zi,zj,ij] at total
  rw [show weights v z = 1-(weights v i+weights v j) by linarith]
  exact (a.add b).flip

private theorem assemble (card : Fintype.card R ≤ 3) (ij : i ≠ j)
    (xp : 0 < X) (yp : 0 < Y)
    (gx : OnGrid X (weights v i)) (gy : OnGrid Y (weights v j))
    (xb : X ≤ 2^(1+L k)) (yb : Y ≤ 2^(1+L k)) (ub : X*Y ≤ 2^L (k+1)) :
    Nonempty (Bounded v (k+1)) := by
  let d (t : R) := if t = i then X else if t = j then Y else X*Y
  have le (t : R) : d t ≤ X*Y := by
    unfold d
    split_ifs
    · exact Nat.le_mul_of_pos_right _ yp
    · exact Nat.le_mul_of_pos_left _ xp
    · exact le_rfl
  have small (t : R) (ht : t = i ∨ t = j) : d t ≤ 2^(1+L k) := by
    rcases ht with rfl | rfl
    · simpa [d] using xb
    · simpa [d,ij.symm] using yb
  have common := others card ij gx gy
  refine ⟨d,?_,?_,fun t => (le t).trans ub,?_,X*Y,mul_pos xp yp,ub,common⟩
  · intro t; unfold d; split_ifs <;> positivity
  · intro t
    by_cases ti : t = i
    · simpa [ti,d] using gx
    by_cases tj : t = j
    · simpa [tj,d,ij.symm] using gy
    simpa [d,ti,tj] using common t
  · intro t u tu
    by_cases a : t = i ∨ t = j
    · exact combine (small t a) ((le u).trans ub)
    have b : u = i ∨ u = j := by
      by_contra h
      push Not at a h
      have bound := Finset.card_le_univ ({t,u,i,j} : Finset R)
      simp [tu,ij,a.1,a.2,h.1,h.2] at bound
      omega
    rw [mul_comm]
    exact combine (small u b) ((le t).trans ub)

variable {q l r b : PMF R} {m n s t : ℕ} {ij : i ≠ j} {μ : Profile2 i j}

private theorem stage (card : Fintype.card R ≤ 3)
    (A : Bounded q m) (B : Bounded l n) (C : Bounded r s) (D : Bounded b t)
    (cyc : Alternates i j q l r b)
    (hn : IsNash (stageForm (binarySizes i j) (table i j ij q l r b)).mixed
      (euPreference (fun winner a => winnerPayoff id a winner)) μ) :
    Nonempty (Bounded ((independentProduct μ).bind (table i j ij q l r b)) (1+m+n+s+t)) := by
  obtain ⟨row,col⟩ := best_responses hn
  obtain ⟨ri,cj⟩ := cyc.indifferent row col
  obtain ⟨X,xp,xu,xg⟩ := Denominator.active (A.pos i) (B.pos i) (C.pos i) (D.pos i)
    (A.grid i) (B.grid i) (C.grid i) (D.grid i)
    (zeroProbability μ i) (zeroProbability μ j) cyc.row_ne ri
  obtain ⟨Y,yp,yu,yg⟩ := Denominator.active (A.pos j) (C.pos j) (B.pos j) (D.pos j)
    (A.grid j) (C.grid j) (B.grid j) (D.grid j)
    (zeroProbability μ j) (zeroProbability μ i) cyc.col_ne cj
  rw [mul_right_comm (A.d j)] at yu
  have lo (z : R) := one_limit (A.single z) (B.single z) (C.single z) (D.single z)
  have prod := two_limit (A.pair i j ij) (B.pair i j ij) (C.pair i j ij)
    (D.pair i j ij) xu yu
  rw [show 1+m+n+s+t = m+n+s+t+1 by omega]
  refine assemble card ij xp yp ?_ ?_ (xu.trans (lo i)) (yu.trans (lo j)) prod
  · rw [coordinate]; exact xg
  · rw [coordinate]
    convert yg using 1
    unfold eval avg
    ring

end Fibonacci

open Fibonacci in
theorem Reduced.fibonacci {G : Game R} {p : PMF R} (h : Reduced G p)
    (card : Fintype.card R ≤ 3) : Nonempty (Bounded p (pairs G)) := by
  induction h with
  | leaf x =>
    have a (i : R) : OnGrid 1 (weights (PMF.pure x) i) := by
      by_cases e : i = x
      · simpa [weights,e] using OnGrid.one 1
      · simpa [weights,e] using OnGrid.zero 1
    exact ⟨fun _ => 1,fun _ => by decide,a,fun _ => by rw [pairs_leaf]; decide,
      fun _ _ _ => by rw [pairs_leaf]; decide,1,by decide,by rw [pairs_leaf]; decide,a⟩
  | node ij _ _ _ _ cyc _ hn A B C D =>
    rw [pairs_gate ij]
    exact stage card A.some B.some C.some D.some cyc hn

/-- With at most three labels a common denominator of the selected
law has base-two logarithm at most Fₙ₊₄−3. -/
theorem three_selected_denominator (order : ExplicitOrder R) {G : Game R}
    (card : Fintype.card R ≤ 3) (hg : small G) :
    ∃ p ∈ G.sequentialValues order, ∃ d : ℕ,
      0 < d ∧ d ≤ 2^(Nat.fib (pairs G+4)-3) ∧ ∀ i, OnGrid d (weights p i) := by
  obtain ⟨p,hp,H,r,le⟩ := prune order hg
  obtain ⟨d,dp,ub,g⟩ := (r.fibonacci card).some.common
  exact ⟨p,hp,d,dp,ub.trans (Nat.pow_le_pow_right (by norm_num) (Fibonacci.mono le)),g⟩

theorem three_forced_denominator (order : ExplicitOrder R) {G : Game R} {p : PMF R}
    (card : Fintype.card R ≤ 3) (hg : small G) (unique : G.sequentialValues order = {p}) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^(Nat.fib (pairs G+4)-3) ∧ ∀ i, OnGrid d (weights p i) := by
  obtain ⟨q,hq,h⟩ := three_selected_denominator order card hg
  rw [unique,Set.mem_singleton_iff] at hq
  exact hq ▸ h

end KFOL.Rounds.Game.Size
