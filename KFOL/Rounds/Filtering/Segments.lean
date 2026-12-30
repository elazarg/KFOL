module

public import KFOL.Rounds.Filtering.Crossing

/-! # Two certain winners force a nontrivial segment

With at most two active players at each round, two distinct vertices
of the equilibrium law set force a whole closed segment beginning at
one of them. The menus are arbitrary finite menus. In particular,
a finite law set can contain at most one vertex.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering.Vertices
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]
variable {s : R → ℕ} {i j w z : R} {A : Cell s → Set (PMF R)}

omit [Fintype R] [DecidableEq R] in
theorem Pair.orient (pair : Pair s i j) (wz : w ≠ z) :
    ∃ x y, Pair s x y ∧ y ≠ w ∧ x ≠ z := by
  by_cases jw : j = w
  · exact ⟨j,i,pair.symm,by rw [← jw]; exact pair.1,by rw [jw]; exact wz⟩
  by_cases iz : i = z
  · exact ⟨j,i,pair.symm,by rw [iz]; exact wz.symm,by rw [← iz]; exact pair.1.symm⟩
  exact ⟨i,j,pair,jw,iz⟩

omit [DecidableEq R] in
theorem choose_pair {a b : R} (wz : w ≠ z)
    (rest : ∀ x, x ≠ a → x ≠ b → s x = 0) : ∃ x y, Pair s x y := by
  by_cases eq : a = b
  · subst b
    have K : 1 < Fintype.card R := Fintype.one_lt_card_iff.mpr ⟨w,z,wz⟩
    obtain ⟨y,hy⟩ := Fintype.exists_ne_of_one_lt_card K a
    exact ⟨a,y,hy.symm,fun x h _ => rest x h h⟩
  exact ⟨a,b,eq,rest⟩

theorem round_segment (pair : Pair s i j) (wz : w ≠ z)
    (first : PMF.pure w ∈ roundOperator s A) (second : PMF.pure z ∈ roundOperator s A)
    (children : ∀ a, PMF.pure w ∈ A a → PMF.pure z ∈ A a →
      StartsSegment (A a) (PMF.pure w) ∨ StartsSegment (A a) (PMF.pure z)) :
    StartsSegment (roundOperator s A) (PMF.pure w) ∨
    StartsSegment (roundOperator s A) (PMF.pure z) := by
  obtain ⟨x,y,xy,yw,xz⟩ := pair.orient wz
  obtain ⟨p,a,left⟩ := corner xy yw first
  obtain ⟨q,b,right⟩ := corner xy.symm xz second
  let c := Function.update a y (b y)
  have cx : c x = a x := by simp [c,xy.1]
  have cy : c y = b y := by simp [c]
  rcases Corner.cross xy left right cx cy with line | hw
  · exact .inl line
  rcases Corner.cross xy.symm right left cy cx with line | hz
  · exact .inr line
  have le := Corner.include_cell xy left right cx cy
  exact (children c hw hz).imp (fun line => line.mono le) (fun line => line.mono le)

variable (order : ExplicitOrder R) {G : Game R}

/-- A segment starts at one of the given vertices, even if arbitrarily
many other equilibrium laws are also present. -/
theorem segment (two : TwoActive G) (wz : w ≠ z)
    (first : PMF.pure w ∈ G.sequentialValues order)
    (second : PMF.pure z ∈ G.sequentialValues order) :
    StartsSegment (G.sequentialValues order) (PMF.pure w) ∨
    StartsSegment (G.sequentialValues order) (PMF.pure z) := by
  induction G with
  | leaf v =>
    rw [sequentialValues_leaf,Set.mem_singleton_iff] at first second
    have same := first.trans second.symm
    have e := congrArg (fun p : PMF R => p w) same
    simp [wz] at e
  | round sizes next ih =>
    obtain ⟨⟨a,b,rest⟩,sub⟩ := two
    obtain ⟨x,y,hxy⟩ := choose_pair wz rest
    rw [sequentialValues_round] at first second ⊢
    exact round_segment hxy wz first second (fun c => ih c (sub c))

theorem infinite_of_two_vertices (two : TwoActive G) (wz : w ≠ z)
    (first : PMF.pure w ∈ G.sequentialValues order)
    (second : PMF.pure z ∈ G.sequentialValues order) :
    (G.sequentialValues order).Infinite := by
  rcases segment order two wz first second with h | h <;> exact h.infinite

theorem finite_vertices (two : TwoActive G) (finite : (G.sequentialValues order).Finite) :
    {w : R | PMF.pure w ∈ G.sequentialValues order}.Subsingleton := by
  intro w hw z hz
  by_contra ne
  exact infinite_of_two_vertices order two ne hw hz finite

end KFOL.Rounds.Game.Filtering.Vertices
