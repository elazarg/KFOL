module

public import KFOL.Rounds.Comparison.Padding

/-! # Inclusion by equality with an intersection

The two witness blocks are independent. A further family of linear
equations identifies just their visible coordinates.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Comparison
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {V W E F R : Type u} {owner : Seat ↪ R}

namespace Quadratic

def diff [DecidableEq V] (a b : V) : Quadratic V where
  constant := 0
  linear x := (if a = x then 1 else 0) - (if b = x then 1 else 0)
  product _ _ := 0

theorem eval_diff [Fintype V] [DecidableEq V] (a b : V) (z : V → ℝ) :
    (diff a b).eval z = z a - z b := by
  simp [eval, diff, sub_mul, Finset.sum_sub_distrib]

end Quadratic

namespace Presentation

abbrev Index (owner : Seat ↪ R) := Bool ⊕ Outside owner

variable (P : Presentation owner V E) (D : Presentation owner W F)

def index : Index owner → V
  | .inl false => P.first
  | .inl true => P.second
  | .inr r => P.labels r

theorem project_eq_iff (x : V → ℝ) (y : W → ℝ) :
    P.project x = D.project y ↔ ∀ k, x (P.index k) = y (D.index k) := by
  simp only [project, Prod.mk.injEq, funext_iff]
  constructor
  · rintro ⟨hx,hy,hp⟩ ((_ | _) | r)
    · exact hx
    · exact hy
    · exact hp r
  · exact fun h => ⟨h (.inl false), h (.inl true), fun r => h (.inr r)⟩

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def intersection : Presentation owner (V ⊕ W) (E ⊕ F ⊕ Index owner) where
  equations
    | .inl e => (P.equations e).rename Sum.inl
    | .inr (.inl f) => (D.equations f).rename Sum.inr
    | .inr (.inr k) => Quadratic.diff (.inl (P.index k)) (.inr (D.index k))
  first := .inl P.first
  second := .inl P.second
  labels := P.labels.trans Function.Embedding.inl
  disjoint r h := P.disjoint r (Sum.inl.inj h)

theorem intersection_solution (z : V ⊕ W → ℝ) :
    Solution (P.intersection D).equations z ↔
      Solution P.equations (z ∘ Sum.inl) ∧ Solution D.equations (z ∘ Sum.inr) ∧
      P.project (z ∘ Sum.inl) = D.project (z ∘ Sum.inr) := by
  rw [project_eq_iff]
  constructor
  · rintro ⟨hz,he⟩
    refine ⟨⟨fun a => hz (.inl a),?_⟩,⟨fun b => hz (.inr b),?_⟩,?_⟩
    · intro e
      simpa only [intersection, Quadratic.eval_rename] using he (.inl e)
    · intro f
      simpa only [intersection, Quadratic.eval_rename] using he (.inr (.inl f))
    · intro k
      simpa only [intersection, Quadratic.eval_diff, sub_eq_zero, Function.comp_apply]
        using he (.inr (.inr k))
  · rintro ⟨hx,hy,hp⟩
    constructor
    · rintro (a | b)
      · exact hx.1 a
      · exact hy.1 b
    · rintro (e | f | k)
      · simpa only [intersection, Quadratic.eval_rename] using hx.2 e
      · simpa only [intersection, Quadratic.eval_rename] using hy.2 f
      · simpa only [intersection, Quadratic.eval_diff, sub_eq_zero, Function.comp_apply] using hp k

theorem intersection_presented :
    (P.intersection D).presented = P.presented ∩ D.presented := by
  ext a
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hx,hy,hp⟩ := (P.intersection_solution D z).mp hz
    exact ⟨⟨_,hx,rfl⟩,⟨_,hy,hp⟩⟩
  · rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,hp⟩⟩
    exact ⟨Sum.elim x y,(P.intersection_solution D _).mpr ⟨hx,hy,hp⟩,rfl⟩

variable [Fintype E] [Fintype F] [Fintype R] [DecidableEq R] [Fintype (Outside owner)]

theorem inclusion_by_equivalence (order : ExplicitOrder R) (o : R) :
    (∀ C : Context R, C.BooleanMenus →
      (o ∈ possibleWinners ((C.fill (P.extend (Function.Embedding.inl (β := W))).game).sequentialValues order) ↔
       o ∈ possibleWinners ((C.fill (P.intersection D).game).sequentialValues order))) ↔
        P.presented ⊆ D.presented := by
  rw [equivalence, extend_presented, intersection_presented]
  exact ⟨fun h => h ▸ Set.inter_subset_right, fun h => (Set.inter_eq_self_of_subset_left h).symm⟩

end Presentation

end KFOL.Rounds.Game.Comparison
