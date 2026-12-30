module

public import KFOL.Rounds.Predicates.Lottery

/-! # Running a round with named action types

Menus are in bijection with the finite move sets used in the arithmetic
proof. Exactly one tuple names each cell, including cells off the path.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison
open GameTheory.Languages.Bridges.FOSGToEFG

universe u v
variable {R : Type u} {M : R → Type v} [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)]

abbrev menuBounds (M : R → Type v) [∀ i, Fintype (M i)] :=
  sizes (Function.Embedding.refl R) M

def restore (x : (i : R) → M i) : (i : R) → Fin (menuBounds M i + 1) :=
  fun i => (decode (Function.Embedding.refl R) M i).symm (x i)

theorem restore_read (y : (i : R) → Fin (menuBounds M i + 1)) :
    restore (readMoves (Function.Embedding.refl R) y) = y := by
  funext i
  exact (decode (Function.Embedding.refl R) M i).symm_apply_apply _

theorem read_restore (x : (i : R) → M i) :
    readMoves (Function.Embedding.refl R) (restore x) = x := by
  funext i
  exact (decode (Function.Embedding.refl R) M i).apply_symm_apply _

def roundOf (g : ((i : R) → M i) → Game R) : Game R :=
  .round (menuBounds M) (g ∘ readMoves (Function.Embedding.refl R))

variable [Fintype R] [DecidableEq R]

theorem roundOf_iff (g : ((i : R) → M i) → Game R) (order : ExplicitOrder R) (q : PMF R) :
    q ∈ (roundOf g).sequentialValues order ↔
      ∃ p, (∀ x, p x ∈ (g x).sequentialValues order) ∧
        q ∈ laws (Function.Embedding.refl R) p := by
  let idR := Function.Embedding.refl R
  rw [roundOf,sequentialValues_round_iff]
  constructor
  · rintro ⟨f,hf,σ,hs,rfl⟩
    let p (x : (i : R) → M i) := f (restore x)
    have he : f = p ∘ readMoves idR := funext fun y => congrArg f (restore_read y).symm
    refine ⟨p,?_,readLaws idR σ,?_,?_⟩
    · intro x
      simpa only [Function.comp_apply,read_restore] using hf (restore x)
    · have h := (Observed.stage_nash_iff _ _ _).mp hs
      rw [he] at h
      exact (stable_read idR p σ).mp h
    · rw [he]
      exact outcome_read idR p σ
  · rintro ⟨p,hp,σ,hs,rfl⟩
    obtain ⟨τ,rfl⟩ := readLaws_onto idR σ
    exact ⟨p ∘ readMoves idR,fun _ => hp _,τ,
      (Observed.stage_nash_iff _ _ _).mpr ((stable_read idR p τ).mpr hs),
      (outcome_read idR p τ).symm⟩

end KFOL.Rounds.Game.Predicates
