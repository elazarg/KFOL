module

public import KFOL.Owner.Several.BareBasis
public import KFOL.Equational.Rooted.Single
public import KFOL.Reset.Basis

/-! # Counting equations with no reset symbol -/

@[expose] public section

namespace KFOL.Owner.Several.Bare

open Equational Rooted WinnerSet

variable {D R V : Type*}

def product (j : D) : Product (Guard D) where
  port := fun {_} f => match f with | .h _ => 0
  term := guard j (.var true) (.var false) (.var false)
  right := rfl

theorem product_root (j : D) (p : Term D V) : root (product j).port p = (lift p).root := by
  induction p with
  | var => rfl
  | @func k f a ih => cases f; exact ih 0

theorem preserves (ι : D ↪ R) (three : Fin 3 ↪ R) (j : D) :
    letI := reduced (players ι)
    Preserves (product j).port (WinnerSet R) := by
  let _ := reduced (players ι)
  intro e h
  rw [product_root,product_root]
  apply root_eq ι three
  intro v
  rw [eval_lift,eval_lift]
  exact h v

/-- On ambiguous inputs a guard takes a three-way union. -/
theorem only_iff (ι : D ↪ R) (three : Fin 3 ↪ R) (k : R) (j : V) (t : Term D V) :
    letI := reduced (players ι)
    let y := t.realize (fun x => marker three k (x ≠ j))
    y.Ambiguous ∧ (Only j t ↔ k ∉ y.val) := by
  let _ := reduced (players ι)
  let u : V → WinnerSet R := fun x => marker three k (x ≠ j)
  induction t with
  | var i =>
    refine ⟨marker_ambiguous three k (i ≠ j),?_⟩
    simp [FirstOrder.Language.Term.realize,Only]
  | @func n f a ih =>
    cases f with
    | h d =>
      change ((choice (ι d) ((a 1).realize u) ((a 2).realize u)).reset
        ((a 0).realize u)).Ambiguous ∧
          (Only j (.func (.h d) a) ↔ k ∉ ((choice (ι d) ((a 1).realize u)
            ((a 2).realize u)).reset ((a 0).realize u)).val)
      refine ⟨(ambiguous_reset _ _).mpr (ih 0).1,?_⟩
      rw [reset_of_ambiguous _ _ (ih 0).1,choice_of_ambiguous _ (ih 1).1 (ih 2).1]
      have all (p : Fin 3 → Prop) : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 := by
        refine ⟨fun h => ⟨h _,h _,h _⟩,?_⟩
        intro h i
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl <;> tauto
      simp only [Only,all,(ih 0).2,(ih 1).2,(ih 2).2,WinnerSet.union,Set.mem_union]
      tauto

theorem regular (ι : D ↪ R) (three : Fin 3 ↪ R) :
    letI := reduced (players ι)
    Regular (Guard D) (WinnerSet R) := by
  let _ := reduced (players ι)
  intro e h j
  rw [(only_iff ι three (three 0) j e.lhs).2,(only_iff ι three (three 0) j e.rhs).2,h]

theorem mul (ι : D ↪ R) (j : D) (x y : WinnerSet R) :
    letI := reduced (players ι)
    (product j).mul x y = x.reset y := diagonal ι j x y

theorem laws (ι : D ↪ R) (j : D) :
    letI := reduced (players ι)
    (product j).Laws (WinnerSet R) := by
  let _ := reduced (players ι)
  have law := Reset.winnerSet_laws R
  constructor
  · intro k f x
    cases f with
    | h d =>
      change (choice (ι d) x x).reset x = x
      simp
  · intro x y
    simp only [mul,law.repeat_right]
  · intro x y z
    simp only [mul,law.left_comm]
  · intro k f a
    cases f
    rw [mul]
    exact law.repeat_right _ _

theorem count [Fintype D] [Fintype R] [Nonempty D] (ι : D ↪ R) (three : Fin 3 ↪ R) :
    letI := reduced (players ι)
    Minimum (Guard D) (WinnerSet R) (max 2 (Fintype.card D)) := by
  let _ := reduced (players ι)
  let _ := Finite.of_equiv D (labels D).symm
  obtain ⟨j⟩ := ‹Nonempty D›
  obtain ⟨T,fin,basis,_⟩ := upper ι three
  have ans := minimum (laws ι j) (preserves ι three j) ⟨T,fin,basis⟩
    (.inr ⟨regular ι three,3,by decide,⟨.h j⟩⟩)
  rwa [Nat.card_congr (labels D),Nat.card_eq_fintype_card] at ans

end KFOL.Owner.Several.Bare
