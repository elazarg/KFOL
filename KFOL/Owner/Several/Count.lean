module

public import KFOL.Equational.Rooted.Single
public import KFOL.Owner.Several.Basis
public import KFOL.Reset.Basis

/-! # Counting equations for reset and any nonempty family of guards -/

@[expose] public section

namespace KFOL.Owner.Several

open Equational Rooted WinnerSet

variable {D R V : Type*}

def port : {k : ℕ} → Symbol D k → Fin k
  | _, .reset => 1
  | _, .guarded _ => 0

def product (D : Type*) : Product (Symbol D) where
  port := port
  term := Term.step (.var false) (.var true)
  right := rfl

theorem root_port (p : Owner.Term D V) : root port p = p.root := by
  induction p using Term.induction_owner with
  | var => rfl
  | step _ _ _ ih => exact ih
  | guarded _ _ _ _ ih _ _ => exact ih

theorem laws (ι : D ↪ R) :
    letI := (players ι).model
    (product D).Laws (WinnerSet R) := by
  let _ := (players ι).model
  have law := Reset.winnerSet_laws R
  refine ⟨?_,law.repeat_right,law.left_comm,?_⟩
  · intro k f x
    cases f with
    | reset => exact reset_self x
    | guarded d =>
      change (choice (ι d) x x).reset x = x
      simp
  · intro k f a
    cases f <;> exact law.repeat_right _ _

theorem count [Fintype D] [Fintype R] [Nonempty D] (ι : D ↪ R) (three : Fin 3 ↪ R) :
    letI := (players ι).model
    Minimum (Symbol D) (WinnerSet R) (Fintype.card D + 1) := by
  let _ := (players ι).model
  let _ := finite_signature D
  have pres : Preserves (product D).port (WinnerSet R) := by
    intro e valid
    change root port e.lhs = root port e.rhs
    rw [root_port,root_port]
    exact root_eq ι three _ _ valid
  obtain ⟨T,fin,basis,_⟩ := upper ι three
  have card : Nat.card (Op (Symbol D)) = Fintype.card D + 1 := by
    rw [Nat.card_congr (symbols D),Nat.card_eq_fintype_card,Fintype.card_option]
  have h := Fintype.card_pos (α := D)
  have two : 2 ≤ Nat.card (Op (Symbol D)) := by omega
  have ans := minimum (laws ι) pres ⟨T,fin,basis⟩ (.inl two)
  rwa [max_eq_right two,card] at ans

end KFOL.Owner.Several
