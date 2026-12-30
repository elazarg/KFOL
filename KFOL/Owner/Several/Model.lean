module

public import KFOL.Owner.Basic
public import KFOL.Equational.Locality

/-! # Guarded choices for a specified set of players

The signature has one ternary operation for each label in D. The embedding
into the player set R controls how many players have no such operation.
-/

@[expose] public section

namespace KFOL.Owner.Several

universe u v w z

open Equational

structure Ops (D : Type u) (M : Type v) where
  f : M → M → M
  h : D → M → M → M → M

variable {D : Type u} {M : Type v} {R : Type w} {V : Type z}

@[instance_reducible] def Ops.model (A : Ops D M) : (language (Symbol D)).Structure M where
  funMap g a := match g with
    | .reset => A.f (a 0) (a 1)
    | .guarded i => A.h i (a 0) (a 1) (a 2)
  RelMap g := nomatch g

noncomputable def players (ι : D ↪ R) : Ops D (WinnerSet R) :=
  ⟨WinnerSet.reset, fun i => WinnerSet.guardedChoice (ι i)⟩

noncomputable def Ops.eval (A : Ops D M) (v : V → M) (p : Owner.Term D V) : M :=
  let _ := A.model
  p.realize v

@[simp] theorem Ops.var (A : Ops D M) (v : V → M) (j : V) :
    A.eval v (.var j) = v j := rfl

@[simp] theorem Ops.step (A : Ops D M) (v : V → M) (p q : Owner.Term D V) :
    A.eval v (Term.step p q) = A.f (A.eval v p) (A.eval v q) := rfl

@[simp] theorem Ops.guarded (A : Ops D M) (v : V → M) (i : D) (p q t : Owner.Term D V) :
    A.eval v (Term.guarded i p q t) = A.h i (A.eval v p) (A.eval v q) (A.eval v t) := rfl

@[simp] theorem players_reset (ι : D ↪ R) :
    (players ι).f = WinnerSet.reset := rfl

@[simp] theorem players_guard (ι : D ↪ R) (i : D) (x y z : WinnerSet R) :
    (players ι).h i x y z = (WinnerSet.choice (ι i) y z).reset x := rfl

open WinnerSet

theorem atom_root (ι : D ↪ R) (p : Owner.Term D V) (v : V → R) :
    (players ι).eval (singleton ∘ v) p = singleton (v p.root) := by
  induction p using Term.induction_owner with
  | var => rfl
  | step p q _ ih => simp [ih]
  | guarded i x y z ih _ _ => simp [ih]

theorem root_eq (ι : D ↪ R) (three : Fin 3 ↪ R) (p q : Owner.Term D V)
    (valid : ∀ v, (players ι).eval v p = (players ι).eval v q) : p.root = q.root := by
  classical
  by_contra ne
  let v : V → R := fun j => if j = p.root then three 0 else three 1
  have h := valid (singleton ∘ v)
  rw [atom_root, atom_root, singleton_inj] at h
  simp [v, Ne.symm ne] at h

/-- A marker can be realized at an ambiguous value with either truth value. -/
theorem marker_exists (three : Fin 3 ↪ R) (k : R) (p : Prop) :
    ∃ A : WinnerSet R, A.Ambiguous ∧ (k ∈ A.val ↔ p) := by
  classical
  obtain ⟨a, ha, _⟩ := exists_role_outside_pair three k k
  obtain ⟨b, hb, hba⟩ := exists_role_outside_pair three k a
  have pair : ∀ x y : R, x ≠ y → ((singleton x).union (singleton y)).Ambiguous := by
    intro x y hn r he
    obtain ⟨h, h'⟩ := (union_eq_singleton_iff _ _ _).mp he
    exact hn (singleton_inj.mp (h.trans h'.symm))
  by_cases hp : p
  · exact ⟨_, pair a k ha, by simp [hp]⟩
  · exact ⟨_, pair b a hba, by simp [hp, Ne.symm ha, Ne.symm hb]⟩

noncomputable def marker (three : Fin 3 ↪ R) (k : R) (p : Prop) :=
  (marker_exists three k p).choose

@[simp] theorem marker_ambiguous (three : Fin 3 ↪ R) (k : R) (p : Prop) :
    (marker three k p).Ambiguous := (marker_exists three k p).choose_spec.1

@[simp] theorem marker_win (three : Fin 3 ↪ R) (k : R) (p : Prop) :
    k ∈ (marker three k p).val ↔ p := (marker_exists three k p).choose_spec.2

/-- A source that wins needs only the test on the opposite operand. -/
theorem source_win (k d : R) (X Y : WinnerSet R) :
    k ∈ (choice d X Y).val ↔
      (k ∈ X.val ∧ (k = d ∨ Y ≠ singleton d)) ∨
      (k ∈ Y.val ∧ (k = d ∨ X ≠ singleton d)) := by
  by_cases h : k = d
  · subst d
    simp [mem_choice_owner]
  rw [mem_choice_other _ _ (Ne.symm h)]
  have hx : k ∈ X.val → X ≠ singleton d := by rintro hx rfl; exact h hx
  have hy : k ∈ Y.val → Y ≠ singleton d := by rintro hy rfl; exact h hy
  tauto

theorem atomic_source (k d a b : R) :
    k ∈ (choice d (singleton a) (singleton b)).val ↔
      (a = k ∧ (k = d ∨ b ≠ d)) ∨ (b = k ∧ (k = d ∨ a ≠ d)) := by
  simp [source_win, eq_comm]

end KFOL.Owner.Several
