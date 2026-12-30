module

public import KFOL.Owner.Several.Basis

/-! # Defining reset in the language with guards alone

A guard with two equal alternatives implements reset. Both translations
keep the original variable type. This matters for the variable bound.
-/

@[expose] public section

namespace KFOL.Owner.Several.Bare

open Equational

universe u v w

inductive Guard (D : Type u) : ℕ → Type u
  | h (d : D) : Guard D 3

def labels (D : Type u) : (Σ k, Guard D k) ≃ D where
  toFun := fun ⟨_,f⟩ => match f with | .h i => i
  invFun := fun i => ⟨3,.h i⟩
  left_inv := by rintro ⟨_,f⟩; cases f; rfl
  right_inv := fun _ => rfl

abbrev Term (D : Type u) (V : Type v) := Equational.Term (Guard D) V
variable {D : Type u} {V : Type v} {M : Type w}

@[instance_reducible] def reduced (A : Ops D M) : (language (Guard D)).Structure M where
  funMap f a := match f with | .h d => A.h d (a 0) (a 1) (a 2)
  RelMap f := nomatch f

def guard (d : D) (x y z : Term D V) : Term D V :=
  .func (.h d) (fun i => if i = 0 then x else if i = 1 then y else z)

def lift : Term D V → Owner.Term D V
  | .var i => .var i
  | .func (.h d) a => .func (.guarded d) (fun i => lift (a i))

def hide (j : D) : Owner.Term D V → Term D V
  | .var i => .var i
  | .func .reset a => guard j (hide j (a 1)) (hide j (a 0)) (hide j (a 0))
  | .func (.guarded d) a => .func (.h d) (fun i => hide j (a i))

def Diagonal (j : D) (A : Ops D M) := ∀ x y, A.h j y x x = A.f x y

theorem diagonal {R : Type*} (ι : D ↪ R) (j : D) : Diagonal j (players ι) := by
  intro x y
  simp

theorem eval_lift (A : Ops D M) (v : V → M) (p : Term D V) :
    letI := reduced A
    A.eval v (lift p) = p.realize v := by
  let _ := reduced A
  induction p with
  | var => rfl
  | @func k f a ih =>
    cases f with
    | h d =>
      change A.h d (A.eval v (lift (a 0))) (A.eval v (lift (a 1))) (A.eval v (lift (a 2))) = _
      rw [ih,ih,ih]
      rfl

theorem eval_hide {j : D} {A : Ops D M} (h : Diagonal j A)
    (v : V → M) (p : Owner.Term D V) :
    letI := reduced A
    A.eval v p = (hide j p).realize v := by
  let _ := reduced A
  induction p using Owner.Term.induction_owner with
  | var => rfl
  | step p q hp hq =>
    rw [Ops.step,← h,hp,hq]
    rfl
  | guarded d p q r hp hq hr =>
    rw [Ops.guarded,hp,hq,hr]
    rfl

section

variable (j : D) (M : Type w) [(language (Guard D)).Structure M]

def ternary (d : D) (x y z : M) : M :=
  FirstOrder.Language.Structure.funMap (L := language (Guard D))
    (.h d) (fun i => if i = 0 then x else if i = 1 then y else z)

def expand : Ops D M := ⟨fun x y => ternary M j y x x,ternary M⟩

theorem expanded (p : Term D V) (v : V → M) :
    (expand j M).eval v (lift p) = p.realize v := by
  induction p with
  | var => rfl
  | @func k f a ih =>
    cases f with
    | h d =>
      change ternary M d ((expand j M).eval v (lift (a 0)))
        ((expand j M).eval v (lift (a 1))) ((expand j M).eval v (lift (a 2))) = _
      rw [ih,ih,ih]
      simp only [ternary, FirstOrder.Language.Term.realize]
      congr 1
      funext i
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases h with rfl | rfl | rfl <;> rfl

theorem hidden (p : Owner.Term D V) (v : V → M) :
    (expand j M).eval v p = (hide j p).realize v := by
  have hd : Diagonal j (expand j M) := fun _ _ => rfl
  exact ((eval_hide hd v p).trans (eval_lift _ _ _).symm).trans (expanded j M _ v)

end

/-- Two variables suffice to impose the diagonal in any expansion. -/
theorem diagonal_of_transfer {R : Type*} {A : Ops D M} {ι : D ↪ R} {n : ℕ}
    (h : Transfers (players ι) A n) (two : 2 ≤ n) (j : D) : Diagonal j A := by
  let x : Owner.Term D Bool := .var false
  let y : Owner.Term D Bool := .var true
  intro a b
  exact h.terms (by simpa using two) (Owner.Term.guarded j y x x) (Owner.Term.step x y)
    (fun u => diagonal ι j (u false) (u true)) (fun i => if i then b else a)

end KFOL.Owner.Several.Bare
