module

public import KFOL.Owner.Several.Model

/-! # Transfer of bounded identities between guarded algebras -/

@[expose] public section

namespace KFOL.Owner.Several

open Equational

universe u v w z

variable {D : Type u} {M : Type v} {N : Type w} {V : Type z}

def Transfers (A : Ops D M) (B : Ops D N) (n : ℕ) : Prop :=
  let _ := A.model
  let _ := B.model
  ∀ e : Identity (Symbol D), e.arity ≤ n → e.Holds M → e.Holds N

theorem Transfers.terms {A : Ops D M} {B : Ops D N} {n : ℕ}
    (h : Transfers A B n) [Fintype V] (bound : Fintype.card V ≤ n)
    (p q : Owner.Term D V) (valid : ∀ u, A.eval u p = A.eval u q)
    (v : V → N) : B.eval v p = B.eval v q := by
  let _ := A.model
  let _ := B.model
  let f := Fintype.equivFin V
  let e : Identity (Symbol D) := ⟨_, p.relabel f, q.relabel f⟩
  have ok : e.Holds M := by
    intro u
    simp only [e, FirstOrder.Language.Term.realize_relabel]
    exact valid _
  have he := h e bound ok (v ∘ f.symm)
  simp only [e, FirstOrder.Language.Term.realize_relabel, Function.comp_def,
    Equiv.symm_apply_apply] at he
  exact he

theorem basis_transfer (A : Ops D M) (B : Ops D N) [Nonempty N]
    (T : Theory (Symbol D)) (n : ℕ) :
    letI := A.model
    letI := B.model
    IsBasis M T → Models T N → Transfers A B n := by
  let _ := A.model
  let _ := B.model
  intro hT hm e _ he
  exact (hT.inVariety hm).2 _ he

/-- Access just the operations of an arbitrary model. -/
def ops (D : Type u) (M : Type v) [(language (Symbol D)).Structure M] : Ops D M where
  f x y := FirstOrder.Language.Structure.funMap (L := language (Symbol D))
    .reset (fun i => if i = 0 then x else y)
  h d x y z := FirstOrder.Language.Structure.funMap (L := language (Symbol D))
    (.guarded d) (fun i => if i = 0 then x else if i = 1 then y else z)

theorem eval_ops [(language (Symbol D)).Structure M] (v : V → M) (p : Owner.Term D V) :
    (ops D M).eval v p = p.realize v := by
  induction p using Term.induction_owner with
  | var => rfl
  | step p q hp hq =>
    rw [Ops.step, hp, hq]
    simp only [ops, Term.step, FirstOrder.Language.Term.realize]
    congr 1
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  | guarded d p q r hp hq hr =>
    rw [Ops.guarded, hp, hq, hr]
    simp only [ops, Term.guarded, FirstOrder.Language.Term.realize]
    congr 1
    funext i
    by_cases hi : i = 0
    · simp [hi]
    · by_cases hj : i = 1 <;> simp [hi, hj]

def Ops.reduct (A : Ops D M) (d : D) : Ops Unit M := ⟨A.f, fun _ => A.h d⟩

theorem Ops.with_owner (A : Ops D M) (d : D) (v : V → M) (p : Owner.Term Unit V) :
    A.eval v (p.withOwner d) = (A.reduct d).eval v p := by
  induction p using Term.induction_owner with
  | var => rfl
  | step p q hp hq =>
    change A.f (A.eval v (p.withOwner d)) (A.eval v (q.withOwner d)) = _
    rw [hp, hq]
    rfl
  | guarded _ x y z hx hy hz =>
    change A.h d (A.eval v (x.withOwner d)) (A.eval v (y.withOwner d))
      (A.eval v (z.withOwner d)) = _
    rw [hx, hy, hz]
    rfl

theorem Transfers.reduct {A : Ops D M} {B : Ops D N} {n : ℕ}
    (h : Transfers A B n) (d : D) : Transfers (A.reduct d) (B.reduct d) n := by
  intro e bound vld v
  change (B.reduct d).eval v e.lhs = (B.reduct d).eval v e.rhs
  rw [← Ops.with_owner, ← Ops.with_owner]
  apply h.terms (by simpa using bound)
  intro w
  rw [Ops.with_owner, Ops.with_owner]
  exact vld w

end KFOL.Owner.Several
