module

public import KFOL.Equational.FiniteTables

/-! # Root arguments and a distinguished binary term

An operation's root argument names the input whose root is inherited by
the result. The reset product may be a term, so the count concerns only
the operation symbols in the original signature.
-/

@[expose] public section

namespace KFOL.Equational.Rooted

universe u v w

abbrev Op (σ : ℕ → Type u) := Σ k, σ k
abbrev Port (σ : ℕ → Type u) := ∀ {k}, σ k → Fin k

variable {σ : ℕ → Type u} {V : Type v} {N : Type*}

def root (port : Port σ) : Term σ V → V
  | .var x => x
  | .func f a => root port (a (port f))

theorem root_relabel (port : Port σ) (x : Term σ V) (f : V → N) :
    root port (x.relabel f) = f (root port x) := by
  induction x with
  | var => rfl
  | func g a ih => exact ih _

theorem root_subst (port : Port σ) (x : Term σ V) (f : V → Term σ N) :
    root port (x.subst f) = root port (f (root port x)) := by
  induction x with
  | var => rfl
  | func g a ih => exact ih _

structure Product (σ : ℕ → Type u) where
  port : Port σ
  term : Term σ Bool
  right : root port term = true

variable {M : Type w} [(language σ).Structure M]

abbrev op {k : ℕ} (f : σ k) (a : Fin k → M) :=
  FirstOrder.Language.Structure.funMap (L := language σ) f a

def Idem (σ : ℕ → Type u) (M : Type w) [(language σ).Structure M] :=
  ∀ {k} (f : σ k) (x : M), op f (fun _ => x) = x

theorem Idem.constant (h : Idem σ M) (x : M) (t : Term σ V) :
    t.realize (fun _ => x) = x := by
  induction t with
  | var => rfl
  | func f a ih =>
    simp only [FirstOrder.Language.Term.realize,ih]
    exact h f x

def Preserves (port : Port σ) (M : Type w) [(language σ).Structure M] :=
  ∀ e : Identity σ, e.Holds M → root port e.lhs = root port e.rhs

def Valid (M : Type w) [(language σ).Structure M] (x y : Term σ V) :=
  ∀ u : V → M, x.realize u = y.realize u

/-- Bind a finite set of variable names in the native identity syntax. -/
noncomputable def bind [Fintype V] (x y : Term σ V) : Identity σ :=
  ⟨_,x.relabel (Fintype.equivFin V),y.relabel (Fintype.equivFin V)⟩

theorem holds_bind [Fintype V] (x y : Term σ V) :
    (bind x y).Holds M ↔ Valid M x y := by
  constructor
  · intro h v
    have he := h (v ∘ (Fintype.equivFin V).symm)
    simpa only [bind, FirstOrder.Language.Term.realize_relabel, Function.comp_def,
      Equiv.symm_apply_apply] using he
  · intro h v
    change Fin (Fintype.card V) → M at v
    simp only [bind, FirstOrder.Language.Term.realize_relabel]
    exact h _

namespace Product

variable (P : Product σ)

def times (x y : Term σ V) : Term σ V := P.term.subst (fun b => if b then y else x)

def mul (x y : M) : M := P.term.realize (fun b => if b then y else x)

theorem times_root (x y : Term σ V) :
    root P.port (P.times x y) = root P.port y := by
  rw [times,root_subst,P.right]
  rfl

theorem realize_times (x y : Term σ V) (u : V → M) :
    (P.times x y).realize u = P.mul (x.realize u) (y.realize u) := by
  rw [times, FirstOrder.Language.Term.realize_subst]
  unfold mul
  congr 1
  funext b
  cases b <;> rfl

theorem self (h : Idem σ M) (x : M) : P.mul x x = x := by
  simp only [mul,ite_self]
  exact h.constant x _

/-- The laws needed of the given algebra before compression. -/
structure Laws (P : Product σ) (M : Type w) [(language σ).Structure M] : Prop where
  idem : Idem σ M
  right : ∀ x y : M, P.mul (P.mul x y) y = P.mul x y
  commute : ∀ x y z : M, P.mul x (P.mul y z) = P.mul y (P.mul x z)
  fixed : ∀ {k} (f : σ k) (a : Fin k → M), P.mul (op f a) (a (P.port f)) = op f a

/-- The properties recovered from the combined identity and idempotence. -/
structure Closure (P : Product σ) (M : Type w) [(language σ).Structure M] : Prop where
  idem : Idem σ M
  lift : ∀ {k} (f : σ k) (a : Fin k → M) (r : M), P.mul (a (P.port f)) r = a (P.port f) →
    P.mul (op f a) r = op f a
  unit : ∀ r x : M, P.mul x r = x → P.mul r x = x

variable {P}

theorem Laws.swap (h : P.Laws M) (z w r : M) :
    P.mul z (P.mul w r) = P.mul (P.mul w r) (P.mul z r) := by
  rw [h.commute (P.mul w r),h.right]

theorem Laws.closure (h : P.Laws M) : P.Closure M := by
  have self := P.self h.idem
  have left (r x : M) (hx : P.mul x r = x) : P.mul r x = x := by
    simpa only [hx,self] using h.swap r x r
  refine ⟨h.idem,?_,left⟩
  intro k f a r hr
  let x := a (P.port f)
  let w := op f a
  have hw : P.mul w x = w := h.fixed f a
  have eq : P.mul x (P.mul w r) = w := by rw [h.commute, show P.mul x r = x from hr, hw]
  calc
    _ = P.mul w (P.mul w r) := by rw [h.swap w w r,self]
    _ = P.mul (P.mul x (P.mul w r)) (P.mul w r) := congrArg (fun a => P.mul a _) eq.symm
    _ = _ := by rw [h.right,eq]

theorem Closure.term_fixed (h : P.Closure M) (t : Term σ V) (v : V → M) :
    P.mul (t.realize v) (v (root P.port t)) = t.realize v := by
  induction t with
  | var j => exact P.self h.idem _
  | func f a ih =>
    exact h.lift f (fun j => (a j).realize v) _ (ih _)

end Product
end KFOL.Equational.Rooted
