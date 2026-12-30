module

public import KFOL.Equational.Rooted.Basic

/-! # A chain visiting each root argument

In every idempotent algebra, the off-path variables can collapse any
chosen set of steps. Thus the chain tests each operation on arbitrary
arguments with prescribed root status.
-/

@[expose] public section

namespace KFOL.Equational.Rooted.Product

variable {σ : ℕ → Type*} {M : Type*} [(language σ).Structure M] (P : Product σ)

structure Chain (P : Product σ) where
  V : Type
  [finite : Fintype V]
  term : Term σ V
  r : V
  rooted : root P.port term = r

attribute [instance] Chain.finite

namespace Chain

def start : Chain P := ⟨Bool,P.term,true,P.right⟩

variable {P}

def extend (Y : Chain P) {k : ℕ} (f : σ k) : Chain P where
  V := Y.V ⊕ Fin k
  term := .func f (fun i =>
    if i = P.port f then Y.term.relabel Sum.inl else .var (Sum.inr i))
  r := Sum.inl Y.r
  rooted := by rw [root,ite_eq_left rfl,root_relabel,Y.rooted]

def Can (Y : Chain P) (r x : M) : Prop :=
  ∃ v : Y.V → M, v Y.r = r ∧ Y.term.realize v = x

theorem feed {k : ℕ} {r : M} {Y : Chain P} (f : σ k) (a : Fin k → M)
    (h : Y.Can r (a (P.port f))) : (Y.extend f).Can r (op f a) := by
  obtain ⟨v,hr,hv⟩ := h
  refine ⟨Sum.elim v a,hr,?_⟩
  change op f (fun i => FirstOrder.Language.Term.realize (L := language σ) (Sum.elim v a)
    (if i = P.port f then Y.term.relabel Sum.inl else .var (Sum.inr i))) = op f a
  apply congrArg (op f)
  funext i
  by_cases hi : i = P.port f
  · subst i
    rw [ite_eq_left rfl, FirstOrder.Language.Term.realize_relabel]
    exact hv
  · rw [ite_eq_right hi]; rfl

theorem Can.pass {k : ℕ} {r t : M} {Y : Chain P} (h : Y.Can r t) (idem : Idem σ M)
    (f : σ k) : (Y.extend f).Can r t :=
  (idem f t) ▸ feed f (fun _ => t) h

variable (P)

def build : List (Op σ) → Chain P
  | [] => start P
  | f :: rest => (build rest).extend f.2

theorem product (idem : Idem σ M) (l : List (Op σ)) (r y : M) :
    (build P l).Can r (P.mul y r) := by
  induction l with
  | nil => exact ⟨fun b : Bool => if b then r else y,rfl,rfl⟩
  | cons f l ih => exact ih.pass idem f.2

theorem sample (idem : Idem σ M) (l : List (Op σ)) {k} (f : σ k) (hf : ⟨k,f⟩ ∈ l)
    (a : Fin k → M) (r : M) (ha : P.mul (a (P.port f)) r = a (P.port f)) :
    (build P l).Can r (op f a) := by
  induction l with
  | nil => simp at hf
  | cons g l ih =>
    rcases List.mem_cons.mp hf with eq | h
    · subst g
      exact feed f a (by rw [← ha]; exact product P idem l _ _)
    · exact (ih h).pass idem g.2

/-- The specialization obtained by setting all basis inputs to one value. -/
def Calibrates {P : Product σ} (Y : Chain P) (M : Type*) [(language σ).Structure M] : Prop :=
  ∀ (v : Y.V → M) z, P.mul z (Y.term.realize v) =
    P.mul (P.mul (Y.term.realize v) (v Y.r)) (P.mul z (v Y.r))

variable {P}

theorem Calibrates.fixed {Y : Chain P} (h : Y.Calibrates M) (idem : Idem σ M)
    {r x : M} (can : Y.Can r x) : P.mul x r = x := by
  obtain ⟨v,rfl,rfl⟩ := can
  have e := h v (Y.term.realize v)
  rw [P.self idem,P.self idem] at e
  exact e.symm

theorem closure (l : List (Op σ)) (all : ∀ f, f ∈ l) (idem : Idem σ M)
    (h : (build P l).Calibrates M) : P.Closure M := by
  refine ⟨idem,?_,?_⟩
  · intro k f a r ha
    exact h.fixed idem (sample P idem l f (all _) a r ha)
  · intro r x hx
    have can : (build P l).Can r x := by rw [← hx]; exact product P idem _ _ _
    obtain ⟨v,hv,he⟩ := can
    have e := h v r
    rwa [he,hv,P.self idem,hx,hx] at e

end Chain
end KFOL.Equational.Rooted.Product
