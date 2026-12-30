module

public import KFOL.Equational.Rooted.Basic

/-! # Combining finitely many equations at a common root

Each factor has fresh variables except for the shared root. Multiplying
by the root on either side has no effect on a fixed value, so collapsing
all variables of one block recovers the other.
-/

@[expose] public section

namespace KFOL.Equational.Rooted.Product

variable {σ : ℕ → Type*} {M : Type*} [(language σ).Structure M] (P : Product σ)

structure Factors (P : Product σ) where
  V : Type
  [finite : Fintype V]
  s : V
  left : Term σ V
  right : Term σ V
  lhs : root P.port left = s
  rhs : root P.port right = s

attribute [instance] Factors.finite

namespace Factors

def empty : Factors P := ⟨Unit, (), .var (), .var (),rfl,rfl⟩

variable {P} (F : Factors P) (e : Identity σ)

def index (j : Fin e.arity) : F.V ⊕ Fin e.arity :=
  if j = root P.port e.lhs then .inl F.s else .inr j

def join : Factors P where
  V := F.V ⊕ Fin e.arity
  s := .inl F.s
  left := P.times (e.lhs.relabel (F.index e)) (F.left.relabel Sum.inl)
  right := P.times (e.rhs.relabel (F.index e)) (F.right.relabel Sum.inl)
  lhs := by rw [times_root,root_relabel,F.lhs]
  rhs := by rw [times_root,root_relabel,F.rhs]

theorem joined (u : F.V → M) (v : Fin e.arity → M)
    (hs : u F.s = v (root P.port e.lhs)) :
    (F.join e).left.realize (Sum.elim u v) = (F.join e).right.realize (Sum.elim u v) ↔
    P.mul (e.lhs.realize v) (F.left.realize u) =
      P.mul (e.rhs.realize v) (F.right.realize u) := by
  have eq : Sum.elim u v ∘ F.index e = v := by
    funext j
    by_cases hj : j = root P.port e.lhs <;> simp [index,hj,hs]
  simp only [join,realize_times,FirstOrder.Language.Term.realize_relabel,eq,
    show Sum.elim u v ∘ Sum.inl = u from rfl]

theorem merge (base : Valid M F.left F.right) (ok : e.Holds M) :
    Valid M (F.join e).left (F.join e).right := by
  intro v
  change F.V ⊕ Fin e.arity → M at v
  simp only [join,realize_times,FirstOrder.Language.Term.realize_relabel]
  rw [base,ok]

theorem recover (law : P.Closure M) (same : root P.port e.lhs = root P.port e.rhs)
    (ok : Valid M (F.join e).left (F.join e).right) :
    e.Holds M ∧ Valid M F.left F.right := by
  constructor
  · intro v
    let s := v (root P.port e.lhs)
    have h := (F.joined e (fun _ => s) v rfl).mp (ok _)
    have r := law.term_fixed e.rhs v
    rw [← same] at r
    rwa [Idem.constant law.idem,Idem.constant law.idem,show s = v (root P.port e.lhs) from rfl,
      law.term_fixed e.lhs v,r] at h
  · intro u
    have h := (F.joined e u (fun _ => u F.s) rfl).mp (ok _)
    have hl := law.term_fixed F.left u
    have hr := law.term_fixed F.right u
    rw [F.lhs] at hl
    rw [F.rhs] at hr
    rwa [Idem.constant law.idem,Idem.constant law.idem,law.unit _ _ hl,law.unit _ _ hr] at h

variable (P)

def build : List (Identity σ) → Factors P
  | [] => empty P
  | t :: ts => (build ts).join t

theorem valid (l : List (Identity σ)) (all : ∀ e ∈ l, e.Holds M) :
    Valid M (build P l).left (build P l).right := by
  induction l with
  | nil => exact fun _ => rfl
  | cons t ts ih =>
    exact merge _ _ (ih fun e he => all e (List.mem_cons_of_mem _ he)) (all t List.mem_cons_self)

theorem unpack (l : List (Identity σ))
    (roots : ∀ e ∈ l, root P.port e.lhs = root P.port e.rhs)
    (law : P.Closure M) (ok : Valid M (build P l).left (build P l).right) :
    ∀ e ∈ l, e.Holds M := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨ht,hf⟩ := recover (build P ts) t law (roots t List.mem_cons_self) ok
    intro e he
    rcases List.mem_cons.mp he with rfl | hm
    · exact ht
    · exact ih (fun q h => roots q (List.mem_cons_of_mem _ h)) hf _ hm

end Factors
end KFOL.Equational.Rooted.Product
