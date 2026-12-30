module

public import KFOL.Owner.Several.Model

/-! # Two stars with a common observer

Each side edge joins a centre to the token of its own colour. The central
edge carries the contribution that a bounded number of inputs cannot hide.
-/

@[expose] public section

namespace KFOL.Owner.Several.Paired

universe u v

abbrev Token (R : Type u) := Bool × R

variable {R : Type u} {D : Type v}

def Side (s d : R) (x y : Token R) : Prop :=
  d ≠ s ∧ x.1 = y.1 ∧ (x.2 = s ∧ y.2 = d ∨ x.2 = d ∧ y.2 = s)

def Centre (s i d : R) (x y : Token R) : Prop :=
  d = i ∧ x.1 ≠ y.1 ∧ x.2 = s ∧ y.2 = s

def Edge (s i d : R) (x y : Token R) : Prop := Side s d x y ∨ Centre s i d x y

variable {s i d d' : R} {x y : Token R}

theorem Edge.symm (e : Edge s i d x y) : Edge s i d y x := by
  unfold Edge Side Centre at *
  grind

theorem Edge.irrefl (s i d : R) (x : Token R) : ¬Edge s i d x x := by
  unfold Edge Side Centre
  grind

theorem Edge.unique (e : Edge s i d x y) (e' : Edge s i d' x y) : d = d' := by
  unfold Edge Side Centre at *
  grind

theorem Edge.ne (hi : i ≠ s) (e : Edge s i d x y) : d ≠ s :=
  e.elim And.left (fun he => he.1.symm ▸ hi)

inductive State (R : Type u)
  | tok (x : Token R)
  | base
  | gain
  | gate
  | high
  deriving DecidableEq

inductive Level
  | low
  | mid
  | full
  deriving DecidableEq

open State Level

instance : Nonempty (State R) := ⟨base⟩

/-- A token is a constant root. A gate can only be promoted to the top. -/
def add : State R → Level → State R
  | .tok x, _ => .tok x
  | _, .full => .high
  | .base, .mid => .gain
  | r, _ => r

def single : State R → Level
  | .tok _ | .high => .full
  | .gain => .mid
  | _ => .low

noncomputable def pair (s i d : R) (x y : Token R) : Level := by
  classical
  exact if Side s d x y then low else if Centre s i d x y then mid else full

open scoped Classical in
noncomputable def both (s i d : R) : State R → State R → Level
  | .tok x, .tok y => pair s i d x y
  | .tok _, _ | _, .tok _ | .high, _ | _, .high => .full
  | .gain, .gate | .gate, .gain => if d = s then .low else .mid
  | .gain, _ | _, .gain => .mid
  | _, _ => .low

noncomputable def algebra (ι : D ↪ R) (s i : R) : Ops D (State R) :=
  ⟨fun x y => add y (single x), fun j x y z => add x (both s i (ι j) y z)⟩

theorem pair_full (s i d : R) (x y : Token R) :
    pair s i d x y = full ↔ ¬Edge s i d x y := by
  classical
  unfold pair Edge
  split_ifs <;> simp_all

theorem both_self (s i d : R) (x : State R) : both s i d x x = single x := by
  cases x with
  | tok a => exact (pair_full _ _ _ a a).mpr (Edge.irrefl _ _ _ a)
  | _ => rfl

/-- Only the base root admits two results below the top. -/
def Outcome : State R → State R → Prop
  | .base, v => v = base ∨ v = gain ∨ v = high
  | .tok x, v => v = tok x
  | r, v => v = r ∨ v = high

theorem Outcome.add_right {r v : State R} (h : Outcome r v) (l : Level) :
    Outcome r (add v l) := by
  cases r <;> cases v <;> cases l <;> simp_all [Outcome, add]

theorem outcome {V : Type*} (ι : D ↪ R) (s i : R) (v : V → State R) (t : Owner.Term D V) :
    Outcome (v t.root) ((algebra ι s i).eval v t) := by
  induction t using Term.induction_owner with
  | var j => change Outcome (v j) (v j); cases v j <;> simp [Outcome]
  | step _ _ _ h => exact h.add_right _
  | guarded _ _ _ _ h _ _ => exact h.add_right _

end KFOL.Owner.Several.Paired
