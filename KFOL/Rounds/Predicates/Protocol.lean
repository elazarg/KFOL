module

public import KFOL.Rounds.Predicates.Accounting

/-! # Roles, normal moves, and the signed checker

There are two distinguished players A and B. The remaining roles are
indexed by U, including the observer. A can accept or choose a signed
test. B can quit or play normally. Every normal menu contains a spare and
one mark per hole. Unused slots act as additional spares.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison

universe u
variable {U H V T : Type u}

abbrev Actor (U : Type u) := Option (Option U)
abbrev A : Actor U := none
abbrev B : Actor U := some none
abbrev P (i : U) : Actor U := some (some i)

abbrev Move (H V : Type u) := Option (H ⊕ V × Bool)
abbrev mark (h : H) : Move H V := some (.inl h)
abbrev slot (v : V) (s : Bool) : Move H V := some (.inr (v,s))

abbrev Menu (U H V T : Type u) : Actor U → Type u
  | none => Audit T
  | some none => Option (Move H V)
  | some (some _) => Move H V

instance [Fintype H] [Fintype V] [Fintype T] (i : Actor U) : Fintype (Menu U H V T i) := by
  rcases i with _ | _ | i <;> simp only [Menu] <;> infer_instance

instance (i : Actor U) : Nonempty (Menu U H V T i) := by
  rcases i with _ | _ | i <;> simp only [Menu] <;> infer_instance

abbrev Tuple (U H V T : Type u) := (i : Actor U) → Menu U H V T i
abbrev Stage (U H V T : Type u) := Tuple U H V T → PMF (Actor U)
abbrev Tests (U H V T : Type u) := T → Tuple U H V T → ℝ
abbrev Reference (U H V : Type u) := Move H V → PMF (Actor U)
abbrev Strategy (U H V T : Type u) := Mix (Menu U H V T)

abbrev players (U : Type u) := Function.Embedding.refl (Actor U)

def Normal (x : Tuple U H V T) : Prop := x A = none ∧ x B ≠ none

def Fallback (x : Tuple U H V T) : Prop := x A ≠ none ∧ x B = none

def ref (b : Reference U H V) (i : Actor U) (x : Tuple U H V T) : ℝ :=
  weights (b ((x B : Option (Move H V)).getD none)) i

variable [Fintype U]

def Agree (σ : Strategy U H V T) : Prop := ∀ x ∈ (independentProduct σ).support, Normal x

def Pass (f : Tests U H V T) (σ : Strategy U H V T) : Prop :=
  ∀ t, expect (independentProduct σ) (f t) = 0

def benchmark (b : Reference U H V) (σ : Strategy U H V T) (i : Actor U) : ℝ :=
  expect (independentProduct σ) (ref b i)

variable [DecidableEq U]

abbrev response (p : Stage U H V T) (i : Actor U) (a : Menu U H V T i) :=
  atMove (players U) p i a

abbrev value (p : Stage U H V T) (σ : Strategy U H V T) (i : Actor U) (a : Menu U H V T i) :=
  gain (players U) p σ i a

/-- Conditions on the cells needed for the deviation budget argument.
In particular, the acceptance cells need only fix the spare deviation.
Their consequences for marks are treated separately. -/
structure Rules (o : U) (p : Stage U H V T) (b : Reference U H V) (f : Tests U H V T) : Prop where
  first (m) : 1 / 2 ≤ weights (b m) A
  second (m) : weights (b m) B = 1 / 4
  check (x t s) : response p A (some (t,s)) x =
    if x B = none then 1 / 4 else ref b A x + (if s then f t x else -f t x)
  quit (x) : response p B none x = if x A = none then 1 / 4 else 3 / 4
  spare (x) (i) : Normal x → response p (P i) none x = ref b (P i) x
  mismatch (x) : x A = none → x B = none → response p (P o) none x = 3 / 4
  loses (x) : Fallback x → weights (p x) (P o) = 0

/-- A secures the average of opposite signs, B quits, others use spares. -/
def secure (p : Stage U H V T) (b : Reference U H V) : Actor U → Tuple U H V T → ℝ
  | none, x => if x B = none then 1 / 4 else ref b A x
  | some none, x => response p B none x
  | some (some i), x => response p (P i) none x

variable [Fintype H] [Fintype V] [Fintype T]

theorem benchmark_sum (b : Reference U H V) (σ : Strategy U H V T) :
    ∑ i, benchmark b σ i = 1 := by
  unfold benchmark
  rw [← mean_sum]
  simp only [ref, mass, expect_constant]

end KFOL.Rounds.Game.Predicates
