module

public import KFOL.Rounds.Predicates.Template

/-! # Polynomial constraints for a public context tree

A round introduces one mixed strategy and one continuation law at every
tuple. Pure deviations suffice. Every inequality is polynomial in the
current block of variables. The child predicates see the same hole laws.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates.Template
open GameTheory.Math.Probability Comparison

universe u
variable {R H : Type u}

/-- The external coordinates give all hole probabilities and one output law. -/
abbrev Boundary (R H : Type u) := (H × R) ⊕ R

/-- A local witness gives role-action probabilities and the continuation
probabilities of each possible winner, including at unreached tuples. -/
abbrev Block (s : R → ℕ) := ((i : R) × Actions s i) ⊕ (Moves s × R)

namespace Block

variable {s : R → ℕ} (w : Block s → ℝ)

def mixed (i : R) (a : Actions s i) : ℝ := w (.inl ⟨i,a⟩)
def prize (x : Moves s) (i : R) : ℝ := w (.inr (x,i))

def child (a : Boundary R H → ℝ) (x : Moves s) : Boundary R H → ℝ :=
  Sum.elim (a ∘ Sum.inl) (prize w x)

variable [Fintype R] [DecidableEq R]

def chance (x : Moves s) : ℝ := ∏ i, mixed w i (x i)

def actual (i : R) : ℝ := ∑ x : Moves s, chance w x * prize w x i

def deviation (i : R) (b : Actions s i) : ℝ :=
  ∑ x : Moves s, chance w x * prize w (Function.update x i b) i

def checks (C : Moves s → (Boundary R H → ℝ) → Prop) (a : Boundary R H → ℝ)
    (w : Block s → ℝ) : Prop :=
  (∀ i, ∑ b, mixed w i b = 1) ∧
  (∀ x, C x (child w a x)) ∧
  (∀ i, actual w i = a (.inr i)) ∧
  ∀ i b, deviation w i b ≤ a (.inr i)

theorem projection (C : Moves s → (Boundary R H → ℝ) → Prop)
    (h : ∀ x, Projected (C x)) :
    Projected (fun a => ∃ w, Slot.InCube w ∧ checks C a w) := by
  let left (z : Boundary R H ⊕ Block s → ℝ) := z ∘ Sum.inl
  let right (z : Boundary R H ⊕ Block s → ℝ) := z ∘ Sum.inr
  have hi (i : R) : Polynomial (fun z => left z (.inr i)) := Polynomial.input _
  have hm (i : R) (b : Actions s i) : Polynomial (fun z => mixed (right z) i b) :=
    Polynomial.input _
  have hc (x : Moves s) : Polynomial (fun z => chance (right z) x) :=
    Polynomial.prod (fun i z => mixed (right z) i (x i)) (fun i => hm i _)
  have hp (x : Moves s) (i : R) : Polynomial (fun z => prize (right z) x i) :=
    Polynomial.input _
  have he (x : Moves s) : Projected (fun z => C x (child (right z) (left z) x)) := by
    refine (h x).subst (fun z => child (right z) (left z) x) ?_
    rintro (k | i)
    · exact Polynomial.input _
    · exact hp x i
  have hcheck : Projected (fun z => checks C (left z) (right z)) := by
    unfold checks
    refine Projected.both (Projected.all _ ?_) (Projected.both (Projected.all _ he)
      (Projected.both (Projected.all _ ?_) (Projected.all _ ?_)))
    · intro i
      exact Projected.of_semi (Semialgebraic.eq
        (Polynomial.sum (fun a z => mixed (right z) i a) (hm i)) Polynomial.one)
    · intro i
      exact Projected.of_semi (Semialgebraic.eq
        (Polynomial.sum (fun x z => chance (right z) x * prize (right z) x i)
          (fun x => (hc x).mul (hp x i))) (hi i))
    · intro i
      refine Projected.all _ fun b => Projected.of_semi (Semialgebraic.le ?_ (hi i))
      exact Polynomial.sum (fun x z =>
        chance (right z) x * prize (right z) (Function.update x i b) i)
        (fun x => (hc x).mul (hp _ i))
  exact hcheck.exists_cube

end Block

variable [Fintype R] [DecidableEq R]

def relation : Template R H → (Boundary R H → ℝ) → Prop
  | .leaf r, a => ∀ i, a (.inr i) = if i = r then 1 else 0
  | .hole h, a => ∀ i, a (.inr i) = a (.inl (h,i))
  | .round _ k, a => ∃ w, Slot.InCube w ∧ Block.checks (fun x => relation (k x)) a w

theorem projected (C : Template R H) : Projected C.relation := by
  induction C with
  | leaf r =>
    change Projected (fun a : Boundary R H → ℝ => ∀ i, a (.inr i) = if i = r then 1 else 0)
    refine Projected.all _ fun i => Projected.of_semi (Semialgebraic.eq (Polynomial.input _) ?_)
    by_cases h : i = r
    · simp only [h,ite_true]
      exact Polynomial.one
    · simp only [h,ite_false]
      exact Polynomial.zero
  | hole h =>
    change Projected (fun a : Boundary R H → ℝ => ∀ i, a (.inr i) = a (.inl (h,i)))
    exact Projected.all _ fun _ => Projected.of_semi
      (Semialgebraic.eq (Polynomial.input _) (Polynomial.input _))
  | round s k ih =>
    exact Block.projection (fun x => (k x).relation) ih

end KFOL.Rounds.Game.Predicates.Template
