module

public import KFOL.Rounds.Comparison.Slots

/-! # Integer quadratic systems as bilinear tests

Every coefficient is an integer. A test is evaluated on two independent
draws from the slot sets. The constant and linear terms are placed so that
all tests vanish on a nonzero row slot paired with the distinguished column.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Comparison
open GameTheory.Math.Probability Slot

universe u
variable {V E : Type u}

/-- Coefficient arrays need no symmetry convention. -/
structure Quadratic (V : Type u) where
  constant : ℤ
  linear : V → ℤ
  product : V → V → ℤ

variable [Fintype V]

def Quadratic.eval (q : Quadratic V) (z : V → ℝ) : ℝ :=
  q.constant + (∑ a, q.linear a * z a) + ∑ a, ∑ b, q.product a b * (z a * z b)

def Solution (Q : E → Quadratic V) (z : V → ℝ) : Prop :=
  InCube z ∧ ∀ e, (Q e).eval z = 0

/-- The distinguished test, a pair test for each variable, a consistency
test for each signed slot, and one test for each equation. -/
abbrev Question (V E : Type u) := Option (V ⊕ (V × Bool) ⊕ E)

variable [DecidableEq V]

def Quadratic.lift (q : Quadratic V) (x y : Slot V) : ℤ :=
  let k := 2 * (Fintype.card V : ℤ)
  q.constant * (2 * (1 - hit none y)) +
    (∑ a, q.linear a * (k * hit (pos a) y)) +
    ∑ a, ∑ b, q.product a b * ((k * hit (pos a) x) * (k * hit (pos b) y))

def raw (Q : E → Quadratic V) (t : Question V E) (x y : Slot V) : ℤ :=
  match t with
  | none => hit none x * (2 * hit none y - 1)
  | some (.inl a) =>
    (2 * (Fintype.card V : ℤ) * (hit (pos a) x + hit (neg a) x) - 1) * (1 - hit none y)
  | some (.inr (.inl s)) => 2 * hit (some s) x * (1 - hit none y) - hit (some s) y
  | some (.inr (.inr e)) => (Q e).lift x y

theorem raw_zero (Q : E → Quadratic V) (t : Question V E) (s : V × Bool) :
    raw Q t (some s) none = 0 := by
  rcases t with _ | (a | s | e) <;> simp [raw, Quadratic.lift, hit, pos]

namespace Question

private theorem add {X : Type*} [Fintype X] (μ : PMF X) (f g : X → ℝ) :
    (expect μ fun x => f x + g x) = expect μ f + expect μ g :=
  expect_add (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)

private theorem sub {X : Type*} [Fintype X] (μ : PMF X) (f g : X → ℝ) :
    (expect μ fun x => f x - g x) = expect μ f - expect μ g :=
  expect_sub (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)

private theorem mul {X : Type*} (μ : PMF X) (f : X → ℝ) (c : ℝ) :
    (expect μ fun x => f x * c) = expect μ f * c := by
  simp only [mul_comm _ c, expect_const_mul]

private theorem sum {X I : Type*} [Fintype X] [Fintype I] (μ : PMF X) (f : I → X → ℝ) :
    (expect μ fun x => ∑ i, f i x) = ∑ i, expect μ (f i) :=
  expect_sum μ f (fun _ => payoffIntegrable_of_finite _ _)

variable (Q : E → Quadratic V) (μ ν : PMF (Slot V))

theorem anchor :
    (avg μ ν fun x y => (raw Q none x y : ℝ)) =
      weights μ none * (2 * weights ν none - 1) := by
  simp only [raw, avg]
  push_cast
  simp only [expect_const_mul, mul, sub, expect_constant, expect_hit]

theorem pairs (a : V) :
    (avg μ ν fun x y => (raw Q (some (.inl a)) x y : ℝ)) =
      (scale V * (weights μ (pos a) + weights μ (neg a)) - 1) * (1 - weights ν none) := by
  simp only [raw, avg, scale]
  push_cast
  simp only [expect_const_mul, mul, add, sub, expect_constant, expect_hit]

theorem copy (s : V × Bool) :
    (avg μ ν fun x y => (raw Q (some (.inr (.inl s))) x y : ℝ)) =
      2 * weights μ (some s) * (1 - weights ν none) - weights ν (some s) := by
  simp only [raw, avg]
  push_cast
  simp only [expect_const_mul, mul, sub, expect_constant, expect_hit]

theorem equation (e : E) (h : weights μ none = 1 / 2) :
    (avg μ μ fun x y => (raw Q (some (.inr (.inr e))) x y : ℝ)) =
      (Q e).eval (Slot.decode μ) := by
  simp only [raw, avg, Quadratic.lift, Quadratic.eval, Slot.decode, scale]
  push_cast
  simp only [expect_const_mul, mul, add, sub, sum, expect_constant, expect_hit, h]
  ring

end Question

end KFOL.Rounds.Game.Comparison
