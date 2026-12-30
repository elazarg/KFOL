module

public import KFOL.Rounds.Comparison.Response

/-! # The three active roles

This is a change of notation for an arbitrary finite stage with three
active players. The response inequalities are written as expectations
in two independent variables.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Comparison
open GameTheory.Math.Probability

inductive Seat where
  | row
  | col
  | judge
  deriving DecidableEq, Fintype

open Seat

instance : Nontrivial Seat := ⟨row, col, by decide⟩

universe u v
variable {R : Type v} {X Y T : Type u}

abbrev menu (X Y T : Type u) : Seat → Type u
  | row => X
  | col => Y
  | judge => T

instance [Fintype X] [Fintype Y] [Fintype T] (i : Seat) : Fintype (menu X Y T i) := by
  cases i <;> simp only [menu] <;> infer_instance

instance [Nonempty X] [Nonempty Y] [Nonempty T] (i : Seat) : Nonempty (menu X Y T i) := by
  cases i <;> simp only [menu] <;> infer_instance

abbrev Triple (X Y T : Type u) := (i : Seat) → menu X Y T i

def play (x : X) (y : Y) (t : T) : Triple X Y T
  | row => x
  | col => y
  | judge => t

def profile (μ : PMF X) (ν : PMF Y) (τ : PMF T) : Mix (menu X Y T)
  | row => μ
  | col => ν
  | judge => τ

theorem profile_eta (σ : Mix (menu X Y T)) :
    profile (X := X) (Y := Y) (T := T) (σ row) (σ col) (σ judge) = σ := by
  funext i
  cases i <;> rfl

def stage (p : X → Y → T → PMF R) (a : Triple X Y T) : PMF R :=
  p (a row) (a col) (a judge)

def joint (p : X → Y → T → PMF R) (μ : PMF X) (ν : PMF Y) (τ : PMF T) : PMF R :=
  μ.bind fun x => ν.bind fun y => τ.bind (p x y)

private theorem expand (σ : Mix (menu X Y T)) (i : Seat) :
    independentProduct σ = (σ i).bind fun a =>
      independentProduct (Function.update σ i (PMF.pure a)) := by
  have he := GameTheory.GameForm.pi_update_mixed
    (⟨menu X Y T, Seat⟩ : GameTheory.GameSignature Seat) σ i (σ i)
  unfold GameTheory.Profile.update at he
  rw [Function.update_eq_self] at he
  exact he

theorem independent_three (μ : PMF X) (ν : PMF Y) (τ : PMF T) :
    independentProduct (profile μ ν τ) =
      μ.bind fun x => ν.bind fun y => τ.bind fun t => PMF.pure (play x y t) := by
  rw [expand _ row]
  apply congrArg (PMF.bind μ)
  funext x
  rw [expand _ col]
  apply congrArg (PMF.bind ν)
  funext y
  rw [expand _ judge]
  apply congrArg (PMF.bind τ)
  funext t
  refine Eq.trans ?_ (independentProduct_pure (play x y t))
  apply congrArg independentProduct
  funext i
  cases i <;> rfl

theorem outcome_profile (p : X → Y → T → PMF R) (μ : PMF X) (ν : PMF Y) (τ : PMF T) :
    outcome (stage p) (profile μ ν τ) = joint p μ ν τ := by
  simp only [outcome, independent_three, PMF.bind_bind, PMF.pure_bind]
  rfl

def avg (μ : PMF X) (ν : PMF Y) (f : X → Y → ℝ) : ℝ :=
  expect μ fun x => expect ν (f x)

def Best (μ : PMF X) (f : X → ℝ) : Prop :=
  ∀ a ∈ μ.support, ∀ b, f b ≤ f a

theorem weights_joint (p : X → Y → T → PMF R) (μ : PMF X) (ν : PMF Y) (τ : PMF T) (r : R) :
    weights (joint p μ ν τ) r = expect μ fun x =>
      expect ν fun y => expect τ fun t => weights (p x y t) r := by
  simp only [weights, joint, toReal_bind_apply]

variable [Fintype X] [Fintype Y] [Fintype T]

theorem stable_profile_iff (owner : Seat ↪ R) (p : X → Y → T → PMF R)
    (μ : PMF X) (ν : PMF Y) (τ : PMF T) :
    Stable owner (stage p) (profile μ ν τ) ↔
      Best μ (fun x => avg ν τ fun y t => weights (p x y t) (owner row)) ∧
      Best ν (fun y => avg μ τ fun x t => weights (p x y t) (owner col)) ∧
      Best τ (fun t => avg μ ν fun x y => weights (p x y t) (owner judge)) := by
  have hx (x : X) : gain owner (stage p) (profile μ ν τ) row x =
      avg ν τ fun y t => weights (p x y t) (owner row) := by
    have h : Function.update (profile μ ν τ) row (PMF.pure x) = profile (PMF.pure x) ν τ := by
      funext i
      cases i <;> rfl
    rw [gain_eq, h, outcome_profile, weights_joint, expect_pure]
    rfl
  have hy (y : Y) : gain owner (stage p) (profile μ ν τ) col y =
      avg μ τ fun x t => weights (p x y t) (owner col) := by
    have h : Function.update (profile μ ν τ) col (PMF.pure y) = profile μ (PMF.pure y) τ := by
      funext i
      cases i <;> rfl
    rw [gain_eq, h, outcome_profile, weights_joint]
    simp only [expect_pure, avg]
  have ht (t : T) : gain owner (stage p) (profile μ ν τ) judge t =
      avg μ ν fun x y => weights (p x y t) (owner judge) := by
    have h : Function.update (profile μ ν τ) judge (PMF.pure t) = profile μ ν (PMF.pure t) := by
      funext i
      cases i <;> rfl
    rw [gain_eq, h, outcome_profile, weights_joint]
    simp only [expect_pure, avg]
  rw [stable_iff_best]
  constructor
  · intro h
    exact ⟨by simpa only [Best, hx, profile, menu] using h row,
      by simpa only [Best, hy, profile, menu] using h col,
      by simpa only [Best, ht, profile, menu] using h judge⟩
  · rintro ⟨a,b,c⟩ i
    cases i with
    | row => simpa only [Best, hx, profile, menu] using a
    | col => simpa only [Best, hy, profile, menu] using b
    | judge => simpa only [Best, ht, profile, menu] using c

end KFOL.Rounds.Game.Comparison
