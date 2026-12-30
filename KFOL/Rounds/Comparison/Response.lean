module

public import KFOL.Rounds.Comparison.Stage

/-! # Pure best responses in a lottery stage

A support criterion lets us compare deviations pointwise on the same
independent product, including moves of zero probability.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Comparison
open GameTheory.Math.Probability

universe u v w
variable {I : Type u} {R : Type v} {A : I → Type w}
variable [Fintype I] [DecidableEq I]
variable (owner : I ↪ R) (p : ((i : I) → A i) → PMF R)

/-- Payoff of deviating to a fixed action at a pure tuple. -/
def atMove (i : I) (a : A i) (x : (i : I) → A i) : ℝ :=
  weights (p (Function.update x i a)) (owner i)

/-- Value of a pure deviation against a mixed profile. -/
def gain (σ : Mix A) (i : I) (a : A i) : ℝ :=
  expect (independentProduct σ) (atMove owner p i a)

theorem gain_eq (σ : Mix A) (i : I) (a : A i) :
    gain owner p σ i a = weights (outcome p (Function.update σ i (PMF.pure a))) (owner i) := by
  have h := GameTheory.GameForm.pi_map_recommendation
    (⟨A,R⟩ : GameTheory.GameSignature I) σ i (Function.const _ a)
  rw [PMF.map_const] at h
  unfold GameTheory.Profile.update at h
  unfold outcome
  rw [← h, PMF.bind_map]
  exact (toReal_bind_apply _ _ _).symm

theorem mean_gain (σ : Mix A) (i : I) (τ : PMF (A i)) :
    expect τ (gain owner p σ i) =
      weights (outcome p (Function.update σ i τ)) (owner i) := by
  have h := GameTheory.GameForm.pi_update_mixed (⟨A,R⟩ : GameTheory.GameSignature I) σ i τ
  unfold GameTheory.Profile.update at h
  unfold outcome
  rw [h, PMF.bind_bind]
  apply Eq.trans _ (toReal_bind_apply _ _ _).symm
  exact congrArg (expect τ) (funext (gain_eq owner p σ i))

theorem expected_gain (σ : Mix A) (i : I) :
    expect (σ i) (gain owner p σ i) = weights (outcome p σ) (owner i) := by
  rw [mean_gain, Function.update_eq_self]

variable [∀ i, Fintype (A i)]

theorem stable_iff_best (σ : Mix A) :
    Stable owner p σ ↔ ∀ i a, a ∈ (σ i).support → ∀ b, gain owner p σ i b ≤ gain owner p σ i a := by
  constructor
  · intro hs i a ha b
    have hle (s : A i) : gain owner p σ i s ≤ weights (outcome p σ) (owner i) := by
      rw [gain_eq]
      exact hs i _
    rw [expect_eq_const_of_le_on_support _ _ _ (payoffIntegrable_of_finite _ _)
      (fun x _ => hle x) (expected_gain owner p σ i) a ha]
    exact hle b
  · intro h i τ
    rw [← mean_gain, ← expected_gain owner p σ i]
    refine le_trans ?_ (le_of_eq (expect_constant τ (expect (σ i) (gain owner p σ i))))
    apply expect_mono _ (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)
    intro b _
    exact (expect_constant (σ i) _).symm.le.trans
      (expect_mono (fun a ha => h i a ha b) (payoffIntegrable_of_finite _ _)
        (payoffIntegrable_of_finite _ _))

end KFOL.Rounds.Game.Comparison
