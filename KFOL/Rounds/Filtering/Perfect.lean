module

public import GameTheory.Analysis.PerturbedEquilibrium
public import KFOL.Rounds.Correspondence

/-! # Supported actions of a perfect profile

Against some fully mixed opponents, each supported action of a finite
trembling-hand perfect equilibrium is a best reply. We use the result
only to study fixed finite tables of continuation laws.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering.Vertices
open GameTheory GameTheory.Math.Probability Filter

universe u
variable {R : Type u} [DecidableEq R] [Fintype R]

section General
variable {F : GameForm R} [∀ who, Finite (F.sig.Strategy who)]
variable {utility : F.sig.Outcome → R → ℝ}
variable (integrable : F.HasIntegrableUtility utility)
include integrable

/-- Transfer the mass in excess of the required lower bound to an arbitrary
alternative. Optimality rules out any improvement. -/
private theorem excess_optimal {μ : Profile F.sig.mixed} {lower : F.Perturbation}
    (pos : lower.Positive) (eq : F.IsPerturbedEq (euPreference utility) lower μ)
    (i : R) (a : F.sig.Strategy i) (excess : lower i a < (μ i a).toReal)
    (ν : PMF (F.sig.Strategy i)) :
    expectedUtility utility i (F.mixed.play (Profile.update μ i ν)) ≤
      expectedUtility utility i (F.mixed.play (Profile.update μ i (PMF.pure a))) := by
  let t := (μ i a).toReal - lower i a
  have gt : 0 < t := sub_pos.mpr excess
  have lt : t < 1 := lt_of_lt_of_le (sub_lt_self _ (pos i a)) (pmf_toReal_apply_le_one _ _)
  have bound (b) : t * ((PMF.pure a) b).toReal ≤ (μ i b).toReal := by
    by_cases h : b = a
    · subst b
      simpa [t] using (sub_le_self (μ i a).toReal (pos i a).le)
    simp [PMF.pure_apply,h]
  obtain ⟨tail,decomp⟩ := exists_mix_eq_of_le (μ i) (PMF.pure a) t gt.le lt bound
  obtain ⟨respects,optimal⟩ := (F.isPerturbedEq_iff _ _ _).mp eq
  have valid : F.StrategyRespectsPerturbation (lower i) (mix t gt.le lt.le ν tail) := by
    intro b
    have mass := congrArg (fun q : PMF (F.sig.Strategy i) => (q b).toReal) decomp
    simp only [mix_apply_toReal] at mass ⊢
    have nonneg := mul_nonneg gt.le (show 0 ≤ (ν b).toReal from ENNReal.toReal_nonneg)
    by_cases h : b = a
    · subst b
      simp only [PMF.pure_apply_self,ENNReal.toReal_one,mul_one] at mass
      unfold t at *
      linarith
    simp [PMF.pure_apply,h] at mass
    linarith [respects i b]
  have mixed := integrable.mixed_of_finite (F := F)
  have value := (euPreference_iff _ _ _ _ (mixed i _) (mixed i _)).mp (optimal i _ valid)
  have same : Profile.update μ i (mix t gt.le lt.le (PMF.pure a) tail) = μ := by
    rw [decomp,Profile.update_eq_self]
  have incumbent := expectedUtility_mixed_update_mix utility integrable μ i t gt.le lt.le
    (PMF.pure a) tail
  rw [same] at incumbent
  rw [incumbent,expectedUtility_mixed_update_mix utility integrable] at value
  exact le_of_mul_le_mul_left (le_of_add_le_add_right value) gt

theorem supported_reply {μ : Profile F.sig.mixed}
    (perfect : F.IsTremblingHandPerfect (euPreference utility) μ)
    (i : R) (a : F.sig.Strategy i) (ha : a ∈ (μ i).support) :
    ∃ σ : Profile F.sig.mixed, (∀ j b, b ∈ (σ j).support) ∧
      ∀ ν, expectedUtility utility i (F.mixed.play (Profile.update σ i ν)) ≤
        expectedUtility utility i (F.mixed.play (Profile.update σ i (PMF.pure a))) := by
  obtain ⟨lower,seq,eq,small,conv⟩ := perfect
  have limit := (ENNReal.tendsto_toReal ((μ i).apply_ne_top a)).comp (conv i a)
  have pos : 0 < (μ i a).toReal := ENNReal.toReal_pos ha ((μ i).apply_ne_top a)
  obtain ⟨n,lt⟩ := ((small i a).eventually_lt limit pos).exists
  obtain ⟨strict,opt⟩ := eq n
  exact ⟨seq n,strict.fullSupport_of_respects F opt.1,
    excess_optimal integrable strict opt i a lt⟩
end General

/-- Joint actions of a finite round. -/
abbrev Cell (s : R → ℕ) := (r : R) → Fin (s r + 1)

/-- The independently chosen action laws of the players. -/
abbrev Plan (s : R → ℕ) := (r : R) → PMF (Fin (s r + 1))

variable {s : R → ℕ}

/-- The winner law at a fixed selection of continuation laws. -/
def play (p : Cell s → PMF R) (μ : Plan s) : PMF R := (independentProduct μ).bind p

/-- Mixed Nash in winner coordinates. -/
def Best (p : Cell s → PMF R) (μ : Plan s) : Prop :=
  ∀ i ν, (play p (Function.update μ i ν) i).toReal ≤ (play p μ i).toReal

theorem best_iff (p : Cell s → PMF R) (μ : Plan s) :
    IsNash (stageForm s p).mixed
      (euPreference (fun w i => winnerPayoff id i w)) μ ↔ Best p μ :=
  Observed.stage_nash_iff s p μ

/-- We need only one consequence of perfection besides Nash optimality.
Each supported action works against opponents with full support. -/
structure Regular (p : Cell s → PMF R) (μ : Plan s) : Prop where
  best : Best p μ
  reply : ∀ i a, a ∈ (μ i).support →
    ∃ σ : Plan s, (∀ j b, b ∈ (σ j).support) ∧
      ∀ ν, (play p (Function.update σ i ν) i).toReal ≤
        (play p (Function.update σ i (PMF.pure a)) i).toReal

theorem regular_exists (p : Cell s → PMF R) : ∃ μ : Plan s, Regular p μ := by
  let F := stageForm s p
  let utility := fun w i => winnerPayoff (id : R → R) i w
  let _ : ∀ i, Finite (F.sig.Strategy i) := fun i => inferInstanceAs (Finite (Fin (s i+1)))
  let _ : ∀ i, Nonempty (F.sig.Strategy i) := fun i => ⟨(0 : Fin (s i + 1))⟩
  have bound : F.HasIntegrableUtility utility := fun i profile =>
    payoffIntegrable_of_bounded _ _ (winnerPayoff_abs_le_one id i)
  obtain ⟨μ,perfect⟩ := exists_isTremblingHandPerfect (F := F) utility bound
  refine ⟨μ,(best_iff p μ).mp (perfect.isNash F bound),?_⟩
  intro i a ha
  obtain ⟨σ,full,opt⟩ := supported_reply bound perfect i a ha
  refine ⟨σ,full,fun ν => ?_⟩
  have share (w : PMF R) : expectedUtility utility i w = (w i).toReal := by
    simp only [utility,expectedUtility,expect_winnerPayoff,PMF.map_id]
  have h := opt ν
  change expectedUtility utility i (play p (Function.update σ i ν)) ≤
    expectedUtility utility i (play p (Function.update σ i (PMF.pure a))) at h
  rw [share,share] at h
  exact h

end KFOL.Rounds.Game.Filtering.Vertices
