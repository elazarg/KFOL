module

public import KFOL.Rounds.Comparison.Average

/-! # Signed tests and two outside options

The two outside options are a tie at the base action and a fixed threshold.
Positive probability on any test makes the tie strictly better than every
ordinary column. A positive probability of quitting makes the sum of a
pair of opposite tests strictly better than twice the base payoff.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Comparison
open GameTheory.Math.Probability Seat

universe u v
variable {R : Type v} {X Y T : Type u}

/-- Left for an ordinary column, right for a tie or a claim. -/
abbrev Column (Y : Type u) := Y ⊕ Bool

/-- None for the base action, some for a signed test. -/
abbrev Audit (T : Type u) := Option (T × Bool)

abbrev Table (X Y T : Type u) (R : Type v) := X → Column Y → Audit T → PMF R

/-- Only the specified prize probabilities matter. In particular, other
recipients may win at ordinary cells, even with probability one. -/
structure Signed (owner : Seat ↪ R) (p : Table X Y T R)
    (A : Y → ℝ) (B : X → ℝ) (F : T → X → Y → ℝ) (c : ℝ) (bad : PMF R) : Prop where
  row_base (x y) : weights (p x (.inl y) none) (owner row) = A y
  col_base (x y) : weights (p x (.inl y) none) (owner col) = B x
  col_test (x y t s) : weights (p x (.inl y) (some (t,s))) (owner col) = 0
  test_pos (x y t) : weights (p x (.inl y) (some (t,true))) (owner judge) =
    weights (p x (.inl y) none) (owner judge) + F t x y
  test_neg (x y t) : weights (p x (.inl y) (some (t,false))) (owner judge) =
    weights (p x (.inl y) none) (owner judge) - F t x y
  tie (x) : weights (p x (.inr false) none) (owner col) = B x
  claim (x) : weights (p x (.inr true) none) (owner col) = c
  quit_base (x b) : weights (p x (.inr b) none) (owner judge) = 0
  quit_test (x b t s) : p x (.inr b) (some (t,s)) = bad
  col_pos : 0 < weights bad (owner col)
  judge_pos : 0 < weights bad (owner judge)

/-- The set of feasible witnesses is a slice of a product of simplices. -/
def Feasible (B : X → ℝ) (F : T → X → Y → ℝ) (c : ℝ) (μ : PMF X) (ν : PMF Y) : Prop :=
  c ≤ expect μ B ∧ ∀ t, avg μ ν (F t) = 0

def reading (p : Table X Y T R) (μ : PMF X) (ν : PMF Y) : PMF R :=
  μ.bind fun x => ν.bind fun y => p x (.inl y) none

theorem weights_reading (p : Table X Y T R) (μ : PMF X) (ν : PMF Y) (r : R) :
    weights (reading p μ ν) r = avg μ ν fun x y => weights (p x (.inl y) none) r := by
  simp only [reading, weights, toReal_bind_apply, avg]

theorem joint_reading (p : Table X Y T R) (μ : PMF X) (ν : PMF Y) :
    joint p μ (ν.map Sum.inl) (PMF.pure none) = reading p μ ν := by
  simp only [joint, PMF.bind_map, Function.comp_def, PMF.pure_bind, reading]

namespace Signed

variable {owner : Seat ↪ R} {p : Table X Y T R}
variable {A : Y → ℝ} {B : X → ℝ} {F : T → X → Y → ℝ} {c : ℝ} {bad : PMF R}
variable (S : Signed owner p A B F c bad)
variable [Fintype X] [Fintype Y] [Fintype T]
variable {μ : PMF X} {η : PMF (Column Y)} {τ : PMF (Audit T)}

include S

/-- A signed test with positive probability drives out every ordinary column. -/
theorem no_ordinary (h : Stable owner (stage p) (profile μ η τ))
    (t : T) (s : Bool) (ht : some (t,s) ∈ τ.support) (y : Y) : Sum.inl y ∉ η.support := by
  intro hy
  have hle := ((stable_profile_iff ..).mp h).2.1 _ hy (.inr false)
  refine (not_lt_of_ge hle) (avg_lt ?_ _ ht ?_)
  · rintro x (_ | ⟨t',s'⟩)
    · rw [S.col_base, S.tie]
    · rw [S.col_test, S.quit_test]
      exact S.col_pos.le
  · intro x
    rw [S.col_test, S.quit_test]
    exact S.col_pos

/-- A quit with positive probability rules out even partial use of the base. -/
theorem no_base (h : Stable owner (stage p) (profile μ η τ))
    (t : T) (b : Bool) (hb : Sum.inr b ∈ η.support) : none ∉ τ.support := by
  intro hn
  have hle := ((stable_profile_iff ..).mp h).2.2 none hn
  have hsum := add_le_add (hle (some (t,true))) (hle (some (t,false)))
  rw [← avg_add, ← avg_add] at hsum
  refine (not_lt_of_ge hsum) (avg_lt ?_ _ hb ?_)
  · rintro x (y | b')
    · rw [S.test_pos, S.test_neg]
      exact le_of_eq (by ring)
    · simp only [S.quit_base, S.quit_test]
      exact add_le_add S.judge_pos.le S.judge_pos.le
  · intro x
    simp only [S.quit_base, S.quit_test]
    exact add_lt_add S.judge_pos S.judge_pos

theorem ordinary_iff (μ : PMF X) (ν : PMF Y) :
    Stable owner (stage p) (profile μ (ν.map Sum.inl) (PMF.pure none)) ↔
      Feasible B F c μ ν := by
  rw [stable_profile_iff, best_map_iff, best_pure_iff, Feasible]
  simp only [avg, expect_pure, expect_map, Function.comp_def, S.row_base, S.col_base]
  constructor
  · rintro ⟨_,hc,hj⟩
    obtain ⟨y,hy⟩ := ν.support_nonempty
    have hclaim := hc y hy (.inr true)
    simp only [S.claim, expect_constant] at hclaim
    refine ⟨hclaim, fun t => ?_⟩
    have hp := hj (some (t,true))
    have hn := hj (some (t,false))
    simp only [S.test_pos, S.test_neg, expect_add (payoffIntegrable_of_finite _ _)
      (payoffIntegrable_of_finite _ _), expect_sub (payoffIntegrable_of_finite _ _)
      (payoffIntegrable_of_finite _ _)] at hp hn
    linarith
  · rintro ⟨hc,hf⟩
    refine ⟨fun _ _ _ => le_rfl, ?_, ?_⟩
    · rintro y _ (y' | _ | _)
      · simp only [S.col_base, le_refl]
      · simp only [S.tie, le_refl]
      · simpa only [S.claim, expect_constant] using hc
    · rintro (_ | ⟨t, _ | _⟩)
      · exact le_rfl
      · simp only [S.test_neg, expect_sub (payoffIntegrable_of_finite _ _)
          (payoffIntegrable_of_finite _ _), hf, sub_zero, le_refl]
      · simp only [S.test_pos, expect_add (payoffIntegrable_of_finite _ _)
          (payoffIntegrable_of_finite _ _), hf, add_zero, le_refl]

omit [Fintype X] [Fintype Y] [Fintype T] in
/-- The exceptional law does not depend on how the three players randomize. -/
theorem quit_reading (hq : ∀ y, Sum.inl y ∉ η.support) (hs : none ∉ τ.support) :
    joint p μ η τ = bad := by
  unfold joint
  refine Eq.trans ?_ (PMF.bind_const μ bad)
  apply bind_congr_on_support
  intro x _
  refine Eq.trans ?_ (PMF.bind_const η bad)
  apply bind_congr_on_support
  rintro (y | b) hb
  · exact (hq y hb).elim
  refine Eq.trans ?_ (PMF.bind_const τ bad)
  apply bind_congr_on_support
  rintro (_ | ⟨t,s⟩) ht
  · exact (hs ht).elim
  exact S.quit_test x b t s

theorem quit_stable (hq : ∀ y, Sum.inl y ∉ η.support) (hs : none ∉ τ.support) :
    Stable owner (stage p) (profile μ η τ) := by
  have hr (x : X) :
      (avg η τ fun y t => weights (p x y t) (owner row)) = weights bad (owner row) := by
    refine Eq.trans (avg_congr ?_) (avg_const η τ _)
    rintro (y | b) hb (_ | ⟨t,s⟩) ht
    · exact (hq y hb).elim
    · exact (hq y hb).elim
    · exact (hs ht).elim
    · rw [S.quit_test]
  have hc (y : Column Y) :
      (avg μ τ fun x t => weights (p x y t) (owner col)) =
        Sum.elim (fun _ => 0) (fun _ => weights bad (owner col)) y := by
    refine Eq.trans (avg_congr ?_) (avg_const μ τ _)
    rintro x _ (_ | ⟨t,s⟩) ht
    · exact (hs ht).elim
    cases y with
    | inl y => exact S.col_test x y t s
    | inr b => rw [S.quit_test]; rfl
  have hj (t : Audit T) :
      (avg μ η fun x y => weights (p x y t) (owner judge)) =
        t.elim 0 (fun _ => weights bad (owner judge)) := by
    refine Eq.trans (avg_congr ?_) (avg_const μ η _)
    rintro x _ (y | b) hb
    · exact (hq y hb).elim
    rcases t with _ | ⟨t,s⟩
    · exact S.quit_base x b
    · rw [S.quit_test]; rfl
  rw [stable_profile_iff]
  simp only [hr, hc, hj, Best]
  refine ⟨fun _ _ _ => le_rfl, ?_, ?_⟩
  · rintro (y | b) hb
    · exact (hq y hb).elim
    rintro (_ | _)
    · exact S.col_pos.le
    · exact le_rfl
  · rintro (_ | t) ht
    · exact (hs ht).elim
    rintro (_ | _)
    · exact S.judge_pos.le
    · exact le_rfl

variable [Nonempty Y] [Nonempty T]

/-- No additional mixed equilibria occur between the two regimes. -/
theorem stable_iff :
    Stable owner (stage p) (profile μ η τ) ↔
      ((∀ y, Sum.inl y ∉ η.support) ∧ none ∉ τ.support) ∨
      ∃ ν : PMF Y, η = ν.map Sum.inl ∧ τ = PMF.pure none ∧ Feasible B F c μ ν := by
  constructor
  · intro h
    by_cases hn : none ∈ τ.support
    · right
      obtain ⟨t⟩ := ‹Nonempty T›
      obtain ⟨ν,rfl⟩ := exists_map_inl η (fun b hb => S.no_base h t b hb hn)
      obtain ⟨y,hy⟩ := ν.support_nonempty
      have hp : τ = PMF.pure none := by
        apply eq_pure
        rintro (_ | ⟨r,s⟩) ht
        · rfl
        exact (S.no_ordinary h r s ht y ((PMF.mem_support_map_iff ..).mpr ⟨y,hy,rfl⟩)).elim
      subst τ
      exact ⟨ν,rfl,rfl,(S.ordinary_iff μ ν).mp h⟩
    · left
      obtain ⟨_ | ⟨t,s⟩,ht⟩ := τ.support_nonempty
      · exact (hn ht).elim
      exact ⟨S.no_ordinary h t s ht,hn⟩
  · rintro (⟨hq,hs⟩ | ⟨ν,rfl,rfl,hf⟩)
    · exact S.quit_stable hq hs
    · exact (S.ordinary_iff μ ν).mpr hf

variable [Nonempty X]

/-- Exact winner-law classification, including the infeasible case. -/
theorem laws_eq :
    laws owner (stage p) = insert bad {q | ∃ μ ν, Feasible B F c μ ν ∧ q = reading p μ ν} := by
  ext q
  constructor
  · rintro ⟨σ,h,rfl⟩
    rw [← profile_eta σ] at h ⊢
    rw [outcome_profile]
    rcases S.stable_iff.mp h with ⟨hq,hs⟩ | ⟨ν,he,hp,hf⟩
    · exact Or.inl (S.quit_reading hq hs)
    · rw [he,hp,joint_reading]
      exact Or.inr ⟨_,_,hf,rfl⟩
  · rintro (rfl | ⟨μ,ν,hf,rfl⟩)
    · obtain ⟨x⟩ := ‹Nonempty X›
      obtain ⟨t⟩ := ‹Nonempty T›
      let η : PMF (Column Y) := PMF.pure (.inr false)
      let τ : PMF (Audit T) := PMF.pure (some (t,true))
      have hq : ∀ y, Sum.inl y ∉ η.support := by simp [η]
      have hs : none ∉ τ.support := by simp [τ]
      refine ⟨profile (PMF.pure x) η τ, S.quit_stable hq hs, ?_⟩
      rw [outcome_profile, S.quit_reading hq hs]
    · refine ⟨profile μ (ν.map Sum.inl) (PMF.pure none), (S.ordinary_iff μ ν).mpr hf, ?_⟩
      rw [outcome_profile, joint_reading]

end Signed

end KFOL.Rounds.Game.Comparison
