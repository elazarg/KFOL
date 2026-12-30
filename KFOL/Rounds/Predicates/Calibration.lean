module

public import KFOL.Rounds.Predicates.Tests

/-! # Calibration by bounded rational tests

A common positive scale leaves all zero equations unchanged. The chosen
bound is deliberately loose and works also on tuples with a quit.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison

universe u
variable {U H V E : Type u}

namespace System

variable (D : System U H V E) (o : U)

theorem holes_le [Fintype H] [Fintype V] (hd : D.labels.Distinct) :
    Fintype.card H ≤ Fintype.card V := by
  apply Fintype.card_le_of_injective D.counter
  intro h k he
  have h' : D.labels.coupon (h,none) = D.labels.coupon (k,none) :=
    congrArg (fun v => (slot v true : Move H V)) he
  exact congrArg Prod.fst (hd h')

variable [Fintype U] [Fintype H] [Fintype V] [Fintype E]
variable [DecidableEq U] [DecidableEq H] [DecidableEq V]

def bound : ℕ :=
  ⌈∑ t, ∑ x, |(D.inspect o t x : ℝ)|⌉₊ + 1

theorem bound_pos : (0 : ℝ) < D.bound o := Nat.cast_pos.mpr (Nat.succ_pos _)

theorem controls (t : Query U H V E) (x : Report U H V E) :
    |(D.inspect o t x : ℝ)| ≤ D.bound o := by
  have hx := Finset.single_le_sum (s := Finset.univ)
    (f := fun y => |(D.inspect o t y : ℝ)|) (fun y _ => abs_nonneg _) (Finset.mem_univ x)
  have ht := Finset.single_le_sum (s := Finset.univ)
    (f := fun a => ∑ y, |(D.inspect o a y : ℝ)|)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ t)
  exact (hx.trans ht).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _)))

def tests : Tests U H V (Query U H V E) := fun t x =>
  (1 / (4 * D.bound o)) * (D.inspect o t x : ℝ)

theorem safe : Safe (D.tests o) := by
  constructor
  · intro t x
    have hm := D.bound_pos o
    rw [tests,abs_mul,abs_of_pos (by positivity : 0 < 1 / (4 * (D.bound o : ℝ)))]
    refine (mul_le_mul_of_nonneg_left (D.controls o t x) (by positivity)).trans ?_
    field_simp
    exact le_rfl
  · intro t x a
    have hb : (B : Actor U) ≠ A := by simp [B,A]
    have hp (i : U) : P i ≠ A := by simp [P,A]
    cases t <;> simp only [tests,inspect,Function.update_of_ne hb, Function.update_of_ne (hp _)]

theorem pass_iff (σ : Announcement U H V E) :
    Pass (D.tests o) σ ↔ Announced D o σ := by
  have hm := D.bound_pos o
  have hn : (1 : ℝ) / (4 * D.bound o) ≠ 0 := by positivity
  rw [← D.residual_iff]
  unfold Pass tests
  simp only [expect_const_mul,D.inspect_mean,mul_eq_zero_iff_left hn]

theorem calibration (hd : D.labels.Distinct) :
    Calibration o D.labels (α V) (D.tests o) (D.admits o) := by
  constructor
  · intro σ _ ha
    exact ((D.pass_iff o σ).mp ha).read
  · intro s z _ hz
    obtain ⟨σ,hn,ha,hr⟩ := D.write (T := Query U H V E) o (D.holes_le hd) hz
    exact ⟨σ,hn,(D.pass_iff o σ).mpr ha,hr⟩

def stage (hd : D.labels.Distinct) (q : Laws U H) : Stage U H V (Query U H V E) :=
  D.labels.table o q hd (D.safe o)

theorem positive_iff (hd : D.labels.Distinct) (q : Laws U H) (v : ℝ) (hv : 0 < v) :
    (∃ σ, Stable (players U) (D.stage o hd q) σ ∧
      weights (outcome (D.stage o hd q) σ) (P o) = v) ↔
      ∃ s, 0 < s ∧ D.admits o s q ∧ Fintype.card H * α V * s = v := by
  let : Nonempty V := ⟨D.signal⟩
  let : Nonempty (Query U H V E) := ⟨.pair D.signal⟩
  exact (D.labels.payments o q hd (D.safe o)).positive_iff
    (D.labels.rules o q hd (D.safe o)) (D.calibration o hd) (α_pos V) v hv

theorem possible_iff [Nonempty H] (hd : D.labels.Distinct) (q : Laws U H) :
    P o ∈ possibleWinners (laws (players U) (D.stage o hd q)) ↔
      ∃ s, 0 < s ∧ D.admits o s q := by
  let : Nonempty V := ⟨D.signal⟩
  let : Nonempty (Query U H V E) := ⟨.pair D.signal⟩
  exact (D.labels.payments o q hd (D.safe o)).possible_iff
    (D.labels.rules o q hd (D.safe o)) (D.calibration o hd) (α_pos V)

end System

end KFOL.Rounds.Game.Predicates
