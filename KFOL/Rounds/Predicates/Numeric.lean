module

public import KFOL.Rounds.Predicates.Calibration
public import KFOL.Rounds.Comparison.Tickets

/-! # Rational payments away from the holes

It suffices to specialize the table to a fixed rational default law at
every hole. The off-hole identity then makes the numerical games independent
of all subsequent choices of equilibria in the actual holes.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {U H V E : Type u}

def Number (x : ℝ) : Prop := ∃ q : ℚ, x = q
def Numerical (p : PMF U) : Prop := ∀ i, Number (weights p i)

namespace Number
variable {a b : ℝ}

theorem zero : Number 0 := ⟨0,by norm_num⟩
theorem quarter : Number (1 / 4) := ⟨1 / 4,by norm_num⟩
theorem one : Number 1 := ⟨1,by norm_num⟩
theorem rat (q : ℚ) : Number q := ⟨q,rfl⟩

theorem add (x : Number a) (y : Number b) : Number (a + b) := by
  obtain ⟨m,rfl⟩ := x
  obtain ⟨n,rfl⟩ := y
  exact ⟨m+n,(Rat.cast_add ..).symm⟩

theorem sub (x : Number a) (y : Number b) : Number (a - b) := by
  obtain ⟨m,rfl⟩ := x
  obtain ⟨n,rfl⟩ := y
  exact ⟨m-n,(Rat.cast_sub ..).symm⟩

theorem mul (x : Number a) (y : Number b) : Number (a * b) := by
  obtain ⟨m,rfl⟩ := x
  obtain ⟨n,rfl⟩ := y
  exact ⟨m*n,(Rat.cast_mul ..).symm⟩

theorem sum [Fintype U] {f : U → ℝ} (h : ∀ i, Number (f i)) : Number (∑ i, f i) := by
  unfold Number at h
  choose g hg using h
  exact ⟨∑ i, g i,by simp only [Rat.cast_sum,hg]⟩

theorem atom [DecidableEq U] (a b : U) : Number (Predicates.atom a b) := by
  unfold Predicates.atom
  split
  · exact one
  · exact zero

theorem others [Fintype U] [DecidableEq U] [DecidableEq H] [DecidableEq V]
    (i : U) (h : H) (u : U → Move H V) : Number (Predicates.others i h u) := by
  rw [others_eq]
  split
  · exact one
  · exact zero

end Number

variable [Fintype U]

theorem Split.numerical {y : ℝ} {c : U → ℝ} (h : Split y c)
    (hy : Number y) (hc : ∀ i, Number (c i)) : Numerical h.pay := by
  rintro (_ | _ | i)
  · rw [h.payA]
    exact Number.one.sub (hy.add (Number.sum hc))
  · rw [h.payB]
    exact hy
  · rw [h.payP]
    exact hc i

omit [Fintype U] in
theorem numerical_pure (a : U) : Numerical (PMF.pure a) := by
  classical
  intro b
  by_cases h : b = a
  · simpa [weights,h] using Number.one
  · simpa [weights,PMF.pure_apply,h] using Number.zero

variable [DecidableEq U] [DecidableEq H] [DecidableEq V]
variable (L : Labels U H V) (o : U)

omit [Fintype U] [DecidableEq H] [DecidableEq V] in
theorem Labels.award_number (m : Move H V) (i : U) : Number (L.award o m i) := by
  unfold award
  split
  · exact Number.quarter
  · exact Number.zero

omit [DecidableEq H] [DecidableEq V] in
theorem Labels.base_number (m : Move H V) (r : Actor U) : Number (weights (L.base o m) r) :=
  (L.fair o m).numerical Number.quarter (L.award_number o m) r

theorem Labels.acceptance_number (q : Laws U H) (hq : ∀ h, Numerical (q h))
    (m : Move H V) (u : U → Move H V) (hd : L.Distinct) :
    Numerical (L.acceptance o q m u hd) := by
  apply Split.numerical
  · rcases m with _ | (h | v)
    · exact Number.quarter
    · rw [amountB]
      apply Number.quarter.add
      refine Number.mul ?_ (Number.others ..)
      exact ((((hq h B).sub Number.quarter).mul (Number.atom ..)).sub
        ((show Number (3 / 16) from ⟨3 / 16,by norm_num⟩).mul (Number.atom ..))).add
          ((show Number (1 / 16) from ⟨1 / 16,by norm_num⟩).mul (Number.atom ..))
    · exact Number.quarter
  · intro i
    rw [amountP]
    refine (L.award_number o m i).add ?_
    rcases u i with _ | (h | v)
    · exact Number.zero
    · exact (((hq h (P i)).mul (Number.atom ..)).sub
        (Number.quarter.mul (Number.atom ..))).mul (Number.others ..)
    · exact Number.zero

namespace System

variable [Fintype H] [Fintype V] [Fintype E]
variable (D : System U H V E)

theorem tests_number (t : Query U H V E) (x : Report U H V E) : Number (D.tests o t x) := by
  refine ⟨(1 / (4 * (D.bound o : ℚ))) * D.inspect o t x,?_⟩
  unfold tests
  push_cast
  rfl

theorem stage_number (hd : D.labels.Distinct) (q : Laws U H) (hq : ∀ h, Numerical (q h))
    (x : Report U H V E) : Numerical (D.stage o hd q x) := by
  have h3 : Number (3 / 4) := ⟨3 / 4,by norm_num⟩
  unfold stage Labels.table
  rcases ha : (x A : Audit (Query U H V E)) with _ | ⟨t,s⟩ <;>
    rcases hb : (x B : Option (Move H V)) with _ | m
  · apply Split.numerical _ Number.quarter
    intro i
    split
    · exact h3
    · exact Number.zero
  · exact D.labels.acceptance_number o q hq _ _ hd
  · exact Split.numerical _ h3 (fun _ => Number.zero)
  · apply Split.numerical _ Number.zero
    intro i
    split
    · apply Number.one.sub
      unfold Labels.price ref
      apply (D.labels.base_number o _ _).add
      split
      · exact D.tests_number o _ _
      · simpa only [zero_sub] using Number.zero.sub (D.tests_number o t x)
    · exact Number.zero

end System

end KFOL.Rounds.Game.Predicates
