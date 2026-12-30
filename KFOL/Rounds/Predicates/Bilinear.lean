module

public import KFOL.Rounds.Predicates.Announcement

/-! # Reading bilinear tests from independent announcements -/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison

universe u
variable {U H V T : Type u}

private def factors [DecidableEq U] (o : U) (g : Option (Move H V) → ℝ) (k : Move H V → ℝ) :
    ∀ i : Actor U, Menu U H V T i → ℝ
  | none => fun _ => 1
  | some none => g
  | some (some i) => if i = o then k else fun _ => 1

variable [Fintype U] [Fintype H] [Fintype V] [Fintype T] [DecidableEq U]

theorem mean_pair (o : U) (σ : Strategy U H V T) (g : Option (Move H V) → ℝ) (k : Move H V → ℝ) :
    (expect (independentProduct σ) fun x => g (x B) * k (x (P o))) =
      expect (σ B) g * expect (σ (P o)) k := by
  have he (x : Tuple U H V T) :
      g (x B) * k (x (P o)) = ∏ i, factors o g k i (x i) := by
    rw [Fintype.prod_option,Fintype.prod_option]
    simp [factors,ite_apply,B,P]
  rw [funext he,mean_product,Fintype.prod_option,Fintype.prod_option]
  simp [factors,apply_ite (expect _),expect_constant,B,P]

variable [DecidableEq H] [DecidableEq V]

def signalB (v : V) (m : Option (Move H V)) : ℝ :=
  Slot.scale V * atom (some (slot v true)) m

def signalP (v : V) (m : Move H V) : ℝ :=
  Slot.scale V * atom (slot v true) m

omit [Fintype U] [Fintype T] [DecidableEq U] in
theorem left_mean (v : V) (σ : Strategy U H V T) :
    expect (σ B) (signalB v) = left σ v := by
  unfold signalB left
  rw [expect_const_mul,mean_atom]

omit [Fintype U] [Fintype T] [DecidableEq U] in
theorem right_mean (v : V) (σ : Strategy U H V T) (o : U) :
    expect (σ (P o)) (signalP v) = right o σ v := by
  unfold signalP right
  rw [expect_const_mul,mean_atom]

end KFOL.Rounds.Game.Predicates
