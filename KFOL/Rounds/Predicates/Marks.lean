module

public import KFOL.Rounds.Predicates.Protocol

/-! # The probability of simultaneous marks

Payout changes at a mark are products of functions on different players'
actions. Their expectations factor under the independent product. The
empty product covers the three-player case.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison

universe u
variable {U H V T : Type u}

def atom {X : Type*} [DecidableEq X] (a x : X) : ℝ := if x = a then 1 else 0

theorem mean_atom {X : Type*} [DecidableEq X] [Fintype X] (μ : PMF X) (a : X) :
    expect μ (atom a) = weights μ a := by simp [atom, expect_eq_sum, weights]

variable [Fintype U] [DecidableEq U] [DecidableEq H] [DecidableEq V]

def block (i : U) (h : H) (g : Option (Move H V) → ℝ) (k : Move H V → ℝ)
    (x : Tuple U H V T) : ℝ :=
  g (x B) * (k (x (P i)) *
    ∏ j ∈ Finset.univ.erase i, atom (mark h : Move H V) (x (P j)))

private def factors (i : U) (h : H) (g : Option (Move H V) → ℝ) (k : Move H V → ℝ) :
    ∀ a : Actor U, Menu U H V T a → ℝ
  | none => fun _ => 1
  | some none => g
  | some (some j) => if j = i then k else atom (mark h)

private theorem factors_apply (i : U) (h : H) (g : Option (Move H V) → ℝ)
    (k : Move H V → ℝ) (x : Tuple U H V T) :
    (∏ a, factors i h g k a (x a)) = block i h g k x := by
  rw [Fintype.prod_option,Fintype.prod_option]
  simp only [factors, one_mul]
  unfold block
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [ite_true]
  refine congrArg (g (x B) * ·) (congrArg (k (x (P i)) * ·) ?_)
  exact Finset.prod_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1]

variable [Fintype H] [Fintype V] [Fintype T]

theorem mean_block (σ : Strategy U H V T) (i : U) (h : H) (g : Option (Move H V) → ℝ)
    (k : Move H V → ℝ) :
    expect (independentProduct σ) (block i h g k) =
      expect (σ B) g * (expect (σ (P i)) k *
        ∏ j ∈ Finset.univ.erase i, weights (σ (P j)) (mark h)) := by
  rw [← funext (factors_apply i h g k),mean_product,Fintype.prod_option,Fintype.prod_option]
  simp only [factors, expect_constant, one_mul]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [ite_true]
  refine congrArg (expect (σ B) g * ·) (congrArg (expect (σ (P i)) k * ·) ?_)
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [ite_eq_right (Finset.mem_erase.mp hj).1]
  exact mean_atom (σ (P j)) (mark h)

end KFOL.Rounds.Game.Predicates
