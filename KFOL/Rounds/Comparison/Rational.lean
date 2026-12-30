module

public import KFOL.Rounds.Comparison.Intersection

/-! # Clearing denominators in rational quadratic presentations

Each equation has its own positive multiplier. Clearing denominators
preserves the solution set pointwise, before taking any projection.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Comparison
open Slot

universe u v
variable {V E : Type u} {R : Type v} {owner : Seat ↪ R}

structure RationalQuadratic (V : Type u) where
  constant : ℚ
  linear : V → ℚ
  product : V → V → ℚ

namespace RationalQuadratic

variable [Fintype V] (q : RationalQuadratic V)

def eval (z : V → ℝ) : ℝ :=
  q.constant + (∑ a, q.linear a * z a) + ∑ a, ∑ b, q.product a b * (z a * z b)

def coefficients : Finset ℚ :=
  insert q.constant (Finset.univ.image q.linear ∪
    Finset.univ.image (fun a : V × V => q.product a.1 a.2))

def multiplier : ℕ := ∏ r ∈ q.coefficients, r.den

theorem multiplier_pos : 0 < q.multiplier :=
  Finset.prod_pos fun r _ => r.den_pos

def whole (r : ℚ) : ℤ := r.num * (q.multiplier / r.den : ℕ)

theorem cast_whole (r : ℚ) (hr : r ∈ q.coefficients) :
    (q.whole r : ℝ) = q.multiplier * (r : ℝ) := by
  have h : r.den ∣ q.multiplier := Finset.dvd_prod_of_mem Rat.den hr
  have hd : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
  have he : ((q.multiplier / r.den : ℕ) : ℝ) * r.den = q.multiplier := by
    exact_mod_cast Nat.div_mul_cancel h
  rw [whole, Int.cast_mul, Int.cast_natCast, Rat.cast_def, ← mul_div_assoc, eq_div_iff hd]
  rw [mul_assoc, he, mul_comm]

def clear : Quadratic V where
  constant := q.whole q.constant
  linear a := q.whole (q.linear a)
  product a b := q.whole (q.product a b)

theorem eval_clear (z : V → ℝ) :
    q.clear.eval z = q.multiplier * q.eval z := by
  have hc := q.cast_whole q.constant (Finset.mem_insert_self ..)
  have hl (a : V) := q.cast_whole (q.linear a) (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem q.linear (Finset.mem_univ a))))
  have hp (a b : V) := q.cast_whole (q.product a b) (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun t : V × V => q.product t.1 t.2)
      (Finset.mem_univ (a,b)))))
  simp only [Quadratic.eval, eval, clear, hc, hl, hp, mul_add, Finset.mul_sum, mul_assoc]

theorem clear_zero (z : V → ℝ) : q.clear.eval z = 0 ↔ q.eval z = 0 := by
  rw [eval_clear, mul_eq_zero_iff_left (Nat.cast_ne_zero.mpr q.multiplier_pos.ne')]

theorem solution_clear (Q : E → RationalQuadratic V) (z : V → ℝ) :
    Solution (fun e => (Q e).clear) z ↔ InCube z ∧ ∀ e, (Q e).eval z = 0 := by
  simp only [Solution,clear_zero]

def presentation (Q : E → RationalQuadratic V) (a b : V) (labels : Outside owner ↪ V)
    (hb : ∀ r, labels r ≠ b) : Presentation owner V E :=
  ⟨fun e => (Q e).clear, a, b, labels, hb⟩

theorem presented (Q : E → RationalQuadratic V) (a b : V) (labels : Outside owner ↪ V)
    (hb : ∀ r, labels r ≠ b) :
    (presentation Q a b labels hb).presented =
      {x | ∃ z, (InCube z ∧ ∀ e, (Q e).eval z = 0) ∧ x = (z a,z b,fun r => z (labels r))} := by
  simp only [Presentation.presented, presentation, solution_clear, Presentation.project]

end RationalQuadratic

end KFOL.Rounds.Game.Comparison
