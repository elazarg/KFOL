module

public import KFOL.Rounds.Size.FourReduction

/-! # Growth without approaching the boundary

The normalized shares have uniform positive lower bounds. Each step
squares the common denominator up to a factor of six.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size.Four

structure Interior (v : Vector) : Prop where
  pos : 0 < v.total
  first : v.total ≤ 24*v.a
  second : v.total ≤ 100*v.b
  third : v.total ≤ 25*v.c
  fourth : v.total ≤ 6*v.d

theorem Interior.seed : Interior Four.seed := by constructor <;> decide

variable {v w : Vector} {g n : ℕ}

theorem Interior.bounds (h : Interior v) :
    0 < v.a ∧ 0 < v.b ∧ 0 < v.c ∧ 0 < v.d ∧ v.b < v.total := by
  obtain ⟨p,a,b,c,d⟩ := h
  unfold Vector.total at *
  omega

theorem Interior.step (h : Interior v) (pos : 0 < g) (e : w.scale g = v.next) :
    Interior w := by
  have a := h.bounds
  have x1 : v.total ≤ v.X := by unfold Vector.X; omega
  have x2 : v.X ≤ 2*v.total := by unfold Vector.X Vector.total; omega
  have y1 : v.total ≤ v.Y := by have := v.y_eq; omega
  have y2 : v.Y ≤ 2*v.total := by have := v.y_eq; omega
  have bound : v.X*v.Y ≤ 4*(v.total*v.total) := by
    apply (Nat.mul_le_mul x2 y2).trans
    exact le_of_eq (by ring)
  have sum : g*w.total = v.X*v.Y := by
    rw [← Vector.total_scale,e,Vector.next_total]
  have p : 0 < g*w.total := by rw [sum]; exact mul_pos (h.pos.trans_le x1) (h.pos.trans_le y1)
  simp only [Vector.scale,Vector.next,Vector.mk.injEq] at e
  refine ⟨Nat.pos_of_mul_pos_left p,?_,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ pos
    rw [sum,mul_left_comm,e.1]
    apply bound.trans
    calc
      _ = 4*v.total*v.total := by ring
      _ ≤ 4*(6*v.d)*v.total := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.fourth)
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ pos
    rw [sum,mul_left_comm,e.2.1]
    apply bound.trans
    calc
      _ = 4*v.total*v.total := by ring
      _ ≤ 4*(25*v.c)*v.total := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.third)
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ pos
    rw [sum,mul_left_comm,e.2.2.1,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold Vector.X; have := h.first; omega)
  · apply Nat.le_of_mul_le_mul_left _ pos
    rw [sum,mul_left_comm,e.2.2.2,← mul_assoc,mul_comm v.X]
    exact Nat.mul_le_mul_right _ (by omega)

theorem growth (h : 6*2^(2^n) ≤ v.total) (small : g ≤ 6) (e : w.scale g = v.next) :
    6*2^(2^(n+1)) ≤ w.total := by
  have x1 : v.total ≤ v.X := by unfold Vector.X; omega
  have y1 : v.total ≤ v.Y := by have := v.y_eq; unfold Vector.total at *; omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 6 by decide)
  calc
    _ = (6*2^(2^n))*(6*2^(2^n)) := by rw [pow_succ 2 n,pow_mul]; ring
    _ ≤ v.X*v.Y := Nat.mul_le_mul (h.trans x1) (h.trans y1)
    _ = g*w.total := by rw [← Vector.total_scale,e,Vector.next_total]
    _ ≤ 6*w.total := Nat.mul_le_mul_right _ small

end KFOL.Rounds.Game.Size.Four
