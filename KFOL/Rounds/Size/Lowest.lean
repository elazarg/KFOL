module

public import KFOL.Rounds.Size.Grid

/-! # Reduced denominators and cancellation in the sum of two shares -/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size

/-- The denominator of a nonnegative rational number in lowest terms. -/
def Lowest (x : ℝ) (P : ℕ) :=
  0 < P ∧ ∃ A : ℕ, Nat.Coprime A P ∧ (P:ℝ)*x = A

namespace Lowest
variable {x y : ℝ} {P Q D A B : ℕ}

theorem grid (h : Lowest x P) : OnGrid P x := by
  obtain ⟨_,a,_,ha⟩ := h
  exact ⟨a,by simpa using ha⟩

theorem nonneg (h : Lowest x P) : 0 ≤ x := by
  obtain ⟨pos,a,_,ha⟩ := h
  have : (0:ℝ) ≤ (P:ℝ)*x := ha.symm ▸ Nat.cast_nonneg _
  exact nonneg_of_mul_nonneg_right this (by positivity : (0:ℝ) < P)

theorem divides (h : Lowest x P) (g : OnGrid D x) : P ∣ D := by
  obtain ⟨b,hb⟩ := g.nat h.nonneg
  obtain ⟨_,a,co,ha⟩ := h
  have e : (D:ℝ)*a = P*b := by rw [← ha,← hb]; ring
  have e' : D*a = P*b := by exact_mod_cast e
  exact co.symm.dvd_of_dvd_mul_right ⟨b,e'⟩

theorem of_grid (dp : 0 < D) (g : OnGrid D x) (nn : 0 ≤ x) : ∃ P, Lowest x P := by
  obtain ⟨a,ha⟩ := g.nat nn
  let d := a.gcd D
  have hd : 0 < d := Nat.gcd_pos_of_pos_right a dp
  have dd : d * (D / d) = D := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have da : d * (a / d) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  refine ⟨D/d,?_,a/d,Nat.coprime_div_gcd_div_gcd (by exact hd),?_⟩
  · exact Nat.pos_of_mul_pos_left (by rw [dd]; exact dp)
  apply mul_left_cancel₀ (by positivity : (d:ℝ) ≠ 0)
  rw [← mul_assoc,← Nat.cast_mul,dd,ha,← Nat.cast_mul,da]

private theorem cross_dvd (h : Lowest x P) (g : Lowest y Q)
    (s : OnGrid D (1-x-y)) : P ∣ D*Q := by
  have t : OnGrid (D*Q) (1-x-y) := by rw [mul_comm]; exact s.scale Q
  apply h.divides
  rw [show x = 1-y-(1-x-y) by ring]
  exact ((g.grid.scale D).flip).sub t

/-- Clearing the other summand and then taking a least common multiple
loses at most the square of the original gcd. -/
theorem cancellation (h : Lowest x P) (g : Lowest y Q) (dp : 0 < D)
    (s : OnGrid D (1-x-y)) : P*Q ≤ D*(Nat.gcd P Q)^2 := by
  have a : P ∣ D*Nat.gcd P Q := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left _ _) (cross_dvd h g s)
  have b : Q ∣ D*Nat.gcd P Q := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (cross_dvd g h (by rwa [show 1-y-x = 1-x-y by ring])) (dvd_mul_left _ _)
  have pos := Nat.gcd_pos_of_pos_left Q h.1
  have le := Nat.le_of_dvd (by positivity : 0 < D*Nat.gcd P Q) (Nat.lcm_dvd a b)
  rw [← Nat.gcd_mul_lcm,show D*Nat.gcd P Q^2 = Nat.gcd P Q*(D*Nat.gcd P Q) by ring]
  exact Nat.mul_le_mul_left _ le

end Lowest

end KFOL.Rounds.Game.Size
