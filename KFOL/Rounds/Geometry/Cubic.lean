module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # No nonconstant rational family on the cubic of winning probabilities

For x = p/q and w = m/n the equation reads
`m² q (p+2q) = n² p (2p+q)`. The four linear combinations of p and q
are pairwise coprime. Their product is a square. It must divide the
square of the Wronskian of p and q, which has lower
degree unless the coordinate functions are constant.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Geometry.Cubic
open Polynomial

private theorem two : IsUnit (2 : ℝ[X]) := by
  simpa only [map_ofNat] using (isUnit_C.mpr (show IsUnit (2 : ℝ) from isUnit_iff_ne_zero.mpr (by norm_num)))

private theorem three : IsUnit (3 : ℝ[X]) := by
  simpa only [map_ofNat] using (isUnit_C.mpr (show IsUnit (3 : ℝ) from isUnit_iff_ne_zero.mpr (by norm_num)))

variable {p q r s m n : ℝ[X]}

private theorem pairs (cop : IsCoprime p q) :
    IsCoprime (p*q) ((2*p+q)*(p+2*q)) ∧ IsCoprime (2*p+q) (p+2*q) := by
  have pr : IsCoprime p (2*p+q) := cop.mul_add_right_right _
  have ps : IsCoprime p (p+2*q) := by
    have h := (isCoprime_mul_unit_left_right two _ _).mpr cop
    simpa only [mul_one] using h.mul_add_left_right 1
  have qr : IsCoprime q (2*p+q) := by
    have h := (isCoprime_mul_unit_left_right two _ _).mpr cop.symm
    simpa only [mul_one] using h.add_mul_left_right 1
  have qs : IsCoprime q (p+2*q) := cop.symm.add_mul_right_right _
  refine ⟨(pr.mul_right ps).mul_left (qr.mul_right qs),?_⟩
  have h := (isCoprime_mul_unit_left_right three _ _).mpr pr.symm
  have e : 3*p = -(p+2*q) + 2*(2*p+q) := by ring
  rw [e] at h
  exact (IsCoprime.neg_right_iff _ _).mp h.of_add_mul_right_right

/-- A coprime factor of a square divides the square of its derivative. -/
private theorem derivative_square (cop : IsCoprime p q) (sq : p*q = m^2) :
    p ∣ derivative p ^ 2 := by
  have h : p ∣ derivative (p*q) ^ 2 := by
    rw [sq, pow_two m,derivative_mul]
    refine ⟨q * (2 * derivative m)^2,?_⟩
    rw [← mul_assoc,sq]
    ring
  have h' : p ∣ (derivative p)^2 * (q*q) := by
    rw [derivative_mul] at h
    convert dvd_sub h (dvd_mul_right p
      (p * (derivative q)^2 + 2 * q * derivative p * derivative q)) using 1
    ring
  exact (cop.mul_right cop).dvd_of_dvd_mul_right h'

private theorem divides (p q : ℝ[X]) (h : p ∣ derivative p ^ 2) :
    p ∣ wronskian p q ^ 2 := by
  convert dvd_add (h.mul_right (q^2)) (dvd_mul_right p
    (p * derivative q ^ 2 - 2 * derivative p * derivative q * q)) using 1
  unfold wronskian
  ring

private theorem pair_divides (cop : IsCoprime p q) (other : IsCoprime (p*q) r)
    (sq : p*q*r = m^2) : p*q ∣ wronskian p q ^ 2 := by
  have hp := derivative_square (cop.mul_right other.of_mul_left_left)
    (show p*(q*r) = m^2 by rw [← mul_assoc,sq])
  have hq := derivative_square (cop.symm.mul_right other.of_mul_left_right)
    (show q*(p*r) = m^2 by rw [← mul_assoc,mul_comm q p,sq])
  apply cop.mul_dvd (divides p q hp)
  rw [← neg_sq,wronskian_neg_eq]
  exact divides q p hq

private theorem constant (cop : IsCoprime p q) (hr : r = 2*p+q) (hs : s = p+2*q)
    (sq : p*q*(r*s) = m^2) : p.natDegree = 0 ∧ q.natDegree = 0 := by
  have relation : wronskian r s = 3 * wronskian p q := by
    rw [hr,hs]
    simp only [wronskian,map_add,derivative_mul,derivative_ofNat,zero_mul,zero_add]
    ring
  obtain ⟨other,rs⟩ : IsCoprime (p*q) (r*s) ∧ IsCoprime r s := by
    rw [hr,hs]
    exact pairs cop
  by_cases hw : wronskian p q = 0
  · have both := cop.wronskian_eq_zero_iff.mp hw
    exact ⟨derivative_eq_zero.mp both.1, derivative_eq_zero.mp both.2⟩
  have hw' : wronskian r s ≠ 0 := by rw [relation]; exact mul_ne_zero three.ne_zero hw
  have h₁ : p*q ∣ wronskian p q ^ 2 := pair_divides cop other sq
  have h₂ : r*s ∣ wronskian r s ^ 2 :=
    pair_divides rs other.symm (by rw [mul_comm (r*s),sq])
  have h₃ : p*q*(r*s) ∣ wronskian r s ^ 2 := by
    apply other.mul_dvd _ h₂
    rw [relation,mul_pow]
    exact dvd_mul_of_dvd_right h₁ _
  have le := natDegree_le_of_dvd h₃ (pow_ne_zero 2 hw')
  have nz := ne_zero_of_dvd_ne_zero (pow_ne_zero 2 hw') h₃
  rw [natDegree_pow,natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),
    natDegree_mul (left_ne_zero_of_mul (left_ne_zero_of_mul nz))
      (right_ne_zero_of_mul (left_ne_zero_of_mul nz)),
    natDegree_mul (left_ne_zero_of_mul (right_ne_zero_of_mul nz))
      (right_ne_zero_of_mul (right_ne_zero_of_mul nz))] at le
  have eq : (wronskian r s).natDegree = (wronskian p q).natDegree := by
    rw [relation,natDegree_mul three.ne_zero hw]
    simp
  have := natDegree_wronskian_lt_add hw
  have := natDegree_wronskian_lt_add hw'
  omega

/-- For a reduced real rational parametrization satisfying the cubic
identity, the first coordinate is constant. -/
theorem obstruction (cop : IsCoprime p q) (reduced : IsCoprime m n)
    (den : n ≠ 0) (curve : m^2 * (q * (p+2*q)) = n^2 * (p * (2*p+q))) :
    p.natDegree = 0 ∧ q.natDegree = 0 := by
  have rel : IsCoprime (n^2) (m^2) := by
    rw [sq,sq]
    have c := reduced.symm.mul_left reduced.symm
    exact c.mul_right c
  obtain ⟨d,hd⟩ := rel.dvd_of_dvd_mul_left (curve.symm ▸ dvd_mul_right (n^2) (p*(2*p+q)) :
    n^2 ∣ m^2 * (q * (p+2*q)))
  have e : m^2 * d = p * (2*p+q) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 den)
    rw [← curve,hd]
    ring
  apply constant (m := m*n*d) cop (r := 2*p+q) (s := p+2*q) rfl rfl
  calc
    _ = (p*(2*p+q)) * (q*(p+2*q)) := by ring
    _ = (m*n*d)^2 := by rw [← e,hd]; ring

end KFOL.Rounds.Geometry.Cubic
