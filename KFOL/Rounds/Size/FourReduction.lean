module

public import KFOL.Rounds.Size.FourSmall
public import KFOL.Rounds.Size.FourLarge

/-! # Reduction loses a factor of at most six -/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size.Four

structure Good (v : Vector) : Prop where
  two : Two v
  three : Three v
  large : Large v

theorem Good.seed : Good Four.seed := ⟨Two.seed,Three.seed,Large.seed⟩

namespace Vector

def content (v : Vector) := v.a.gcd (v.b.gcd (v.c.gcd v.d))

private theorem scales_cancel {u v : Vector} {m : ℕ} (pos : 0 < m)
    (e : u.scale m = v.scale m) : u = v := by
  cases u; cases v
  simpa only [scale,mk.injEq,Nat.mul_right_inj pos.ne'] using e

private theorem combine {u v : Vector} {m n : ℕ} (pos : 0 < n)
    (co : Nat.Coprime m n) (e : u.scale m = v.scale n) :
    ∃ w : Vector, w.scale n = u ∧ w.scale m = v := by
  have eq {a b : ℕ} (h : m*a = n*b) : a%n = 0 :=
    Nat.mod_eq_zero_of_dvd (co.symm.dvd_of_dvd_mul_left ⟨b,h⟩)
  have same := e
  simp only [scale,mk.injEq] at same
  have zero : u.rem n = ⟨0,0,0,0⟩ := by
    simp only [rem,mk.injEq]
    exact ⟨eq same.1,eq same.2.1,eq same.2.2.1,eq same.2.2.2⟩
  have du := u.exact_divide zero
  refine ⟨_,du,scales_cancel pos ?_⟩
  rw [← e,scale_scale,mul_comm,← scale_scale,du]

end Vector

variable {v : Vector}

theorem Good.step (h : Good v) :
    ∃ (g : ℕ) (w : Vector), 0 < g ∧ g ≤ 6 ∧ w.scale g = v.next ∧ Good w := by
  obtain ⟨m,u,hm,eu,hu⟩ := h.two.step
  obtain ⟨n,t,hn,et,ht⟩ := h.three.step
  have co : Nat.Coprime m n := by rcases hm with rfl | rfl <;>
    rcases hn with rfl | rfl <;> decide
  obtain ⟨w,uw,tw⟩ := Vector.combine (by omega) co (eu.trans et.symm)
  have eq : w.scale (m*n) = v.next := by rw [← Vector.scale_scale,uw,eu]
  rw [← uw] at hu
  rw [← tw] at ht
  exact ⟨m*n,w,mul_pos (by omega) (by omega),
    Nat.mul_le_mul (show m ≤ 2 by omega) (show n ≤ 3 by omega),
    eq,hu.cancel hn,ht.cancel hm,h.large.step eq⟩

theorem Good.coprime (h : Good v) : v.content = 1 := by
  by_contra ne
  obtain ⟨p,prime,dv⟩ := Nat.exists_prime_and_dvd ne
  simp only [Vector.content,Nat.dvd_gcd_iff] at dv
  have zero : v.rem p = ⟨0,0,0,0⟩ := by
    simp only [Vector.rem,Vector.mk.injEq,Nat.dvd_iff_mod_eq_zero.symm]
    exact dv
  by_cases eq : p = 2
  · subst p; exact h.two.primitive zero
  by_cases eq' : p = 3
  · subst p; exact h.three.primitive zero
  have np : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) prime
  let : Fact p.Prime := ⟨prime⟩
  have le := prime.two_le
  exact (h.large p prime (by omega)).nonzero ((ZMod.natCast_eq_zero_iff _ _).mpr dv.1)
    ((ZMod.natCast_eq_zero_iff _ _).mpr dv.2.1) ((ZMod.natCast_eq_zero_iff _ _).mpr dv.2.2.1)

/-- The vector's sum is the least common denominator. -/
theorem Good.least (h : Good v) {q : ℕ}
    (a : v.total ∣ q*v.a) (b : v.total ∣ q*v.b)
    (c : v.total ∣ q*v.c) (d : v.total ∣ q*v.d) : v.total ∣ q := by
  have g := Nat.dvd_gcd a (Nat.dvd_gcd b (Nat.dvd_gcd c d))
  rw [Nat.gcd_mul_left,Nat.gcd_mul_left,Nat.gcd_mul_left] at g
  change v.total ∣ q*v.content at g
  rwa [h.coprime,mul_one] at g

end KFOL.Rounds.Game.Size.Four
