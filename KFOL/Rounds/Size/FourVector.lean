module

public import KFOL.Rounds.Size.Grid

/-! # Integer coordinates for a four-player lottery

The common denominator is the sum of the four entries. The update
multiplies two denominators and rotates the active pair. We keep
the formula homogeneous, including in the checks modulo prime powers.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size.Four

structure Vector where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq

def seed : Vector := ⟨9,3,2,3⟩

namespace Vector

variable (v : Vector)

def total := v.a+v.b+v.c+v.d
def X := v.total+v.a
def Y := 2*v.a+v.b+2*v.c+2*v.d

theorem y_eq : v.Y+v.b = 2*v.total := by unfold Y total; ring

def next : Vector := ⟨v.d*v.total,v.c*v.total,v.a*v.Y,v.total*v.X⟩

theorem next_total : v.next.total = v.X*v.Y := by
  simp only [next,total,X,Y]
  ring

def scale (n : ℕ) : Vector := ⟨n*v.a,n*v.b,n*v.c,n*v.d⟩
def divide (n : ℕ) : Vector := ⟨v.a/n,v.b/n,v.c/n,v.d/n⟩
def rem (n : ℕ) : Vector := ⟨v.a%n,v.b%n,v.c%n,v.d%n⟩
def plus (w : Vector) : Vector := ⟨v.a+w.a,v.b+w.b,v.c+w.c,v.d+w.d⟩

theorem total_scale (n : ℕ) : (v.scale n).total = n*v.total := by
  simp [total,scale,mul_add]

@[simp] theorem scale_one : v.scale 1 = v := by simp [scale]

theorem scale_scale (n m : ℕ) : (v.scale n).scale m = v.scale (m*n) := by
  simp [scale,mul_assoc]

theorem lift_eq (m k : ℕ) :
    (v.rem m).plus (((v.divide m).rem k).scale m) = v.rem (m*k) := by
  have aux (a : ℕ) : a%m + m*(a/m%k) = a%(m*k) := by
    simpa only [Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod] using
      Nat.mod_add_div (a%(m*k)) m
  simp [rem,plus,divide,scale,aux]

theorem exact_divide {m : ℕ} (h : v.rem m = ⟨0,0,0,0⟩) :
    (v.divide m).scale m = v := by
  simp only [rem,Vector.mk.injEq] at h
  simp [divide,scale,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.1),
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.2.1),
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.2.2.1),
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.2.2.2)]

theorem rem_rem {k n : ℕ} (d : n ∣ k) : (v.rem k).rem n = v.rem n := by
  simp [rem,Nat.mod_mod_of_dvd _ d]

theorem rem_divide (n m : ℕ) :
    (v.rem (m*n)).divide m = (v.divide m).rem n := by
  simp [rem,divide,Nat.mod_mul_right_div_self]

theorem scale_rem (m n : ℕ) :
    ((v.rem m).scale n).rem m = (v.scale n).rem m := by
  simp [scale,rem,Nat.mul_mod_mod]

theorem next_rem (m : ℕ) : (v.rem m).next.rem m = v.next.rem m := by
  have same (a : ℕ) : a%m ≡ a [MOD m] := Nat.mod_mod _ _
  have a := same v.a
  have b := same v.b
  have c := same v.c
  have d := same v.d
  have p := ((a.add b).add c).add d
  have y := (((a.mul_left 2).add b).add (c.mul_left 2)).add (d.mul_left 2)
  simp only [next,rem,Vector.mk.injEq]
  exact ⟨d.mul p,c.mul p,a.mul y,p.mul (p.add a)⟩

end Vector
end KFOL.Rounds.Game.Size.Four
