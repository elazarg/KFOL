module

public import KFOL.Rounds.Size.Grid
public import Mathlib.Data.Nat.Fib.Basic

/-! # Two-player denominator arithmetic

The induction bounds the denominator and both complementary
numerators. Pairing the high cells and pairing the low cells makes
the Fibonacci addition law apply before the two bounds are added.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size.Binary

def F (n : ℕ) : ℝ := Nat.fib n

theorem F_nonneg (n : ℕ) : 0 ≤ F n := Nat.cast_nonneg _

private theorem addition (m n : ℕ) :
    F (m+n+1) = F m*F n + F (m+1)*F (n+1) := by
  unfold F
  rw [Nat.fib_add m n,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]

theorem product (m n : ℕ) : F (m+1)*F (n+1) ≤ F (m+n+1) := by
  rw [addition]
  exact le_add_of_nonneg_left (mul_nonneg (F_nonneg _) (F_nonneg _))

theorem sum (m n : ℕ) :
    F (m+1)*F (n+2) + F (n+1)*F (m+2) ≤ F (m+n+3) := by
  rw [show m+n+3 = (m+1)+(n+1)+1 by omega,addition (m+1) (n+1)]
  have le (j : ℕ) : F (j+1) ≤ F (j+2) := Nat.cast_le.mpr Nat.fib_le_fib_succ
  linarith [mul_nonneg (sub_nonneg.mpr (le m)) (sub_nonneg.mpr (le n))]

structure Bound (m P : ℕ) (a : ℝ) : Prop where
  pos : 0 < P
  grid : OnGrid P a
  start : 0 ≤ a
  stop : a ≤ 1
  den : (P:ℝ) ≤ F (m+2)
  num : (P:ℝ)*a ≤ F (m+1)
  other : (P:ℝ)*(1-a) ≤ F (m+1)

namespace Bound
variable {m n i j P Q R S : ℕ} {a b c d : ℝ}

theorem flip (A : Bound m P a) : Bound m P (1-a) :=
  ⟨A.pos,A.grid.flip,sub_nonneg.mpr A.stop,sub_le_self _ A.start,
    A.den,A.other,by rw [sub_sub_cancel]; exact A.num⟩

theorem both (A : Bound m P a) (B : Bound n Q b) :
    (P:ℝ)*Q*(a*b) ≤ F (m+n+1) := by
  rw [mul_mul_mul_comm]
  exact (mul_le_mul A.num B.num (mul_nonneg (Nat.cast_nonneg _) B.start)
    (F_nonneg _)).trans (product m n)

/-- The complementary numerator after multiplying two shares. -/
theorem either (A : Bound m P a) (B : Bound n Q b) :
    (P:ℝ)*Q*(1-(1-a)*(1-b)) ≤ F (m+n+2) := by
  have plus : F (n+2) = F n+F (n+1) := by
    unfold F
    rw [Nat.fib_add_two (n:=n),Nat.cast_add]
  calc
    _ = (P:ℝ)*a*Q + ((P:ℝ)*(1-a))*(Q*b) := by ring
    _ ≤ (P:ℝ)*a*F (n+2) + ((P:ℝ)*(1-a))*F (n+1) :=
      add_le_add (mul_le_mul_of_nonneg_left B.den (mul_nonneg (Nat.cast_nonneg _) A.start))
        (mul_le_mul_of_nonneg_left B.num (mul_nonneg (Nat.cast_nonneg _) A.flip.start))
    _ = (P:ℝ)*a*F n + (P:ℝ)*F (n+1) := by rw [plus]; ring
    _ ≤ F (m+1)*F n + F (m+2)*F (n+1) :=
      add_le_add (mul_le_mul_of_nonneg_right A.num (F_nonneg _))
        (mul_le_mul_of_nonneg_right A.den (F_nonneg _))
    _ = F (m+n+2) := by rw [show m+n+2 = m+1+n+1 by omega,addition (m+1) n]

theorem determinant (A : Bound m P a) (B : Bound n Q b)
    (C : Bound i R c) (D : Bound j S d) :
    ((P:ℝ)*Q)*(R*S)*(a*b-c*d) ≤ F (m+n+1)*F (i+j+2) := by
  have ab : a*b ≤ 1 := (mul_le_mul_of_nonneg_right A.stop B.start).trans (by rw [one_mul]; exact B.stop)
  have cd : c*d ≤ 1 := (mul_le_mul_of_nonneg_right C.stop D.start).trans (by rw [one_mul]; exact D.stop)
  have le : a*b-c*d ≤ a*b*(1-c*d) := by
    linarith [mul_nonneg (sub_nonneg.mpr ab) (mul_nonneg C.start D.start)]
  have right := C.flip.either D.flip
  rw [sub_sub_cancel,sub_sub_cancel] at right
  apply (mul_le_mul_of_nonneg_left le (by positivity :
    0 ≤ ((P:ℝ)*Q)*(R*S))).trans
  rw [mul_mul_mul_comm]
  exact mul_le_mul (A.both B) right
    (mul_nonneg (by positivity) (sub_nonneg.mpr cd)) (F_nonneg _)

end Bound
end KFOL.Rounds.Game.Size.Binary
