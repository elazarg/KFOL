module

public import KFOL.Rounds.Size.Denominators
public import Mathlib.Data.Nat.Fib.Basic

/-! # Tracking two logarithmic denominator bounds

L bounds a common denominator and S bounds the product of two
coordinate denominators. At a three-player gate the active players
use determinants and their product supplies the third denominator.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size.Fibonacci

def L (n : ℕ) := Nat.fib (n+4)-3
def S (n : ℕ) := Nat.fib (n+5)-5

private theorem lb (n : ℕ) : 3 ≤ Nat.fib (n+4) ∧ 5 ≤ Nat.fib (n+5) :=
  ⟨(by decide : 3 ≤ Nat.fib 4).trans (Nat.fib_mono (by omega)),
    (by decide : 5 ≤ Nat.fib 5).trans (Nat.fib_mono (by omega))⟩

theorem L_succ (n : ℕ) : L (n+1) = 2+S n := by
  unfold L S
  have := lb n
  rw [show n+1+4 = n+5 by omega]
  omega

theorem S_succ (n : ℕ) : S (n+1) = 3+S n+L n := by
  unfold L S
  have := lb n
  rw [show n+1+5 = n+4+2 by omega,Nat.fib_add_two (n:=n+4),show n+4+1=n+5 by omega]
  omega

private theorem add (m n : ℕ) : L m+L n ≤ L (m+n) ∧ S m+S n ≤ S (m+n) := by
  induction n generalizing m with
  | zero => simp [show L 0 = 0 by decide,show S 0 = 0 by decide]
  | succ n ih =>
    have h₁ : L m ≤ S m := by
      cases m with
      | zero => decide
      | succ m => rw [L_succ,S_succ]; omega
    rw [← Nat.add_assoc,L_succ,L_succ,S_succ,S_succ]
    have := ih m
    omega

theorem mono {m n : ℕ} (h : m ≤ n) : L m ≤ L n := by
  unfold L
  exact Nat.sub_le_sub_right (Nat.fib_mono (by omega)) _

variable {A B C D m n p q : ℕ}

private theorem product {a b c d : ℕ} (u : A ≤ 2^a) (v : B ≤ 2^b)
    (w : C ≤ 2^c) (z : D ≤ 2^d) :
    A*B*C*D ≤ 2^(a+b+c+d) := by
  rw [pow_add,pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul u v) w) z

theorem one_limit (u : A ≤ 2^L m) (v : B ≤ 2^L n)
    (w : C ≤ 2^L p) (z : D ≤ 2^L q) :
    2*(A*B*C*D) ≤ 2^(1+L (m+n+p+q)) := by
  rw [pow_add,pow_one]
  apply Nat.mul_le_mul_left
  apply (product u v w z).trans
  exact Nat.pow_le_pow_right (by norm_num) (by
    linarith [(add m n).1,(add (m+n) p).1,(add (m+n+p) q).1])

theorem two_limit {A' B' C' D' X Y : ℕ}
    (u : A*A' ≤ 2^S m) (v : B*B' ≤ 2^S n)
    (w : C*C' ≤ 2^S p) (z : D*D' ≤ 2^S q)
    (hx : X ≤ 2*(A*B*C*D)) (hy : Y ≤ 2*(A'*B'*C'*D')) :
    X*Y ≤ 2^L (m+n+p+q+1) := by
  apply (Nat.mul_le_mul hx hy).trans
  rw [L_succ,pow_add,show 2*(A*B*C*D)*(2*(A'*B'*C'*D')) =
    2^2*(A*A'*(B*B')*(C*C')*(D*D')) by ring]
  apply Nat.mul_le_mul_left
  apply (product u v w z).trans
  exact Nat.pow_le_pow_right (by norm_num) (by
    linarith [(add m n).2,(add (m+n) p).2,(add (m+n+p) q).2])

theorem combine {X Y r : ℕ} (a : X ≤ 2^(1+L r)) (b : Y ≤ 2^L (r+1)) :
    X*Y ≤ 2^S (r+1) := by
  apply (Nat.mul_le_mul a b).trans
  rw [← pow_add,L_succ,S_succ]
  ring_nf
  exact le_rfl

end KFOL.Rounds.Game.Size.Fibonacci
