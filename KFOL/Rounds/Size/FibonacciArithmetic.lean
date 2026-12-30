module

public import KFOL.Rounds.Size.Lowest
public import Mathlib.Data.Nat.Fib.Basic

/-! # A rational map with Fibonacci growth of bit lengths

Starting with a = 1/2 and b = 0, let x = a/(1+a), y = 1/(2-b)
and replace (a,b) by (1-x-y,x). Two divisibility invariants
prevent cancellation in the reduced denominator of the first share.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size.Fibonacci

def x (a : ℝ) := a/(1+a)
def y (b : ℝ) := 1/(2-b)
def z (a b : ℝ) := 1-x a-y b

structure State (a b : ℝ) (P Q : ℕ) : Prop where
  pos : 0 < P
  pos' : 0 < Q
  dvd : Q ∣ P
  fractions : ∃ A B : ℕ, Nat.Coprime A P ∧ (P:ℝ)*a = A ∧
    Nat.Coprime B Q ∧ (Q:ℝ)*b = B ∧ Nat.Coprime (P+A) (2*Q-B)

theorem seed : State (1/2) 0 2 1 :=
  ⟨by decide,by decide,by decide,1,0,by decide,by norm_num,by decide,by norm_num,by decide⟩

variable {a b : ℝ} {P Q : ℕ}

theorem State.lowest (h : State a b P Q) : Lowest a P ∧ Lowest b Q := by
  obtain ⟨A,B,hA,eA,hB,eB,_⟩ := h.fractions
  exact ⟨⟨h.pos,A,hA,eA⟩,⟨h.pos',B,hB,eB⟩⟩

theorem interior (ha : 1/8 ≤ a) (hb : 0 ≤ b) (hc : 1/2 ≤ 1-a-b) :
    1/8 ≤ z a b ∧ 1/9 ≤ x a ∧ 1/2 ≤ y b := by
  have u : 0 < 1+a := by linarith
  have v : 0 < 2-b := by linarith
  refine ⟨?_,(div_le_div_iff₀ (by norm_num) u).mpr (by linarith),
    (div_le_div_iff₀ (by norm_num) v).mpr (by linarith)⟩
  have e : z a b = (1-a-b)/((1+a)*(2-b)) := by
    unfold z x y
    field_simp
    ring
  rw [e,le_div_iff₀ (mul_pos u v)]
  nlinarith [mul_nonneg (show 0 ≤ a by linarith) hb]

/-- The next denominator of the first share is a product. The new
coprimality follows from the exact identity
XY + N = PQ + (2P + A)(Y - Q), where N/(XY) is the new share. -/
theorem State.step (h : State a b P Q) (hb : b ≤ 1) (hz : 0 ≤ z a b) :
    ∃ P' Q', State (z a b) (x a) P' Q' ∧ P*Q ≤ P' ∧ P ≤ Q' := by
  have ap := h.lowest.1.nonneg
  have pp := h.pos
  have qp := h.pos'
  obtain ⟨A,B,hA,eA,hB,eB,co⟩ := h.fractions
  let X := P+A
  let Y := 2*Q-B
  have bq : B ≤ Q := by
    have le : (B:ℝ) ≤ Q := by rw [← eB]; nlinarith [Nat.cast_nonneg (α := ℝ) Q]
    exact_mod_cast le
  have px : P ≤ X := by unfold X; omega
  have qy : Q ≤ Y := by unfold Y; omega
  have xp : 0 < X := pp.trans_le px
  have yp : 0 < Y := qp.trans_le qy
  have hX : Nat.Coprime A X := by simpa [X] using hA
  have hY : Nat.Coprime Q Y := by
    rw [show Y = Q + (Q-B) by unfold Y; omega,Nat.coprime_self_add_right,
      Nat.coprime_self_sub_right bq]
    exact hB.symm
  have ex : (X:ℝ)*x a = A := by
    rw [x,← mul_div_assoc,div_eq_iff (by linarith : 1+a ≠ 0)]
    unfold X
    rw [Nat.cast_add]
    linarith
  have ey : (Y:ℝ)*y b = Q := by
    rw [y,← mul_div_assoc,div_eq_iff (by linarith : 2-b ≠ 0)]
    unfold Y
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
    linarith
  have lowX : Lowest (x a) X := ⟨xp,A,hX,ex⟩
  have lowY : Lowest (y b) Y := ⟨yp,Q,hY,ey⟩
  have g : OnGrid (X*Y) (z a b) := by
    apply OnGrid.sub _ (lowY.grid.scale X)
    rw [mul_comm]
    exact (lowX.grid.scale Y).flip
  obtain ⟨D,lowD⟩ := Lowest.of_grid (mul_pos xp yp) g hz
  have le : X*Y ≤ D := by
    have v := Lowest.cancellation lowX lowY lowD.1 lowD.grid
    change Nat.gcd X Y = 1 at co
    simpa [co] using v
  obtain rfl : D = X*Y := le_antisymm (Nat.le_of_dvd (mul_pos xp yp) (lowD.divides g)) le
  obtain ⟨dp,N,hN,eN⟩ := lowD
  refine ⟨X*Y,X,⟨dp,xp,dvd_mul_right _ _,N,A,hN,eN,hX,ex,?_⟩,Nat.mul_le_mul px qy,px⟩
  have ed : X*Y+N = P*Q+(2*P+A)*(Y-Q) := by
    have eq : (X:ℝ)*Y+N = P*Q+(2*(P:ℝ)+A)*(Y-Q) := by
      rw [← eN,Nat.cast_mul,z]
      have eqx : (X:ℝ) = P+A := by simp [X]
      linear_combination - (Y:ℝ) * ex - (X:ℝ) * ey +
        (2*(Y:ℝ)-Q) * eqx
    rw [← Nat.cast_sub qy] at eq
    exact_mod_cast eq
  rw [ed,show 2*X-A = 2*P+A by unfold X; omega,Nat.coprime_add_mul_left_left]
  have cop : Nat.Coprime (2*P+A) P := by simpa using hA
  exact (cop.mul_right (cop.of_dvd_right h.dvd)).symm

end KFOL.Rounds.Game.Size.Fibonacci
