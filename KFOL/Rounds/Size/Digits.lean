module

public import KFOL.Rounds.Size.Offers
public import KFOL.Rounds.Size.Grid

/-! # Two constant-sum rounds encode a base-four digit

Each pair of rounds uses the preceding game only once. Exchanging the
two designated roles supplies the reflected digits at no extra cost.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size.Offers
open Scalar
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]
variable {order : ExplicitOrder R} {cost : ℕ} {x a : ℝ}

private theorem sixth (order : ExplicitOrder R) : Offers order 21 (1/6) := by
  have h := (third order).step.step.step
  norm_num [parallel] at h
  exact h

private theorem seven_twelfths (order : ExplicitOrder R) : Offers order 29 (7/12) := by
  exact matrix (two_thirds order) (half order) (half order) (two_thirds order)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The composition of the two table values is affine. The intermediate
value lies between the two constant entries of the second table. -/
theorem digit (H : Offers order cost x) (hx : 1/3 ≤ x ∧ x ≤ 2/3)
    (ha : a = 0 ∨ a = 1/6) :
    Offers order (cost+124) ((x+1+2*a)/4) := by
  let b := (1+a)/2
  have A : Offers order 21 a := by
    rcases ha with rfl | rfl
    · simpa using ((one order).flip.mono (by norm_num : 1 ≤ 21))
    · exact sixth order
  have B : Offers order 29 b := by
    unfold b
    rcases ha with rfl | rfl
    · simpa using (half order).mono (by norm_num : 5 ≤ 29)
    · rw [show ((1:ℝ)+1/6)/2 = 7/12 by norm_num]
      exact seven_twelfths order
  have lt : a < x := by rcases ha with rfl | rfl <;> linarith [hx.1]
  have small : a < 1 := by linarith [hx.2]
  have den : 0 < x+1-a-a := by linarith
  let y := (x*1-a*a)/(x+1-a-a)
  have eq : y*(x+1-a-a) = x*1-a*a := div_mul_cancel₀ _ den.ne'
  have lo : a < y := by
    apply (lt_div_iff₀ den).mpr
    linarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr small)]
  have hi : y < b := by
    apply (div_lt_iff₀ den).mpr
    unfold b
    linarith [mul_pos (show 0 < 1-x by linarith [hx.2]) (sub_pos.mpr small)]
  have ab : a < b := lo.trans hi
  have Y := matrix H A A (one order) lt small lt small
    (show 0 ≤ y ∧ y ≤ 1 by unfold b at hi; constructor <;> linarith [A.bounds.1]) eq
  apply (matrix B Y A B ab hi hi ab _ _).mono (by omega)
  · constructor <;> linarith [hx.1,hx.2,A.bounds.1]
  · unfold b
    linear_combination -1/4 * eq

private theorem reduce (h : ℕ) (e : OnGrid (4^(h+1)) (3*x)) (n : ℕ) :
    OnGrid (4^h) (3*(4*x-1-(n:ℝ)/3)) := by
  obtain ⟨k,hk⟩ := e
  have H : OnGrid (4^h) (4*(3*x)) := by
    refine ⟨k,?_⟩
    rw [← hk,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [show 3*(4*x-1-(n:ℝ)/3) = (4*(3*x)-((3:ℕ):ℝ))-n by push_cast; ring]
  exact (H.sub (OnGrid.natural _ _)).sub (OnGrid.natural _ _)

/-- Every x in the central third with 3x on a grid of mesh 4⁻ʰ. -/
theorem digits (order : ExplicitOrder R) (h : ℕ)
    (hx : 1/3 ≤ x ∧ x ≤ 2/3) (e : OnGrid (4^h) (3*x)) :
    Offers order (9+124*h) x := by
  induction h generalizing x with
  | zero =>
    obtain ⟨k,hk⟩ := e
    rw [pow_zero,Nat.cast_one,one_mul] at hk
    have lo : (1:ℝ) ≤ k := by linarith [hx.1]
    have hi : (k:ℝ) ≤ 2 := by linarith [hx.2]
    have a : 1 ≤ k := by exact_mod_cast lo
    have b : k ≤ 2 := by exact_mod_cast hi
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · norm_num at hk
      rw [show x = 1/3 by linarith]
      exact third order
    · norm_num at hk
      rw [show x = 2/3 by linarith]
      exact two_thirds order
  | succ h ih =>
    have left {t : ℝ} (ht : 1/3 ≤ t ∧ t ≤ 1/2) (g : OnGrid (4^(h+1)) (3*t)) :
        Offers order (9+124*(h+1)) t := by
      by_cases low : t ≤ 5/12
      · have hz : 1/3 ≤ 4*t-1-((0:ℕ):ℝ)/3 ∧ 4*t-1-((0:ℕ):ℝ)/3 ≤ 2/3 := by
          norm_num; constructor <;> linarith [ht.1]
        have s := (ih hz (reduce h g 0)).digit hz (Or.inl rfl)
        rw [show (4*t-1-((0:ℕ):ℝ)/3+1+2*0)/4 = t by push_cast; ring] at s
        exact s.mono (by omega)
      · have hz : 1/3 ≤ 4*t-1-((1:ℕ):ℝ)/3 ∧ 4*t-1-((1:ℕ):ℝ)/3 ≤ 2/3 := by
          norm_num; constructor <;> linarith [ht.2]
        have s := (ih hz (reduce h g 1)).digit hz (Or.inr rfl)
        rw [show (4*t-1-((1:ℕ):ℝ)/3+1+2*(1/6))/4 = t by push_cast; ring] at s
        exact s.mono (by omega)
    by_cases low : x ≤ 1/2
    · exact left ⟨hx.1,low⟩ e
    have g : OnGrid (4^(h+1)) (3*(1-x)) := by
      rw [show 3*(1-x) = ((3:ℕ):ℝ)-3*x by push_cast; ring]
      exact (OnGrid.natural _ _).sub e
    simpa using (left ⟨by linarith [hx.2],by linarith⟩ g).flip

end KFOL.Rounds.Game.Size.Offers
