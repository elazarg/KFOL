module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Balancing transfers against two independent mixtures

The guard inequalities exclude mixtures across boxes. Within one box
the row and column equations of a block are solvable exactly when
the weighted sum of its fixed transfers vanishes. The final free row
then absorbs the column imbalance of all blocks at once.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Geometry.Transfer

/-- Here α,β are the two masses on a given box. The conditional
transfer h is bounded by two guard deviations and two deviations
to the distinguished actions in that box. -/
theorem guards {α β x y h μ L δ : ℝ}
    (a : 0 < α) (a' : α ≤ 1) (b : 0 < β) (b' : β ≤ 1)
    (rate : 0 < μ) (minL : μ ≤ L) (maxL : L ≤ 3*μ) (bonus : 0 < δ)
    (left : μ*(y-1/2) + (1-β)/β*δ ≤ h)
    (right : h ≤ μ*(x-1/2) - (1-α)/α*δ)
    (row : -L*y ≤ h) (col : h ≤ -L*x) :
    α = 1 ∧ β = 1 ∧ x = y ∧ h = μ*(x-1/2) ∧ h = -L*x ∧ 1/8 ≤ x ∧ x ≤ 1/4 := by
  have pos := rate.trans_le minL
  have xy : x ≤ y := by
    by_contra! gt
    linarith [mul_lt_mul_of_pos_left gt pos]
  have r := mul_nonneg (div_nonneg (sub_nonneg.mpr a') a.le) bonus.le
  have s := mul_nonneg (div_nonneg (sub_nonneg.mpr b') b.le) bonus.le
  have eq : x = y := le_antisymm xy (le_of_not_gt fun lt => by
    linarith [mul_lt_mul_of_pos_left lt rate])
  subst y
  have ha : α = 1 := by
    by_contra ne
    have := mul_pos (div_pos (sub_pos.mpr (lt_of_le_of_ne a' ne)) a) bonus
    linarith
  have hb : β = 1 := by
    by_contra ne
    have := mul_pos (div_pos (sub_pos.mpr (lt_of_le_of_ne b' ne)) b) bonus
    linarith
  have h₁ : h = μ*(x-1/2) := by linarith
  have h₂ : h = -L*x := by linarith
  refine ⟨ha,hb,rfl,h₁,h₂,?_,?_⟩
  · by_contra! lt
    linarith [mul_lt_mul_of_pos_left lt (add_pos rate pos)]
  · by_contra! gt
    linarith [mul_lt_mul_of_pos_left gt (add_pos rate pos)]

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Contribution of the fixed part of a block to the mean transfer. -/
def form (x : I → ℝ) (y : J → ℝ) (T : I → J → ℝ) : ℝ :=
  ∑ i, x i * ∑ j, y j * T i j

/-- A row block of mass d and a balancing column of mass d.
The first equation asks for indifference only on used rows. -/
def Balances (x : I → ℝ) (y : J → ℝ) (T : I → J → ℝ)
    (d h : ℝ) (w : I → ℝ) : Prop :=
  (∀ i, x i ≠ 0 → (∑ j, y j * T i j) + d*w i = h) ∧
  (∑ i, x i * w i) = h

/-- The free column can compensate the individual rows if and only
if the fixed bilinear form vanishes. No support assumptions are needed. -/
theorem balance_iff (x : I → ℝ) (y : J → ℝ) (T : I → J → ℝ)
    {d : ℝ} (h : ℝ) (mass : ∑ i, x i = d) (pos : 0 < d) :
    (∃ w, Balances x y T d h w) ↔ form x y T = 0 := by
  have weighted (w : I → ℝ) (row : ∀ i, x i ≠ 0 → (∑ j, y j * T i j) + d*w i = h) :
      form x y T + d*(∑ i, x i * w i) = d*h := by
    calc
      _ = ∑ i, x i * h := by
        rw [form,Finset.mul_sum,← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : x i = 0
        · simp [hi]
        conv => rhs; rw [← row i hi]
        ring
      _ = d*h := by rw [← Finset.sum_mul,mass]
  constructor
  · rintro ⟨w,row,col⟩
    have g := weighted w row
    rw [col] at g
    exact add_right_cancel (g.trans (zero_add _).symm)
  · intro zero
    let w (i : I) := (h - ∑ j, y j * T i j) / d
    have row (i : I) (_ : x i ≠ 0) : (∑ j, y j * T i j) + d*w i = h := by
      dsimp [w]
      rw [mul_div_cancel₀ _ pos.ne']
      ring
    refine ⟨w,row,?_⟩
    have g := weighted w row
    rw [zero,zero_add] at g
    exact mul_left_cancel₀ pos.ne' g

/-- The filler belongs to the same column set J as the variable
slots. A single remaining row of mass r balances all columns, and
then ties itself if each fixed block has zero weighted sum. -/
theorem remaining_row {B : Type*} [Fintype B] (x : B → I → ℝ) (y : J → ℝ)
    (T : B → I → J → ℝ) {r : ℝ} (h : ℝ) (mass : ∑ j, y j = r) (pos : 0 < r)
    (zero : ∀ b, form (x b) y (T b) = 0) :
    ∃ w : J → ℝ, (∀ j, (∑ b, ∑ i, x b i * T b i j) + r*w j = h) ∧
                  (∑ j, y j * w j) = h := by
  let w (j : J) := (h - ∑ b, ∑ i, x b i * T b i j) / r
  have balance (j : J) : (∑ b, ∑ i, x b i * T b i j) + r*w j = h := by
    dsimp [w]
    rw [mul_div_cancel₀ _ pos.ne']
    ring
  have total : (∑ j, y j * ∑ b, ∑ i, x b i * T b i j) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro b _
    rw [Finset.sum_comm]
    simpa only [form, Finset.mul_sum, mul_left_comm] using zero b
  refine ⟨w,balance,?_⟩
  apply mul_left_cancel₀ pos.ne'
  calc
    _ = (∑ j, y j * h) - (∑ j, y j * ∑ b, ∑ i, x b i * T b i j) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv => rhs; lhs; rw [← balance j]
      ring
    _ = r*h := by rw [total,sub_zero,← Finset.sum_mul,mass]

end KFOL.Rounds.Geometry.Transfer
