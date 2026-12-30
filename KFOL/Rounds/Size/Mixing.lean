module

public import KFOL.Rounds.PairGate

/-! # Strict two-by-two cycles force indifference

The hypotheses are pure deviation inequalities obtained from the actual
mixed stage. The same argument works for the scalar and preliminary games.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory GameTheory.Math.Probability PairGate Scalar

/-- The incumbent mixture does at least as well as either pure action. -/
structure Best (x a b : ℝ) : Prop where
  lo : 0 ≤ x
  hi : x ≤ 1
  first : a ≤ avg x a b
  second : b ≤ avg x a b

namespace Best
variable {x a b : ℝ}

theorem of_pos (h : Best x a b) (hp : 0 < x) : b ≤ a := by
  by_contra! h'
  have t := h.second
  unfold avg at t
  linarith [mul_pos hp (sub_pos.mpr h')]

theorem of_lt (h : Best x a b) (hp : x < 1) : a ≤ b := by
  by_contra! h'
  have t := h.first
  unfold avg at t
  linarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr h')]

theorem one (h : Best x a b) (gt : b < a) : x = 1 :=
  le_antisymm h.hi (le_of_not_gt fun lt => gt.not_ge (h.of_lt lt))

theorem zero (h : Best x a b) (lt : a < b) : x = 0 :=
  le_antisymm (le_of_not_gt fun gt => lt.not_ge (h.of_pos gt)) h.lo

end Best

theorem strict_cycle {x y a b c d e f g h : ℝ}
    (row : Best x (avg y a b) (avg y c d))
    (col : Best y (avg x e f) (avg x g h))
    (ac : c < a) (bd : b < d) (eg : e < g) (fh : h < f) :
    0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
      avg y a b = avg y c d ∧ avg x e f = avg x g h := by
  have x0 (hy : y = 0) := row.zero (by simpa [avg,hy] using bd)
  have x1 (hy : y = 1) := row.one (by simpa [avg,hy] using ac)
  have y0 (hx : x = 1) := col.zero (by simpa [avg,hx] using eg)
  have y1 (hx : x = 0) := col.one (by simpa [avg,hx] using fh)
  have xp : 0 < x := lt_of_le_of_ne row.lo (fun hx =>
    zero_ne_one (hx.trans (x1 (y1 hx.symm))))
  have xu : x < 1 := lt_of_le_of_ne row.hi (fun hx => xp.ne (x0 (y0 hx)).symm)
  have yp : 0 < y := lt_of_le_of_ne col.lo (fun hy => xp.ne (x0 hy.symm).symm)
  have yu : y < 1 := lt_of_le_of_ne col.hi (fun hy => xu.ne (x1 hy))
  exact ⟨xp,xu,yp,yu,le_antisymm (row.of_lt xu) (row.of_pos xp),
    le_antisymm (col.of_lt yu) (col.of_pos yp)⟩

universe u
variable {R : Type u} [DecidableEq R] [Fintype R]

theorem best_responses {i j : R} {ij : i ≠ j} {q l r b : PMF R} {μ : Profile2 i j}
    (nash : IsNash (stageForm (binarySizes i j) (table i j ij q l r b)).mixed
      (euPreference (fun winner a => winnerPayoff id a winner)) μ) :
    Best (zeroProbability μ i)
      (avg (zeroProbability μ j) (weights q i) (weights r i))
      (avg (zeroProbability μ j) (weights l i) (weights b i)) ∧
    Best (zeroProbability μ j)
      (avg (zeroProbability μ i) (weights q j) (weights l j))
      (avg (zeroProbability μ i) (weights r j) (weights b j)) := by
  have h := (Observed.stage_nash_iff _ _ μ).mp nash
  have r0 := h i (PMF.pure 0)
  have r1 := h i (PMF.pure (oneAction i j i (Or.inl rfl)))
  have c0 := h j (PMF.pure 0)
  have c1 := h j (PMF.pure (oneAction i j j (Or.inr rfl)))
  have eq (ν : Profile2 i j) (w : R) :
      (((independentProduct ν).bind (table i j ij q l r b)) w).toReal =
        eval (zeroProbability ν i) (zeroProbability ν j)
          (weights q w) (weights l w) (weights r w) (weights b w) :=
    coordinate i j ij q l r b ν w
  simp only [eq, zeroProbability_update_zero, zeroProbability_update_one,
    zeroProbability_update_other i j i j ij.symm,
    zeroProbability_update_other i j j i ij] at r0 r1 c0 c1
  rw [eval_swap,eval_swap _ _ (weights q j) (weights l j) (weights r j)] at c0 c1
  simp only [eval,avg,zero_mul,sub_zero,one_mul,zero_add,sub_self,add_zero] at r0 r1 c0 c1
  exact ⟨⟨ENNReal.toReal_nonneg,pmf_toReal_apply_le_one _ _,r0,r1⟩,
    ⟨ENNReal.toReal_nonneg,pmf_toReal_apply_le_one _ _,c0,c1⟩⟩

end KFOL.Rounds.Game.Size
