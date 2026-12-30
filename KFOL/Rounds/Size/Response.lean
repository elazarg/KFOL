module

public import KFOL.Rounds.Size.Mixing
public import KFOL.Rounds.Scalar.Security

/-! # Implementing any pair of mutual best replies on a binary stage -/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory GameTheory.Math.Probability PairGate Scalar

namespace Best

theorem stable {x y a b : ℝ} (h : Best x a b) (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    avg y a b ≤ avg x a b := by
  have p := mul_le_mul_of_nonneg_left h.first h0
  have q := mul_le_mul_of_nonneg_left h.second (sub_nonneg.mpr h1)
  unfold avg at p q ⊢
  linarith

theorem tied {x a b : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (e : a = b) : Best x a b := by
  subst b
  have eq : avg x a a = a := by unfold avg; ring
  exact ⟨h0,h1,eq.ge,eq.ge⟩

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

theorem equilibrium {i j : R} (ij : i ≠ j) (q l t b : PMF R) {x y : ℝ}
    (row : Best x (avg y (weights q i) (weights t i)) (avg y (weights l i) (weights b i)))
    (col : Best y (avg x (weights q j) (weights l j)) (avg x (weights t j) (weights b j))) :
    ∃ μ : Profile2 i j, zeroProbability μ i = x ∧ zeroProbability μ j = y ∧
      IsNash (stageForm (binarySizes i j) (table i j ij q l t b)).mixed
        (euPreference (fun winner a => winnerPayoff id a winner)) μ := by
  let r := menuMixture i j i (Or.inl rfl) x row.lo row.hi
  let s := menuMixture i j j (Or.inr rfl) y col.lo col.hi
  let v : Profile2 i j := Function.update (stay i j) i r
  let μ : Profile2 i j := Function.update v j s
  have eqi : zeroProbability μ i = x :=
    (zeroProbability_update_other i j j i ij v s).trans
      (zeroProbability_update_mixture i j i (Or.inl rfl) x row.lo row.hi (stay i j))
  have eqj : zeroProbability μ j = y :=
    zeroProbability_update_mixture i j j (Or.inr rfl) y col.lo col.hi v
  refine ⟨μ,eqi,eqj,(Observed.stage_nash_iff _ _ _).mpr ?_⟩
  intro a ν
  let w : Profile2 i j := Function.update μ a ν
  change weights ((independentProduct w).bind (table i j ij q l t b)) a ≤
    weights ((independentProduct μ).bind (table i j ij q l t b)) a
  rw [coordinate,coordinate,eqi,eqj]
  have same (k : R) (ka : k ≠ a) : zeroProbability w k = zeroProbability μ k :=
    zeroProbability_update_other i j a k ka μ ν
  have lo (k : R) : 0 ≤ zeroProbability w k := ENNReal.toReal_nonneg
  have hi (k : R) : zeroProbability w k ≤ 1 := pmf_toReal_apply_le_one _ _
  by_cases ai : a = i
  · subst a
    rw [same j ij.symm,eqj]
    exact row.stable (lo _) (hi _)
  by_cases aj : a = j
  · subst a
    rw [same i ij,eqi,eval_swap,eval_swap x y]
    exact col.stable (lo _) (hi _)
  rw [same i (Ne.symm ai),same j (Ne.symm aj),eqi,eqj]

end Best
end KFOL.Rounds.Game.Size
