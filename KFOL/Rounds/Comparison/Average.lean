module

public import KFOL.Rounds.Comparison.Three

/-! # Comparing lotteries on pairs of independent choices -/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Comparison
open GameTheory.Math.Probability

universe u
variable {X Y Z : Type u} {μ : PMF X} {ν : PMF Y}

theorem best_pure_iff (x : X) (f : X → ℝ) : Best (PMF.pure x) f ↔ ∀ b, f b ≤ f x := by
  simp [Best]

theorem best_map_iff (μ : PMF X) (a : X → Y) (f : Y → ℝ) :
    Best (μ.map a) f ↔ ∀ x ∈ μ.support, ∀ b, f b ≤ f (a x) := by
  simp [Best]

theorem eq_pure (μ : PMF X) (x : X) (h : ∀ a ∈ μ.support, a = x) : μ = PMF.pure x := by
  exact (PMF.map_id μ).symm.trans ((map_congr_on_support μ h).trans (PMF.map_const μ x))

theorem exists_map_inl {Y : Type*} [Nonempty X] (η : PMF (X ⊕ Y))
    (h : ∀ b, Sum.inr b ∉ η.support) : ∃ μ : PMF X, η = μ.map Sum.inl := by
  let f : X ⊕ Y → X := Sum.elim id (fun _ => Classical.arbitrary _)
  refine ⟨η.map f, ?_⟩
  rw [PMF.map_comp]
  refine (PMF.map_id η).symm.trans (map_congr_on_support η ?_)
  rintro (x | b) hb
  · rfl
  · exact (h b hb).elim

theorem avg_congr {f g : X → Y → ℝ} (h : ∀ x ∈ μ.support, ∀ y ∈ ν.support, f x y = g x y) :
    avg μ ν f = avg μ ν g :=
  expect_congr_on_support fun x hx => expect_congr_on_support (h x hx)

theorem avg_map (μ : PMF X) (ν : PMF Y) (a : Y → Z) (f : X → Z → ℝ) :
    avg μ (ν.map a) f = avg μ ν (fun x y => f x (a y)) := by
  simp only [avg, expect_map]
  rfl

theorem avg_left (μ : PMF X) (ν : PMF Y) (f : X → ℝ) :
    avg μ ν (fun x _ => f x) = expect μ f := by simp only [avg, expect_constant]

theorem avg_right (μ : PMF X) (ν : PMF Y) (f : Y → ℝ) :
    avg μ ν (fun _ y => f y) = expect ν f := expect_constant _ _

theorem avg_const (μ : PMF X) (ν : PMF Y) (c : ℝ) :
    avg μ ν (fun _ _ => c) = c := by rw [avg_left, expect_constant]

theorem avg_scale (μ : PMF X) (ν : PMF Y) (c : ℝ) (f : X → Y → ℝ) :
    avg μ ν (fun x y => c * f x y) = c * avg μ ν f := by simp only [avg, expect_const_mul]

variable [Fintype X] [Fintype Y]

theorem avg_add (μ : PMF X) (ν : PMF Y) (f g : X → Y → ℝ) :
    avg μ ν (fun x y => f x y + g x y) = avg μ ν f + avg μ ν g := by
  simp only [avg, expect_eq_sum, mul_add, Finset.sum_add_distrib]

theorem avg_sub (μ : PMF X) (ν : PMF Y) (f g : X → Y → ℝ) :
    avg μ ν (fun x y => f x y - g x y) = avg μ ν f - avg μ ν g := by
  simp only [avg, expect_eq_sum, mul_sub, Finset.sum_sub_distrib]

theorem avg_lt {f g : X → Y → ℝ}
    (hle : ∀ x y, f x y ≤ g x y)
    (y : Y) (hy : y ∈ ν.support) (hlt : ∀ x, f x y < g x y) :
    avg μ ν f < avg μ ν g := by
  obtain ⟨x,hx⟩ := μ.support_nonempty
  apply expect_lt_of_mem_support (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)
    _ x hx
  · exact expect_lt_of_mem_support (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)
      (fun z _ => hle x z) y hy (hlt x)
  · exact fun w _ => expect_mono (fun z _ => hle w z)
      (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)

end KFOL.Rounds.Game.Comparison
