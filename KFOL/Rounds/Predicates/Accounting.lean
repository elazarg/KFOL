module

public import KFOL.Rounds.Comparison.Signed

/-! # Accounting for deviations in a winner game

If a family of individual deviations guarantees a total of at least one
on every pure tuple, each guarantee is tight in equilibrium. A tuple with
a strict surplus is then outside the support of the product law.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison

universe u v
variable {I : Type u} {A : I → Type v}

theorem mass [Fintype I] (p : PMF I) : (∑ i, weights p i) = 1 :=
  (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights p)).2

theorem mem_of_weight_pos {p : PMF I} {i : I} (hp : 0 < weights p i) : i ∈ p.support := by
  rw [PMF.mem_support_iff]
  intro h
  simp [weights,h] at hp

theorem weight_pos {p : PMF I} {i : I} (hp : i ∈ p.support) : 0 < weights p i :=
  ENNReal.toReal_pos ((p.mem_support_iff _).mp hp) (p.apply_ne_top _)

theorem mean_sum [Fintype I] {X : Type*} [Fintype X] (μ : PMF X) (f : I → X → ℝ) :
    (expect μ fun x => ∑ i, f i x) = ∑ i, expect μ (f i) :=
  expect_sum μ f fun _ => payoffIntegrable_of_finite _ _

theorem mean_add [Fintype I] (μ : PMF I) (f g : I → ℝ) :
    (expect μ fun x => f x + g x) = expect μ f + expect μ g :=
  expect_add (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)

theorem mean_sub [Fintype I] (μ : PMF I) (f g : I → ℝ) :
    (expect μ fun x => f x - g x) = expect μ f - expect μ g :=
  expect_sub (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)

theorem mean_mul (μ : PMF I) (f : I → ℝ) (c : ℝ) :
    (expect μ fun x => f x * c) = expect μ f * c := by
  simp only [mul_comm _ c, expect_const_mul]

variable [Fintype I] (σ : Mix A)

theorem mean_coord (i : I) (f : A i → ℝ) :
    (expect (independentProduct σ) fun x => f (x i)) = expect (σ i) f := by
  exact (expect_map (fun x : (j : I) → A j => x i) (independentProduct σ) f).symm.trans
    (congrArg (fun law => expect law f) (independentProduct_map_eval σ i))

theorem mean_table (p : ((i : I) → A i) → PMF I) (i : I) :
    weights (outcome p σ) i = expect (independentProduct σ) fun x => weights (p x) i :=
  toReal_bind_apply _ _ _

variable [DecidableEq I]

theorem support_replace {x : (i : I) → A i} (hx : x ∈ (independentProduct σ).support)
    (i : I) {a : A i} (ha : a ∈ (σ i).support) :
    Function.update x i a ∈ (independentProduct σ).support := by
  apply (independentProduct_support_iff ..).mpr
  intro j
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    exact ha
  rw [Function.update_of_ne h]
  exact (independentProduct_support_iff ..).mp hx j

theorem pure_le {p : ((i : I) → A i) → PMF I}
    (hs : Stable (Function.Embedding.refl I) p σ) (i : I) (a : A i) :
    gain (Function.Embedding.refl I) p σ i a ≤ weights (outcome p σ) i := by
  rw [gain_eq]
  exact hs i _

variable [∀ i, Fintype (A i)]

theorem mean_product (f : ∀ i, A i → ℝ) :
    (expect (independentProduct σ) fun x => ∏ i, f i (x i)) = ∏ i, expect (σ i) (f i) := by
  simp only [expect_eq_sum, independentProduct_apply, ENNReal.toReal_prod,
    Fintype.prod_sum, Finset.prod_mul_distrib]

theorem pure_eq {p : ((i : I) → A i) → PMF I}
    (hs : Stable (Function.Embedding.refl I) p σ) (i : I) (a : A i) (ha : a ∈ (σ i).support) :
    gain (Function.Embedding.refl I) p σ i a = weights (outcome p σ) i :=
  expect_eq_const_of_le_on_support _ _ _ (payoffIntegrable_of_finite _ _)
    (fun b _ => pure_le σ hs i b) (expected_gain (Function.Embedding.refl I) p σ i) a ha

theorem tight (g : I → ((i : I) → A i) → ℝ) (q : PMF I)
    (hsum : ∀ x, 1 ≤ ∑ i, g i x)
    (hle : ∀ i, expect (independentProduct σ) (g i) ≤ weights q i) :
    (∀ i, expect (independentProduct σ) (g i) = weights q i) ∧
      ∀ x ∈ (independentProduct σ).support, (∑ i, g i x) = 1 := by
  let μ := independentProduct σ
  have he : (expect μ fun x => ∑ i, g i x) = 1 := by
    apply le_antisymm
    · rw [mean_sum, ← mass q]
      exact Finset.sum_le_sum fun i _ => hle i
    · exact (expect_constant μ 1).symm.le.trans
        (expect_mono (fun x _ => hsum x) (payoffIntegrable_of_finite _ _)
          (payoffIntegrable_of_finite _ _))
  constructor
  · intro i
    by_contra h
    have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hle j)
      ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hle i) h⟩
    rw [← mean_sum, mass, he] at hlt
    exact (lt_irrefl _ hlt).elim
  · intro x hx
    by_contra h
    have hlt := expect_lt_of_mem_support (μ := μ) (f := fun _ => 1)
      (g := fun y => ∑ i, g i y) (payoffIntegrable_of_finite _ _)
      (payoffIntegrable_of_finite _ _) (fun y _ => hsum y) x hx (lt_of_le_of_ne (hsum x) (Ne.symm h))
    rw [expect_constant,he] at hlt
    exact lt_irrefl _ hlt

end KFOL.Rounds.Game.Predicates
