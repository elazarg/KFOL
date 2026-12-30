module

public import KFOL.Rounds.Filtering.Linear
public import KFOL.Rounds.Filtering.TwoLaws
public import KFOL.Rounds.Comparison.Response

/-! # Rational equilibria with the same support in bimatrix rounds

In a rational table with two active players, every pure reply is
evaluated by a rational linear form in the other player's strategy.
Apply one linear map to all action masses, preserving strict positivity
of the masses and of the strict gaps between replies.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering.Vertices
open GameTheory GameTheory.Math.Probability

universe u
variable {R : Type u} [Fintype R] [DecidableEq R] {s : R → ℕ}
variable {i j : R} {p : Cell s → PMF R} {μ ν : Plan s}

omit [DecidableEq R] in
private theorem rational_play (rat : ∀ c, RationalLaw (p c))
    (profile : ∀ x, RationalLaw (μ x)) : RationalLaw (play p μ) := by
  classical
  choose f hf using fun c x => rat c x
  choose g hg using fun x a => profile x a
  intro x
  refine ⟨∑ c : Cell s, (∏ i, g i (c i)) * f c x,?_⟩
  simp only [weights,play,toReal_bind_apply,expect_eq_sum,independentProduct_apply,
    ENNReal.toReal_prod,Rat.cast_sum,Rat.cast_mul,Rat.cast_prod]
  apply Finset.sum_congr rfl
  intro c _
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => hg i (c i)) (hf c x)

private theorem mass (pair : Pair s i j) (μ : Plan s) (a : Fin (s i+1)) (c : Cell s) :
    (independentProduct (Function.update μ i (PMF.pure a)) c).toReal =
      if c i = a then (μ j (c j)).toReal else 0 := by
  let τ := Function.update μ i (PMF.pure a)
  have h : (∏ x ∈ ({i,j} : Finset R), τ x (c x)) = independentProduct τ c := by
    rw [independentProduct_apply]
    refine Finset.prod_subset (Finset.subset_univ _) ?_
    intro x _ hx
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    have one : Subsingleton (Fin (s x+1)) := by
      rw [pair.2 x hx.1 hx.2]
      exact ⟨fun b d => Fin.ext (by omega)⟩
    rw [eq_pure_of_subsingleton (τ x) (c x),PMF.pure_apply_self]
  change (independentProduct τ c).toReal = _
  rw [← h]
  by_cases e : c i = a <;> simp [τ,pair.1,pair.1.symm,PMF.pure_apply,e]

private def payoff (p : Cell s → PMF R) (μ : Plan s) (i : R) (a : Fin (s i+1)) :=
  Comparison.gain (Function.Embedding.refl R) p μ i a

private theorem linear_payoff (pair : Pair s i j) (rat : ∀ c, RationalLaw (p c))
    (L : ℝ →ₗ[ℚ] ℝ) (eq : ∀ x a, weights (ν x) a = L (weights (μ x) a))
    (a : Fin (s i+1)) : payoff p ν i a = L (payoff p μ i a) := by
  simp only [payoff,Comparison.gain_eq,Comparison.outcome,Function.Embedding.refl_apply,
    weights,toReal_bind_apply,expect_eq_sum,map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [mass pair,mass pair]
  obtain ⟨q,hq⟩ := rat c i
  change (p c i).toReal = (q : ℝ) at hq
  split
  · rw [hq,mul_comm,mul_comm _ (q : ℝ),← Rat.smul_def,← Rat.smul_def,map_smul]
    exact congrArg (q • ·) (eq j (c j))
  simp

private theorem support_test (p : Cell s → PMF R) (μ : Plan s) :
    Best p μ ↔ ∀ i a, a ∈ (μ i).support → ∀ b, payoff p μ i b ≤ payoff p μ i a :=
  Comparison.stable_iff_best (Function.Embedding.refl R) p μ

/-- A rational law with the support of the given action distribution. -/
private theorem replace_one {X : Type*} [Fintype X] (m : PMF X)
    (L : ℝ →ₗ[ℚ] ℝ) (unit : L 1 = 1)
    (pos : ∀ a, 0 < weights m a → 0 < L (weights m a)) :
    ∃ n : PMF X, (∀ a, weights n a = L (weights m a)) ∧ n.support = m.support := by
  have simplex : (fun a => L (weights m a)) ∈ simplexWeights X := by
    apply mem_simplexWeights.mpr
    constructor
    · intro a
      rcases (show 0 ≤ weights m a from ENNReal.toReal_nonneg).eq_or_lt with e | lt
      · rw [← e,map_zero]
      exact (pos a lt).le
    rw [← map_sum,show ∑ a, weights m a = 1 from
      (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights m)).2,unit]
  let n := PMF.ofSimplex simplex
  have eq : ∀ a, weights n a = L (weights m a) := congrFun (PMF.ofSimplex_toReal simplex)
  refine ⟨n,eq,?_⟩
  ext a
  rw [PMF.mem_support_iff,PMF.mem_support_iff]
  constructor
  · intro h he
    have hn := ENNReal.toReal_pos h (n.apply_ne_top a)
    change 0 < weights n a at hn
    rw [eq,weights,he,ENNReal.toReal_zero,map_zero] at hn
    exact lt_irrefl _ hn
  intro h he
  have hn := pos a (ENNReal.toReal_pos h (m.apply_ne_top a))
  rw [← eq,weights,he,ENNReal.toReal_zero] at hn
  exact lt_irrefl _ hn

theorem rational_table (pair : Pair s i j) (rat : ∀ c, RationalLaw (p c))
    (best : Best p μ) :
    ∃ ν : Plan s, Best p ν ∧ RationalLaw (play p ν) ∧
      (play p ν).support = (play p μ).support := by
  let massList (t : (x : R) × Fin (s x+1)) := weights (μ t.1) t.2
  let gap (t : (x : R) × Fin (s x+1) × Fin (s x+1)) :=
    payoff p μ t.1 t.2.1 - payoff p μ t.1 t.2.2
  obtain ⟨L,unit,rational,positive⟩ :=
    rational_linear ((Set.finite_range massList).union (Set.finite_range gap))
  choose ν eq supp using fun x =>
    replace_one (μ x) L unit (fun a => positive _ (.inl ⟨⟨x,a⟩,rfl⟩))
  have legal : Best p ν := by
    rw [support_test] at best ⊢
    intro x a ha b
    rw [supp] at ha
    by_cases same : a = b
    · rw [same]
    have move : ∃ y, Pair s x y := by
      by_cases xi : x = i
      · exact ⟨j,xi ▸ pair⟩
      by_cases xj : x = j
      · exact ⟨i,xj ▸ pair.symm⟩
      exfalso
      apply same
      apply Fin.ext
      have := pair.2 x xi xj
      have := a.isLt
      have := b.isLt
      omega
    obtain ⟨y,xy⟩ := move
    rw [linear_payoff xy rat L eq,linear_payoff xy rat L eq]
    rcases (best x a ha b).eq_or_lt with e | h
    · exact (congrArg L e).le
    have pos := positive _ (.inr ⟨⟨x,a,b⟩,rfl⟩) (sub_pos.mpr h)
    change 0 < L (payoff p μ x a - payoff p μ x b) at pos
    rw [map_sub] at pos
    exact (sub_pos.mp pos).le
  refine ⟨ν,legal,rational_play rat (fun x a => (eq x a).symm ▸ rational _),?_⟩
  ext r
  simp only [play,PMF.mem_support_bind_iff,independentProduct_support_iff,supp]

end KFOL.Rounds.Game.Filtering.Vertices
