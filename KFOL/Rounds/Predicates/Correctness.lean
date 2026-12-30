module

public import KFOL.Rounds.Predicates.Constraints

/-! # Correctness of the context constraints

The real variables range over unit cubes. The simplex equations turn
each strategy vector into a probability law. The continuation vectors
are actual selected child laws by induction on the tree.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates.Template
open GameTheory.Math.Probability Comparison

universe u
variable {R H : Type u} {s : R → ℕ}

namespace Block

def assignment (σ : Mix (Actions s)) (f : Moves s → PMF R) : Block s → ℝ
  | .inl ⟨i,a⟩ => weights (σ i) a
  | .inr (x,i) => weights (f x) i

private theorem weight_unit {X : Type*} (p : PMF X) (i : X) :
    0 ≤ weights p i ∧ weights p i ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using p.coe_le_one i)⟩

theorem assignment_cube (σ : Mix (Actions s)) (f : Moves s → PMF R) :
    Slot.InCube (assignment σ f) := by
  rintro (⟨i,a⟩ | ⟨x,i⟩)
  · exact weight_unit (σ i) a
  · exact weight_unit (f x) i

theorem strategy (w : Block s → ℝ) (hc : Slot.InCube w)
    (hs : ∀ i, ∑ b, mixed w i b = 1) :
    ∃ σ : Mix (Actions s), ∀ i b, weights (σ i) b = mixed w i b := by
  have hm (i : R) : mixed w i ∈ simplexWeights (Actions s i) :=
    mem_simplexWeights.mpr ⟨fun b => (hc (.inl ⟨i,b⟩)).1,hs i⟩
  exact ⟨fun i => PMF.ofSimplex (hm i),fun i b => congrFun (PMF.ofSimplex_toReal (hm i)) b⟩

variable [Fintype R] [DecidableEq R]

theorem actual_eq (σ : Mix (Actions s)) (f : Moves s → PMF R) (i : R) :
    actual (assignment σ f) i = weights (outcome f σ) i := by
  simp only [actual,chance,mixed,prize,assignment,weights,outcome,toReal_bind_apply,
    expect_eq_sum,independentProduct_apply,ENNReal.toReal_prod]

theorem deviation_eq (σ : Mix (Actions s)) (f : Moves s → PMF R) (i : R) (a : Actions s i) :
    deviation (assignment σ f) i a = gain (Function.Embedding.refl R) f σ i a := by
  simp only [deviation,chance,mixed,prize,assignment,weights,gain,atMove,
    expect_eq_sum,independentProduct_apply,ENNReal.toReal_prod,Function.Embedding.refl_apply]

theorem stable_iff (σ : Mix (Actions s)) (f : Moves s → PMF R) :
    Stable (Function.Embedding.refl R) f σ ↔
      ∀ i b, deviation (assignment σ f) i b ≤ actual (assignment σ f) i := by
  simp only [actual_eq,deviation_eq]
  constructor
  · exact fun h => pure_le σ h
  · intro h i τ
    rw [← mean_gain]
    exact (expect_mono (fun b _ => h i b)
      (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)).trans_eq
        (expect_constant τ _)

end Block

variable [Fintype R] [DecidableEq R]

theorem relation_iff (C : Template R H) (q : H → PMF R) (y : R → ℝ) :
    C.relation (Sum.elim (coordinates q) y) ↔ ∃ p ∈ C.selected q, weights p = y := by
  induction C generalizing y with
  | leaf r =>
    simp only [relation,selected,Set.mem_singleton_iff,exists_eq_left]
    have h (i : R) : weights (PMF.pure r) i = if i = r then 1 else 0 := by
      by_cases he : i = r <;> simp [he,weights,PMF.pure_apply]
    exact ⟨fun hy => funext fun i => (h i).trans (hy i).symm,fun he i =>
      (congrFun he i).symm.trans (h i)⟩
  | hole h =>
    simp only [relation,selected,Set.mem_singleton_iff,exists_eq_left]
    exact ⟨fun he => funext fun i => (he i).symm,fun he i => (congrFun he i).symm⟩
  | round s k ih =>
    rw [relation]
    constructor
    · rintro ⟨w,hcube,hm,hc,hpay,hd⟩
      obtain ⟨σ,hσ⟩ := Block.strategy w hcube hm
      have hchild (x : Moves s) : ∃ p ∈ (k x).selected q, weights p = Block.prize w x :=
        (ih x (Block.prize w x)).mp (hc x)
      choose f hf he using hchild
      have hw : Block.assignment σ f = w := by
        funext b
        rcases b with ⟨i,a⟩ | ⟨x,i⟩
        · exact hσ i a
        · exact congrFun (he x) i
      have hs : Stable (Function.Embedding.refl R) f σ := by
        rw [Block.stable_iff,hw]
        intro i a
        exact (hd i a).trans_eq (hpay i).symm
      refine ⟨outcome f σ,⟨f,hf,σ,hs,rfl⟩,?_⟩
      funext i
      rw [← Block.actual_eq,hw]
      exact hpay i
    · rintro ⟨_,⟨f,hf,σ,hs,rfl⟩,rfl⟩
      refine ⟨Block.assignment σ f,Block.assignment_cube σ f,
        fun i => mass (σ i),?_,Block.actual_eq σ f,?_⟩
      · intro x
        exact (ih x (weights (f x))).mpr ⟨_,hf x,rfl⟩
      · intro i b
        exact ((Block.stable_iff σ f).mp hs i b).trans_eq (Block.actual_eq σ f i)

end KFOL.Rounds.Game.Predicates.Template
