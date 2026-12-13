module

public import KFOL.Rounds.Observation
public import GameTheory.Math.Probability.Simplex
public import GameTheory.Math.Probability.Continuity
public import GameTheory.Math.Probability.Support

/-! # Compactness of actual disclosed-round equilibrium values

Use real coordinates only for the compact parameter space. The choice of
continuations includes tuples assigned probability zero by the mixed stage.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game
open GameTheory GameTheory.Math.Probability
open GameTheory.Languages.Bridges.FOSGToEFG

universe u v
variable {Role : Type u} [Fintype Role] [DecidableEq Role]

/-- Probability vector of an actual discrete law. -/
def weights {α : Type*} (p : PMF α) (i : α) : ℝ := (p i).toReal

theorem weights_injective {α : Type*} : Function.Injective (weights (α := α)) :=
  fun _ _ h => pmf_ext_toReal (congrFun h)

omit [DecidableEq Role] in
private theorem continuous_stage_mass {X : Type v} [TopologicalSpace X]
    (sizes : Role → ℕ)
    (p : X → ((i : Role) → Fin (sizes i+1)) → PMF Role)
    (μ : X → (i : Role) → PMF (Fin (sizes i+1)))
    (hp : ∀ a r, Continuous fun x => (p x a r).toReal)
    (hμ : ∀ i j, Continuous fun x => (μ x i j).toReal) (r : Role) :
    Continuous fun x => (((independentProduct (μ x)).bind (p x)) r).toReal := by
  classical
  apply continuous_pmf_bind_mass _ _ _ hp
  intro a
  simp only [independentProduct_apply, ENNReal.toReal_prod]
  exact continuous_finsetProd _ fun i _ => hμ i (a i)

/-- For compact continuation sets, the equilibrium correspondence of the
stage gives a compact set of output vectors. -/
theorem compact_roundOperator (sizes : Role → ℕ)
    (E : ((i : Role) → Fin (sizes i+1)) → Set (PMF Role))
    (compact : ∀ a, IsCompact (weights '' E a)) :
    IsCompact (weights '' roundOperator sizes E) := by
  let A := (i : Role) → Fin (sizes i+1)
  let C := (a : A) → ↥(weights '' E a)
  let M := (i : Role) → ↥(simplexWeights (Fin (sizes i+1)))
  let X := C × M
  let instC : ∀ a, CompactSpace ↥(weights '' E a) :=
    fun a => isCompact_iff_compactSpace.mp (compact a)
  let instM : ∀ i, CompactSpace ↥(simplexWeights (Fin (sizes i+1))) :=
    fun i => isCompact_iff_compactSpace.mp (isCompact_simplexWeights _)
  have hc : CompactSpace X := by unfold X C M; infer_instance
  let p (x : X) (a : A) := (x.1 a).property.choose
  have hp (x : X) (a : A) : p x a ∈ E a ∧ weights (p x a) = (x.1 a).val :=
    (x.1 a).property.choose_spec
  let μ (x : X) (i : Role) := PMF.ofSimplex (x.2 i).property
  have cp (a : A) (r : Role) : Continuous fun x : X => (p x a r).toReal := by
    change Continuous fun x : X => weights (p x a) r
    simp_rw [fun x => (hp x a).2]
    exact (continuous_apply r).comp (continuous_subtype_val.comp
      ((continuous_apply a).comp continuous_fst))
  have cm (i : Role) (j : Fin (sizes i+1)) :
      Continuous fun x : X => (μ x i j).toReal := by
    have eq (x : X) : (μ x i j).toReal = (x.2 i).val j :=
      congrFun (PMF.ofSimplex_toReal (x.2 i).property) j
    simp_rw [eq]
    exact (continuous_apply j).comp (continuous_subtype_val.comp
      ((continuous_apply i).comp continuous_snd))
  let value (x : X) := weights ((independentProduct (μ x)).bind (p x))
  have cv := continuous_stage_mass sizes p μ cp cm
  let stable := {x : X | ∀ i (ν : PMF (Fin (sizes i+1))),
    (((independentProduct (Function.update (μ x) i ν)).bind (p x)) i).toReal ≤ value x i}
  have closed : IsClosed stable := by
    unfold stable
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun ν => isClosed_le ?_ (cv i)
    refine continuous_stage_mass sizes p (fun x => Function.update (μ x) i ν) cp ?_ i
    intro j a
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      exact continuous_const
    · simp only [Function.update_of_ne hj]
      exact cm j a
  have image : weights '' roundOperator sizes E = value '' stable := by
    ext w
    constructor
    · rintro ⟨_, ⟨q, hq, σ, hn, rfl⟩, rfl⟩
      change (i : Role) → PMF (Fin (sizes i + 1)) at σ
      let x : X := (fun a => ⟨weights (q a), q a, hq a, rfl⟩,
        fun i => ⟨weights (σ i), PMF.toReal_mem_simplexWeights (σ i)⟩)
      have ep : p x = q := funext fun a => weights_injective (hp x a).2
      have em : μ x = σ := funext fun i => PMF.ofSimplex_toReal_weights (σ i)
      refine ⟨x, ?_, ?_⟩
      · change ∀ i (ν : PMF (Fin (sizes i+1))),
          (((independentProduct (Function.update (μ x) i ν)).bind (p x)) i).toReal ≤
          (((independentProduct (μ x)).bind (p x)) i).toReal
        rw [ep, em]
        exact (Observed.stage_nash_iff sizes q σ).mp hn
      · unfold value
        rw [ep, em]
        rfl
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨p x, fun a => (hp x a).1, μ x,
        (Observed.stage_nash_iff sizes (p x) (μ x)).mpr hx, rfl⟩, rfl⟩
  rw [image]
  exact closed.isCompact.image (continuous_pi cv)

/-- No assumed closedness or compactness of sequential equilibrium. -/
theorem compact_sequentialValues (G : Game Role) (order : ExplicitOrder Role) :
    IsCompact (weights '' G.sequentialValues order) := by
  induction G with
  | leaf r => rw [sequentialValues_leaf, Set.image_singleton]; exact isCompact_singleton
  | round sizes next ih =>
    rw [sequentialValues_round]
    exact compact_roundOperator sizes _ ih

/-- A missing equilibrium distribution can be detected by simultaneous
rational lower bounds on the shares of the players. -/
theorem separating_threshold_lt (G : Game Role) (order : ExplicitOrder Role)
    (p : PMF Role) (miss : p ∉ G.sequentialValues order) :
    ∃ t : Role → ℚ, (∀ i, 0 ≤ t i ∧ (t i : ℝ) ≤ weights p i ∧ t i < 1) ∧
      (∃ k, 0 < t k) ∧ ∀ q ∈ G.sequentialValues order, ∃ i, weights q i < (t i : ℝ) := by
  have hs : ∀ q ∈ weights '' G.sequentialValues order, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 := by
    rintro _ ⟨q, _, rfl⟩
    exact mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights q)
  have hm : weights p ∉ weights '' G.sequentialValues order := by
    rintro ⟨q, hq, e⟩
    exact miss (weights_injective e ▸ hq)
  obtain ⟨t, ht, hk, h⟩ := rational_threshold_lt (G.compact_sequentialValues order)
    ((G.sequentialValues_nonempty order).image weights) hs (fun _ => ENNReal.toReal_nonneg)
    (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights p)).2 hm
  exact ⟨t, ht, hk, fun q hq => h _ ⟨q, hq, rfl⟩⟩

theorem separating_threshold (G : Game Role) (order : ExplicitOrder Role)
    (p : PMF Role) (miss : p ∉ G.sequentialValues order) :
    ∃ t : Role → ℚ, (∀ i, 0 ≤ t i ∧ (t i : ℝ) ≤ weights p i) ∧
      (∃ k, 0 < t k) ∧ ∀ q ∈ G.sequentialValues order, ∃ i, weights q i < (t i : ℝ) := by
  obtain ⟨t, ht, hk, hm⟩ := separating_threshold_lt G order p miss
  exact ⟨t, fun i => ⟨(ht i).1, (ht i).2.1⟩, hk, hm⟩

end KFOL.Rounds.Game
