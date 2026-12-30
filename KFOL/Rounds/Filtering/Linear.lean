module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Module.Rat
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Keeping the strict signs of finitely many linear expressions

A rational-linear map to the rationals can preserve a prescribed
finite list of strict inequalities while fixing the rational numbers.
For a bimatrix game these inequalities will be the positive action
masses and the gaps between pure replies.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering
open Module Topology Filter

/-- Arbitrarily close pointwise approximations on a rational basis.
Only finitely many basis elements intervene at each argument. -/
private theorem approximate :
    ∃ L : ℕ → ℝ →ₗ[ℚ] ℚ, ∀ x, Tendsto (fun n => (L n x : ℝ)) atTop (𝓝 x) := by
  classical
  let b := Basis.ofVectorSpace ℚ ℝ
  choose f _ _ limit using fun i => Real.exists_seq_rat_strictMono_tendsto (b i)
  refine ⟨fun n => b.constr ℚ (fun i => f i n),fun x => ?_⟩
  have eq : ∑ i ∈ (b.repr x).support, ((b.repr x i : ℚ) : ℝ) * b i = x := by
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum,Rat.smul_def]
      using b.linearCombination_repr x
  have h := tendsto_finsetSum (b.repr x).support
    (fun i _ => (limit i).const_mul (((b.repr x) i : ℚ) : ℝ))
  rw [eq] at h
  simpa only [Basis.constr_apply,Finsupp.sum,smul_eq_mul,Rat.cast_sum,Rat.cast_mul] using h

/-- A projection preserving strict positivity on any prescribed finite set. -/
theorem rational_linear {S : Set ℝ} (finite : S.Finite) :
    ∃ L : ℝ →ₗ[ℚ] ℝ, L 1 = 1 ∧ (∀ x, ∃ q : ℚ, L x = (q : ℝ)) ∧
      ∀ x ∈ S, 0 < x → 0 < L x := by
  obtain ⟨f,lim⟩ := approximate
  have good : ∀ᶠ n in atTop, ∀ x ∈ insert 1 S, 0 < x → 0 < (f n x : ℝ) := by
    apply (eventually_all_finite (finite.insert _)).mpr
    intro x _
    by_cases h : 0 < x
    · exact ((lim x).eventually (lt_mem_nhds h)).mono (fun _ hn _ => hn)
    exact Eventually.of_forall fun _ hp => (h hp).elim
  obtain ⟨n,works⟩ := good.exists
  have pos := works 1 (Set.mem_insert _ _) zero_lt_one
  let L : ℝ →ₗ[ℚ] ℝ :=
    { toFun := fun x => (f n x : ℝ) / (f n 1 : ℝ)
      map_add' := by intro x y; rw [map_add,Rat.cast_add,add_div]
      map_smul' := by
        intro c x
        rw [map_smul,smul_eq_mul,Rat.cast_mul,RingHom.id_apply,Rat.smul_def,mul_div_assoc] }
  exact ⟨L, div_self pos.ne',fun x => ⟨f n x / f n 1,(Rat.cast_div _ _).symm⟩,
    fun x hx h => div_pos (works x (Set.mem_insert_of_mem _ hx) h) pos⟩

end KFOL.Rounds.Game.Filtering
