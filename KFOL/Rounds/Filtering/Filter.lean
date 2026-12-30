module

public import KFOL.Rounds.Filtering.Formula

/-! # Filtering out mixed coordination outcomes

When every ticket pays each deciding player above half a common cap,
a single public alternative separates the tickets from all other laws.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering
open GameTheory.Math.Probability PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

universe u v
variable {R : Type u} {I : Type v} {i j k : R} {M : ℝ}
variable {p : I → PMF R} {S : Finset I} {A : Set (PMF R)}

/-- A parallel sum of at least two positive shares bounded by M
is at most M/2. -/
theorem parallelShare_le_half (hM : 0 < M) (a : R)
    (pos : ∀ t, 0 < weights (p t) a) (cap : ∀ t, weights (p t) a ≤ M)
    {T : Finset I} (two : 2 ≤ T.card) : parallelShare p T a ≤ M/2 := by
  have bound : 2 * M⁻¹ ≤ ∑ t ∈ T, (weights (p t) a)⁻¹ := by
    calc
      _ ≤ (T.card : ℝ) * M⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast two) (inv_nonneg.mpr hM.le)
      _ = ∑ _t ∈ T, M⁻¹ := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun t _ => inv_anti₀ (pos t) (cap t))
  have lower : 0 < 2 * M⁻¹ := by positivity
  exact (inv_anti₀ lower bound).trans_eq (by field_simp)

/-- All outcomes except the selected tickets pay both players at most
half the cap. This includes the mismatch leaf for the empty subset. -/
theorem Represents.ticket_or_low (spec : Represents i j k p S A)
    (ik : i ≠ k) (jk : j ≠ k) (hM : 0 < M)
    (pos : ∀ t, Positive i j (p t)) (caps : ∀ t, Precision.Capped i j M (p t))
    {w : PMF R} (hw : w ∈ A) :
    (∃ t ∈ S, w = p t) ∨ Precision.Capped i j (M/2) w := by
  obtain ⟨ok,T,sub,eq⟩ := spec.sound w hw
  obtain ⟨wi,wj⟩ := parallel_shares ik jk pos ok eq
  by_cases two : 2 ≤ T.card
  · right
    unfold Precision.Capped
    rw [wi,wj]
    exact ⟨parallelShare_le_half hM i (fun t => (pos t).1) (fun t => (caps t).1) two,
      parallelShare_le_half hM j (fun t => (pos t).2) (fun t => (caps t).2) two⟩
  rcases T.eq_empty_or_nonempty with rfl | ne
  · right
    unfold Precision.Capped
    rw [wi,wj]
    simpa [parallelShare] using (show 0 ≤ M/2 from by positivity)
  have one : T.card = 1 := by have := ne.card_pos; omega
  obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp one
  exact .inl ⟨t,Finset.singleton_subset_iff.mp sub,
    transform_injective ik jk ok (.inr (pos t)) (by simpa [vector] using eq)⟩

variable [DecidableEq R]

theorem small_choice (a : R) {G H : Game R} (hg : small G) (hh : small H) :
    small (publicChoice a G H) := by
  refine ⟨fun x => by dsimp; split <;> omega, ⟨a,a,fun x ne _ => by simp [ne]⟩, ?_⟩
  intro x
  dsimp
  split <;> assumption

variable [Fintype R] (order : ExplicitOrder R)

/-- Exact outcome set after the public filter. Strict comparisons exclude
even mixtures with the fallback law. -/
theorem filtered (ik : i ≠ k) (jk : j ≠ k) (hM : 0 < M)
    (pos : ∀ t, Positive i j (p t)) (caps : ∀ t, Precision.Capped i j M (p t))
    {G B : Game R} {b : PMF R}
    (spec : Represents i j k p S (G.sequentialValues order))
    (fallback : B.sequentialValues order = {b})
    (above : M/2 < weights b i) (below : ∀ t, weights b i < weights (p t) i) :
    (publicChoice i G B).sequentialValues order = insert b (p '' (S : Set I)) := by
  have fb : b ∈ B.sequentialValues order := by rw [fallback]; rfl
  ext w
  constructor
  · intro hw
    obtain ⟨q,hq,b',hb',α,h0,h1,left,right,eq⟩ :=
      (sequentialValues_publicChoice_iff i G B order w).mp hw
    rw [fallback,Set.mem_singleton_iff] at hb'
    subst b'
    rcases spec.ticket_or_low ik jk hM pos caps hq with ⟨t,ht,rfl⟩ | low
    · have one : α = 1 := le_antisymm h1 (le_of_not_gt fun h => (below t).not_ge (right h))
      subst α
      exact .inr ⟨t,ht,(eq.trans (mix_one _ _)).symm⟩
    · have zero : α = 0 := le_antisymm
        (le_of_not_gt fun h => above.not_ge ((left h).trans low.1)) h0
      subst α
      exact .inl (eq.trans (mix_zero _ _))
  · rintro (rfl | ⟨t,ht,rfl⟩)
    · apply PairGate.right order (spec.mismatch ik jk) fb
      have iz : weights (PMF.pure k) i = 0 := by simp [weights,ik]
      rw [iz]
      exact ENNReal.toReal_nonneg
    · exact keep order (spec.ticket ik jk ht (pos t)) fb (below t).le

end KFOL.Rounds.Game.Filtering
