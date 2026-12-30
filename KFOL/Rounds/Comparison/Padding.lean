module

public import KFOL.Rounds.Comparison.Contextual

/-! # Comparing systems with different witness dimensions

Extend both systems to a common list of variables before reading out the
coordinates. This matches the affine scales even if their hidden variables
have unrelated sizes. The dummy coordinates may take arbitrary cube values.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Comparison
open GameTheory.Languages.Bridges.FOSGToEFG
open Slot

universe u v
variable {V W E F : Type u} {R : Type v} {owner : Seat ↪ R}
variable [Fintype V] [Fintype W] [DecidableEq W]

namespace Quadratic
variable {W : Type v} [Fintype W] [DecidableEq W]

/-- Reindex coefficients, collecting all terms with the same new index. -/
def collect (i : V → W) (c : V → ℤ) (b : W) : ℤ :=
  ∑ a, if i a = b then c a else 0

theorem collect_sum (i : V → W) (c : V → ℤ) (z : W → ℝ) :
    ∑ b, (collect i c b : ℝ) * z b = ∑ a, c a * z (i a) := by
  simp only [collect, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

def rename (q : Quadratic V) (i : V → W) : Quadratic W where
  constant := q.constant
  linear := collect i q.linear
  product a b := collect i (fun x => collect i (q.product x) b) a

theorem eval_rename (q : Quadratic V) (i : V → W) (z : W → ℝ) :
    (q.rename i).eval z = q.eval (z ∘ i) := by
  unfold eval
  simp only [rename, collect_sum, Function.comp_apply, add_right_inj]
  rw [Finset.sum_comm]
  simp only [collect_sum]
  rw [Finset.sum_comm]
  simp only [collect_sum]

end Quadratic

theorem solution_rename (Q : E → Quadratic V) (i : V → W) (z : W → ℝ) :
    Solution (fun e => (Q e).rename i) z ↔ InCube z ∧ ∀ e, (Q e).eval (z ∘ i) = 0 := by
  simp only [Solution, Quadratic.eval_rename]

namespace Presentation

variable (P : Presentation owner V E) (i : V ↪ W)

def extend : Presentation owner W E where
  equations e := (P.equations e).rename i
  first := i P.first
  second := i P.second
  labels := P.labels.trans i
  disjoint r h := P.disjoint r (i.injective h)

omit [Fintype W] in
theorem extend_project (z : W → ℝ) : (P.extend i).project z = P.project (z ∘ i) := rfl

theorem extend_presented : (P.extend i).presented = P.presented := by
  ext a
  constructor
  · rintro ⟨z,hz,rfl⟩
    have h := (solution_rename P.equations i z).mp hz
    exact ⟨z ∘ i,⟨fun t => h.1 (i t),h.2⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    let y := Function.extend i z (fun _ => 0)
    have hi : y ∘ i = z := funext fun t => i.injective.extend_apply z (fun _ => 0) t
    have hc : InCube y := by
      intro b
      by_cases hb : b ∈ Set.range i
      · obtain ⟨a,rfl⟩ := hb
        change 0 ≤ (y ∘ i) a ∧ (y ∘ i) a ≤ 1
        rw [hi]
        exact hz.1 a
      · rw [show y b = 0 from Function.extend_apply' z (fun _ => 0) _ hb]
        exact ⟨le_rfl,zero_le_one⟩
    refine ⟨y,(solution_rename P.equations i y).mpr ⟨hc,by rw [hi]; exact hz.2⟩,?_⟩
    rw [extend_project,hi]

variable [DecidableEq V] [Fintype E] [Fintype F] [Fintype R] [DecidableEq R]
variable (D : Presentation owner W F)

/-- For arbitrary presentations, including empty projections, a pair
of one-round games realizes the same inclusion comparison. -/
theorem padded_implication (order : ExplicitOrder R) (o : R) :
    (∀ C : Context R, C.BooleanMenus →
      o ∈ possibleWinners ((C.fill (P.extend (Function.Embedding.inl (β := W))).game).sequentialValues order) →
      o ∈ possibleWinners ((C.fill (D.extend (Function.Embedding.inr (α := V))).game).sequentialValues order)) ↔
        P.presented ⊆ D.presented := by
  rw [implication, extend_presented, extend_presented]

theorem padded_equivalence (order : ExplicitOrder R) (o : R) :
    (∀ C : Context R, C.BooleanMenus →
      (o ∈ possibleWinners ((C.fill (P.extend (Function.Embedding.inl (β := W))).game).sequentialValues order) ↔
       o ∈ possibleWinners ((C.fill (D.extend (Function.Embedding.inr (α := V))).game).sequentialValues order))) ↔
        P.presented = D.presented := by
  rw [equivalence, extend_presented, extend_presented]

end Presentation

end KFOL.Rounds.Game.Comparison
