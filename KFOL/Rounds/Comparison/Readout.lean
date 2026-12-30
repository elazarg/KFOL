module

public import KFOL.Rounds.Comparison.Allocation

/-! # The full law of a successful test

Every visible coordinate has a fixed affine scale. The judge receives the
remaining mass, so the displayed coordinates determine the full law.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Comparison
open GameTheory.Math.Probability Seat Slot

universe u v
variable {V E : Type u} {R : Type v} {owner : Seat ↪ R}

/-- The exceptional law splits the prize equally between the column
player and the judge. -/
def Exceptional (owner : Seat ↪ R) (q : PMF R) : Prop :=
  weights q (owner row) = 0 ∧ weights q (owner col) = 1 / 2 ∧
    ∀ r : Outside owner, weights q r.val = 0

variable [Fintype V]

/-- For successful tests the two active coordinates vary around different
offsets. Each passive coordinate is directly proportional to its variable. -/
def Readout (v w : V) (labels : Outside owner ↪ V) (z : V → ℝ) (q : PMF R) : Prop :=
  weights q (owner row) = (1 / 2 + z v / scale V) / 8 ∧
  weights q (owner col) = (2 + z w / scale V) / 8 ∧
  ∀ r : Outside owner, weights q r.val = (z (labels r) / scale V) / 2

def target (Q : E → Quadratic V) (v w : V) (labels : Outside owner ↪ V) : Set (PMF R) :=
  {q | Exceptional owner q ∨ ∃ z, Solution Q z ∧ Readout v w labels z q}

theorem avg_atom [DecidableEq V] (μ ν : PMF (Slot V)) (a b : Slot V) :
    (avg μ ν fun x y => if x = a ∧ y = b then 1 else 0) = weights μ a * weights ν b := by
  simp only [avg, expect_eq_sum, weights]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

variable [Fintype R]

theorem coordinate_ext {q p : PMF R}
    (hx : weights q (owner row) = weights p (owner row))
    (hy : weights q (owner col) = weights p (owner col))
    (hz : ∀ r : Outside owner, weights q r.val = weights p r.val) : q = p := by
  classical
  have same (r : R) (hr : r ≠ owner judge) : weights q r = weights p r := by
    by_cases h : r ∈ Set.range owner
    · obtain ⟨i,rfl⟩ := h
      cases i with
      | row => exact hx
      | col => exact hy
      | judge => exact (hr rfl).elim
    exact hz ⟨r,h⟩
  have mass (p : PMF R) : (∑ r, weights p r) = 1 :=
    (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights p)).2
  apply weights_injective
  funext r
  by_cases h : r = owner judge
  · subst r
    have hs := (mass q).trans (mass p).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (owner judge)),
      ← Finset.add_sum_erase _ (weights p) (Finset.mem_univ (owner judge))] at hs
    have he : ∑ i ∈ Finset.univ.erase (owner judge), weights q i =
        ∑ i ∈ Finset.univ.erase (owner judge), weights p i :=
      Finset.sum_congr rfl (fun i hi => same i (Finset.mem_erase.mp hi).1)
    exact add_right_cancel (he ▸ hs)
  exact same r h

theorem Exceptional.unique {q p : PMF R} (hq : Exceptional owner q) (hp : Exceptional owner p) :
    q = p := coordinate_ext (hq.1.trans hp.1.symm) (hq.2.1.trans hp.2.1.symm)
      (fun r => (hq.2.2 r).trans (hp.2.2 r).symm)

theorem Readout.unique {v w : V} {labels : Outside owner ↪ V} {z : V → ℝ} {q p : PMF R}
    (hq : Readout v w labels z q) (hp : Readout v w labels z p) : q = p :=
  coordinate_ext (hq.1.trans hp.1.symm) (hq.2.1.trans hp.2.1.symm)
    (fun r => (hq.2.2 r).trans (hp.2.2 r).symm)

variable [DecidableEq R] [DecidableEq V]
variable {M : ℕ} {Q : E → Quadratic V} {v w : V} {labels : Outside owner ↪ V}
variable (S : Scheme owner (8 * M) (rowShare v) (colShare w) (perturb Q M) (gift labels))
include S

theorem Scheme.exceptional : Exceptional owner (S.fallback.pay owner) := by
  exact ⟨S.fallback.pay_row owner,S.fallback.pay_col owner,
    fun r => S.fallback.pay_outside owner _ r.property⟩

theorem Scheme.readout {μ ν : PMF (Slot V)} {z : V → ℝ}
    (hμ : weights μ = code z) (hν : weights ν = code z) :
    Readout v w labels z (reading S.table μ ν) := by
  unfold Readout
  refine ⟨?_,?_,fun r => ?_⟩
  · simp only [weights_reading, S.signed.row_base, avg_right, expect_row, hν, pos, Slot.code]
    ring
  · simp only [weights_reading, S.signed.col_base, avg_left, expect_col, hμ, pos, Slot.code]
    ring
  · simp only [weights_reading, S.passive _ _ _ r.property, gift_iff, avg_atom, hμ, hν, pos, Slot.code]
    ring

variable [NeZero M] [Nonempty V]

theorem Scheme.image :
    insert (S.fallback.pay owner) {q | ∃ μ ν,
      Feasible (colShare w) (perturb Q M) (1 / 4) μ ν ∧ q = reading S.table μ ν} =
      target Q v w labels := by
  ext q
  constructor
  · rintro (rfl | ⟨μ,ν,hf,rfl⟩)
    · exact Or.inl S.exceptional
    obtain ⟨z,hz,hμ,hν⟩ := (feasible_iff ..).mp hf
    exact Or.inr ⟨z,hz,S.readout hμ hν⟩
  · rintro (hb | ⟨z,hz,hr⟩)
    · exact Or.inl (hb.unique S.exceptional)
    obtain ⟨μ,hμ⟩ := code_law hz.1
    exact Or.inr ⟨μ,μ,(feasible_iff ..).mpr ⟨z,hz,hμ,hμ⟩,hr.unique (S.readout hμ hμ)⟩

end KFOL.Rounds.Game.Comparison
