module

public import KFOL.Rounds.Size.Lottery

/-! # A one-copy round pushing a law towards a vertex

Both mismatches pay the column player w, the bottom right pays row i.
Even when the selected law gives i zero, every equilibrium gives i zero.
With positive mass at i, strict mixing determines the whole output.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory GameTheory.Math.Probability PairGate Scalar
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

def squeeze (i w : R) (G : Game R) := gate i w G (.leaf w) (.leaf w) (.leaf i)

structure Squeezed (i w : R) (p v : PMF R) : Prop where
  row : weights v i = weights p i / (1+weights p i)
  off : ∀ x, x ≠ i → x ≠ w → weights v x ≤ weights p x
  col : 0 < weights p i → weights v w = 1/(1+(1-weights p w))
  other : 0 < weights p i → ∀ x, x ≠ i → x ≠ w →
    weights v x = weights p x / ((1+(1-weights p w))*(1+weights p i))

namespace Squeezed

private theorem row_pay {a b r s : ℝ} (ha : 0 ≤ a)
    (h : a+b ≤ 1)
    (row : Best r (avg s a 0) (avg s 0 1))
    (col : Best s (avg r b 1) (avg r 1 0)) :
    eval r s a 0 0 1 = a/(1+a) ∧
      (0 < a → r = 1/(1+(1-b)) ∧ s = 1/(1+a)) := by
  by_cases pos : 0 < a
  · obtain ⟨_,_,_,_,e,g⟩ := strict_cycle row col pos zero_lt_one
      (by linarith) zero_lt_one
    have es : s = 1/(1+a) := by
      apply (eq_div_iff (by linarith : 1+a ≠ 0)).mpr
      unfold avg at e
      linarith
    have er : r = 1/(1+(1-b)) := by
      apply (eq_div_iff (by linarith : 1+(1-b) ≠ 0)).mpr
      unfold avg at g
      linarith
    refine ⟨?_,fun _ => ⟨er,es⟩⟩
    unfold eval
    rw [← e,es]
    unfold avg
    ring
  have az : a = 0 := by linarith
  have es : s = 1 := by
    apply le_antisymm col.hi
    by_contra! lt
    have rz := row.zero (by unfold avg; rw [az]; linarith)
    exact lt.ne (col.one (by simp [avg,rz]))
  simp [eval,avg,az,es]

variable {i w : R} {p v : PMF R} {order : ExplicitOrder R}

theorem sum_le (iw : i ≠ w) (p : PMF R) : weights p i + weights p w ≤ 1 := by
  have le := (Finset.sum_le_sum_of_subset_of_nonneg (f := weights p)
    (Finset.subset_univ ({i,w} : Finset R)) (fun _ _ _ => ENNReal.toReal_nonneg)).trans
      (Lottery.total p).le
  simpa [iw] using le

private theorem profile (iw : i ≠ w) (p : PMF R) (μ : Profile2 i w)
    (hn : IsNash (stageForm (binarySizes i w)
      (table i w iw p (PMF.pure w) (PMF.pure w) (PMF.pure i))).mixed
      (euPreference (fun winner a => winnerPayoff id a winner)) μ) :
    Squeezed i w p ((independentProduct μ).bind
      (table i w iw p (PMF.pure w) (PMF.pure w) (PMF.pure i))) := by
  obtain ⟨row,col⟩ := best_responses hn
  have ii : weights (PMF.pure i) i = 1 := by simp [weights]
  have ww : weights (PMF.pure w) w = 1 := by simp [weights]
  have wi : weights (PMF.pure w) i = 0 := by simp [weights,iw]
  have iw' : weights (PMF.pure i) w = 0 := by simp [weights,iw.symm]
  rw [ii,wi] at row
  rw [ww,iw'] at col
  obtain ⟨pay,rates⟩ := row_pay (a := weights p i) (b := weights p w)
    ENNReal.toReal_nonneg
    (sum_le iw p) row col
  refine ⟨?_,?_,?_,?_⟩
  · rw [coordinate,ii,wi,pay]
  · intro x xi xw
    rw [coordinate]
    have h : weights (PMF.pure w) x = 0 := by simp [weights,xw]
    have g : weights (PMF.pure i) x = 0 := by simp [weights,xi]
    simp only [h,g,eval,avg,mul_zero,add_zero]
    exact (mul_le_of_le_one_left (mul_nonneg col.lo ENNReal.toReal_nonneg) row.hi).trans
      (mul_le_of_le_one_left ENNReal.toReal_nonneg col.hi)
  · intro pos
    obtain ⟨r,_⟩ := rates pos
    rw [coordinate,ww,iw',eval_swap,r]
    have den : 0 < 1+(1-weights p w) := by linarith [sum_le iw p]
    unfold eval avg
    field_simp
    ring
  · intro pos x xi xw
    obtain ⟨r,s⟩ := rates pos
    rw [coordinate,r,s]
    have h : weights (PMF.pure w) x = 0 := by simp [weights,xw]
    have g : weights (PMF.pure i) x = 0 := by simp [weights,xi]
    rw [h,g]
    unfold eval avg
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

/-- Any selected continuation law admits a root equilibrium. -/
theorem forward {G : Game R} (iw : i ≠ w) (hp : p ∈ G.sequentialValues order) :
    ∃ v ∈ (squeeze i w G).sequentialValues order, Squeezed i w p v := by
  obtain ⟨μ,hn⟩ := Observed.stage_exists_nash (binarySizes i w)
    (table i w iw p (PMF.pure w) (PMF.pure w) (PMF.pure i))
  refine ⟨_,?_,profile iw p μ hn⟩
  exact (gate_values i w iw G _ _ _ order _ _ _ (sequentialValues_leaf w order)
    (sequentialValues_leaf w order) (sequentialValues_leaf i order) _).mpr ⟨p,hp,μ,hn,rfl⟩

theorem backward {G : Game R} (iw : i ≠ w)
    (hv : v ∈ (squeeze i w G).sequentialValues order) :
    ∃ p ∈ G.sequentialValues order, Squeezed i w p v := by
  obtain ⟨q,hq,μ,hn,rfl⟩ := (gate_values i w iw G _ _ _ order _ _ _
    (sequentialValues_leaf w order) (sequentialValues_leaf w order)
    (sequentialValues_leaf i order) v).mp hv
  exact ⟨q,hq,profile iw q μ hn⟩

end Squeezed
end KFOL.Rounds.Game.Size
