module

public import KFOL.Rounds.FullAbstraction

/-! # Testing exact membership of any rational winner law in one experiment

The usual relay relies on a strict gap at a helper. A point mass needs
a different two-bit round before the public decisions.
-/
@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.PairGate

open GameTheory GameTheory.Math.Probability Scalar
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

omit [DecidableEq R] in
private theorem rigid {p q : PMF R} (le : ∀ a, weights p a ≤ weights q a) : p = q := by
  apply weights_injective
  funext a
  apply le_antisymm (le a)
  by_contra! gt
  have h := Finset.sum_lt_sum (s := Finset.univ) (fun b _ => le b) ⟨a,Finset.mem_univ a,gt⟩
  have mass (r : PMF R) : ∑ b, weights r b = 1 :=
    (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights r)).2
  rw [mass,mass] at h
  exact lt_irrefl _ h

omit [DecidableEq R] in
private theorem sure {p : PMF R} {k : R} (one : 1 ≤ weights p k) : p = PMF.pure k := by
  classical
  symm
  apply rigid
  intro a
  by_cases ak : a = k
  · subst a; simpa [weights] using one
  simp [weights,ak,ENNReal.toReal_nonneg]

variable (order : ExplicitOrder R)

/-- Row k can leave for a sure win against column zero. When row k
leaves, column i strictly prefers one. Thus without a sure-win
continuation, column zero cannot be played at all. -/
private theorem no_vertex {i j k : R} (ki : k ≠ i) (kj : k ≠ j) (G : Game R)
    (miss : PMF.pure k ∉ G.sequentialValues order) (w : PMF R)
    (hw : w ∈ (gate k i G (.leaf k) (.leaf j) (.leaf i)).sequentialValues order) :
    weights w k = 0 := by
  obtain ⟨p,hp,μ,hn,rfl⟩ := (gate_values k i ki G (.leaf k) (.leaf j) (.leaf i)
    order _ _ _ (sequentialValues_leaf _ _) (sequentialValues_leaf _ _)
    (sequentialValues_leaf _ _) w).mp hw
  let f := table k i ki p (PMF.pure k) (PMF.pure j) (PMF.pure i)
  have eq (ν : Profile2 k i) (a : R) : (((independentProduct ν).bind f) a).toReal =
      eval (zeroProbability ν k) (zeroProbability ν i) (weights p a)
        (weights (PMF.pure k) a) (weights (PMF.pure j) a) (weights (PMF.pure i) a) :=
    coordinate k i ki p _ _ _ ν a
  have h := (Observed.stage_nash_iff _ f μ).mp hn
  have row := h k (PMF.pure (oneAction k i k (.inl rfl)))
  have col := h i (PMF.pure (oneAction k i i (.inr rfl)))
  simp only [eq,zeroProbability_update_one,zeroProbability_update_other k i k i ki.symm,
    zeroProbability_update_other k i i k ki] at row col
  have hz : zeroProbability μ i = 0 := by
    by_contra bad
    have hi : 0 < zeroProbability μ i := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm bad)
    have hk : 0 < zeroProbability μ k := by
      by_contra! z
      have e := le_antisymm z (show 0 ≤ zeroProbability μ k from ENNReal.toReal_nonneg)
      simp [e,eval,avg,weights,ki.symm] at col
      linarith
    have le := incentive hk hi (pmf_toReal_apply_le_one _ _)
      (by simp [weights,kj,ki] : weights (PMF.pure j) k ≤ weights (PMF.pure i) k) row
    have e : p = PMF.pure k := sure (by simpa [weights] using le)
    exact miss (e ▸ hp)
  rw [coordinate,hz]
  simp [eval,avg,weights,ki,kj]

theorem vertex (K : 3 ≤ Fintype.card R) (o k : R) :
    ∃ E : Game R → Game R, Experiment E ∧ ∀ G : Game R,
      o ∈ possibleWinners ((E G).sequentialValues order) ↔ PMF.pure k ∈ G.sequentialValues order := by
  obtain ⟨i,j,ij,ik,jk,_⟩ := helpers K k (PMF.pure k) 0 ENNReal.toReal_nonneg
  obtain ⟨V⟩ := realize order (pair j k (1/2)) (pair_pos j k (by norm_num) (by norm_num))
    (pair_sum j k _)
  have vj : weights V.law j = 1/2 := by rw [V.pays]; norm_num [pair,atom_ne jk]
  have vk : weights V.law k = 1/2 := by rw [V.pays]; norm_num [pair,atom_ne jk.symm]
  have vi : weights V.law i = 0 := by rw [V.pays]; simp [pair,atom_ne ij,atom_ne ik]
  let A := fun G : Game R => gate k i G (.leaf k) (.leaf j) (.leaf i)
  let F := fun G => publicChoice k (A G) V.game
  have ex : Experiment F := .extend k
    (.start k i ik.symm trivial trivial trivial) V.size
  obtain ⟨E,he,hit,fail⟩ := transfer order F ex j i k o ij.symm jk ik V.law
    (1/4) (by norm_num) (by norm_num) (by rw [vj]; norm_num) vi
  refine ⟨E,he,fun G => ⟨?_,?_⟩⟩
  · intro h
    by_contra bad
    apply fail G _ h
    apply forced_right order V.unique
    intro w hw
    rw [no_vertex order ik.symm jk.symm G bad w hw,vk]
    norm_num
  intro hp
  have hg : PMF.pure k ∈ (A G).sequentialValues order := by
    obtain ⟨hn,eq⟩ := complete k i ik.symm (PMF.pure k) (PMF.pure k) (PMF.pure j)
      (PMF.pure i) le_rfl (by simp [weights,ij,ik])
    exact (gate_values k i ik.symm G (.leaf k) (.leaf j) (.leaf i) order _ _ _
      (sequentialValues_leaf _ _) (sequentialValues_leaf _ _) (sequentialValues_leaf _ _) _).mpr
        ⟨_,hp,_,hn,eq.symm⟩
  apply hit G (PMF.pure k)
  · exact keep order hg (by rw [V.unique]; rfl) (pmf_toReal_apply_le_one _ _ |>.trans
      (by simp [weights]))
  · norm_num [weights,jk]


/-- The same one-hole test works on every unknown game for this point.
There is no promise that other laws of G have rational coordinates. -/
theorem exact_point (K : 3 ≤ Fintype.card R) (o : R)
    (p : PMF R) (t : R → ℚ) (law : ∀ a, weights p a = (t a : ℝ)) :
    ∃ E : Game R → Game R, Experiment E ∧ ∀ G : Game R,
      o ∈ possibleWinners ((E G).sequentialValues order) ↔ p ∈ G.sequentialValues order := by
  have pos (a : R) : 0 ≤ t a := by
    exact_mod_cast (show (0:ℝ) ≤ t a by rw [← law a]; exact ENNReal.toReal_nonneg)
  have tot : ∑ a, t a = 1 := by
    have m : ∑ a, weights p a = 1 :=
      (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights p)).2
    simp_rw [law] at m
    exact_mod_cast m
  have some : ∃ k, 0 < t k := by
    by_contra! bad
    have z (a : R) := le_antisymm (bad a) (pos a)
    simp [z] at tot
  obtain ⟨k,hk⟩ := some
  by_cases full : 1 ≤ t k
  · have e : p = PMF.pure k := sure (by rw [law]; exact_mod_cast full)
    rw [e]
    exact vertex order K o k
  obtain ⟨i,j,ij,ik,jk,low⟩ := helpers K k p _ (law k).ge
  obtain ⟨T,size,high,off⟩ := construct order t pos tot.le i j k ij ik jk (by linarith)
  let u := 3*(1-t k)/4
  have hu : 0 < u := by unfold u; linarith
  have ub : u < 1-t k := by unfold u; linarith
  obtain ⟨E,hE,yes,no⟩ := transfer order T.run size i j k o ij ik jk T.v u hu
    (by linarith) (by rw [high]; exact_mod_cast ub) off
  refine ⟨E,hE,fun G => ⟨?_,?_⟩⟩
  · intro won
    by_contra miss
    apply no G _ won
    apply T.reject
    intro q hq
    by_contra! good
    have e : p = q := rigid (fun a => (law a).trans_le (good a))
    exact miss (e.symm ▸ hq)
  intro hp
  refine yes G p (T.accept hp (fun a => (law a).ge)) (low.trans ?_)
  unfold u
  push_cast
  linarith [show (t k : ℝ) < 1 by exact_mod_cast (lt_of_not_ge full)]

end KFOL.Rounds.Game.PairGate
