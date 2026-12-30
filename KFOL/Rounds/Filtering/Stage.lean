module

public import KFOL.Rounds.Filtering.Coordinates
public import KFOL.Rounds.Scalar.Security
public import KFOL.Rounds.Size.Mixing

/-! # All equilibrium laws of one coordination stage

Mismatches award the prize to a third player. Every equilibrium either
keeps one of the diagonal laws or adds their transformed coordinates.
The addition is always attainable, including when one input is the
mismatch law.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering
open GameTheory GameTheory.Math.Probability PairGate Scalar Size

private def rate (a b : ℝ) := b / (a + b)

private theorem unit_rate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ rate a b ∧ rate a b ≤ 1 :=
  ⟨div_nonneg hb.le (add_pos ha hb).le, (div_le_one (add_pos ha hb)).mpr (by linarith)⟩

private theorem equalize (x : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    eval x (rate a b) a 0 0 b = parallel a b := by
  unfold eval avg rate parallel
  field_simp
  ring

private theorem rates {x y a b c d : ℝ}
    (row : Best x (y*a) ((1-y)*b)) (col : Best y (x*c) ((1-x)*d))
    (old : (a = 0 ∧ c = 0) ∨ (0 < a ∧ 0 < c)) (hb : 0 < b) (hd : 0 < d) :
    (x = 1 ∧ y = 1) ∨ (x = 0 ∧ y = 0) ∨
      (0 < a ∧ 0 < c) ∧ x = rate c d ∧ y = rate a b := by
  have xy (hx : x = 0) : y = 0 := col.zero (by simpa [hx] using hd)
  have yx (hy : y = 0) : x = 0 := row.zero (by simpa [hy] using hb)
  by_cases hx : x = 0
  · exact .inr (.inl ⟨hx,xy hx⟩)
  have xp := lt_of_le_of_ne row.lo (Ne.symm hx)
  have yp := lt_of_le_of_ne col.lo (fun h => hx (yx h.symm))
  rcases old with ⟨rfl,rfl⟩ | ⟨ha,hc⟩
  · have hy := row.of_pos xp
    have hx := col.of_pos yp
    rw [mul_zero] at hy hx
    exact .inl ⟨le_antisymm row.hi (le_of_not_gt fun h =>
      (mul_pos (sub_pos.mpr h) hd).not_ge hx),
      le_antisymm col.hi (le_of_not_gt fun h =>
        (mul_pos (sub_pos.mpr h) hb).not_ge hy)⟩
  by_cases xu : x = 1
  · exact .inl ⟨xu,col.one (by simpa [xu] using hc)⟩
  have yu : y < 1 := lt_of_le_of_ne col.hi fun hy => xu (row.one (by simpa [hy] using ha))
  have xi : x < 1 := lt_of_le_of_ne row.hi xu
  have ei := le_antisymm (row.of_lt xi) (row.of_pos xp)
  have ej := le_antisymm (col.of_lt yu) (col.of_pos yp)
  refine .inr (.inr ⟨⟨ha,hc⟩,?_,?_⟩)
  · exact (eq_div_iff (add_pos hc hd).ne').mpr (by linarith)
  · exact (eq_div_iff (add_pos ha hb).ne').mpr (by linarith)

universe u
variable {R : Type u} {i j k : R} {p q w : PMF R}

private theorem transformed_sum (ik : i ≠ k) (jk : j ≠ k)
    (hp : Positive i j p) (hq : Positive i j q)
    (eq : ∀ a, weights w a =
      eval (rate (weights p j) (weights q j)) (rate (weights p i) (weights q i))
        (weights p a) (weights (PMF.pure k) a) (weights (PMF.pure k) a) (weights q a)) :
    Positive i j w ∧ transform i j k w = transform i j k p + transform i j k q := by
  have iz : weights (PMF.pure k) i = 0 := by simp [weights,ik]
  have jz : weights (PMF.pure k) j = 0 := by simp [weights,jk]
  have ei := eq i
  have ej := eq j
  rw [iz, equalize _ hp.1 hq.1] at ei
  rw [jz, eval_swap, equalize _ hp.2 hq.2] at ej
  refine ⟨⟨ei.symm ▸ parallel_pos _ _ hp.1 hq.1, ej.symm ▸ parallel_pos _ _ hp.2 hq.2⟩, ?_⟩
  funext a
  rw [Pi.add_apply, transform, ei, ej, eq]
  obtain ⟨pi,pj⟩ := hp
  obtain ⟨qi,qj⟩ := hq
  unfold transform eval avg parallel rate
  field_simp
  ring

variable [DecidableEq R] [Fintype R]

/-- An actual equilibrium of the binary stage, with law chosen separately
in the old branch. The two mismatches both award the prize to k. -/
def Outcome (ij : i ≠ j) (k : R) (p q w : PMF R) : Prop :=
  ∃ μ : Profile2 i j,
    IsNash (stageForm (binarySizes i j)
      (table i j ij p (PMF.pure k) (PMF.pure k) q)).mixed
      (euPreference (fun winner a => winnerPayoff id a winner)) μ ∧
    w = (independentProduct μ).bind (table i j ij p (PMF.pure k) (PMF.pure k) q)

/-- No extra laws occur beyond the two pure matches and coordinate addition. -/
theorem alternatives {ij : i ≠ j} (ik : i ≠ k) (jk : j ≠ k)
    (hp : Eligible i j k p) (hq : Positive i j q) (hw : Outcome ij k p q w) :
    w = p ∨ w = q ∨
      (Positive i j w ∧ transform i j k w = transform i j k p + transform i j k q) := by
  obtain ⟨μ,hn,rfl⟩ := hw
  obtain ⟨row,col⟩ := best_responses hn
  have iz : weights (PMF.pure k) i = 0 := by simp [weights,ik]
  have jz : weights (PMF.pure k) j = 0 := by simp [weights,jk]
  simp only [iz,jz,avg,mul_zero,add_zero,zero_add] at row col
  have old : (weights p i = 0 ∧ weights p j = 0) ∨ Positive i j p := by
    rcases hp with rfl|hp
    · exact .inl ⟨iz,jz⟩
    · exact .inr hp
  rcases rates row col old hq.1 hq.2 with ⟨x,y⟩ | ⟨x,y⟩ | ⟨pos,x,y⟩
  · left
    apply weights_injective
    funext a
    rw [coordinate,x,y]
    simp [eval,avg]
  · right; left
    apply weights_injective
    funext a
    rw [coordinate,x,y]
    simp [eval,avg]
  · right; right
    apply transformed_sum ik jk pos hq
    intro a
    rw [coordinate,x,y]

/-- Playing the first diagonal is always an equilibrium. -/
theorem first (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (p q : PMF R) :
    Outcome ij k p q p := by
  have iz : weights (PMF.pure k) i = 0 := by simp [weights,ik]
  have jz : weights (PMF.pure k) j = 0 := by simp [weights,jk]
  obtain ⟨hn,hw⟩ := PairGate.complete i j ij p (PMF.pure k) (PMF.pure k) q
    (iz.le.trans ENNReal.toReal_nonneg) (jz.le.trans ENNReal.toReal_nonneg)
  exact ⟨_,hn,hw.symm⟩

/-- Realize prescribed mixing probabilities on the actual binary menus.
Pure action optimality is expressed here against arbitrary mixtures, so
the construction also covers the second pure match. -/
private theorem implement (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (p q : PMF R)
    (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (row : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      eval z y (weights p i) 0 0 (weights q i) ≤ eval x y (weights p i) 0 0 (weights q i))
    (col : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      eval z x (weights p j) 0 0 (weights q j) ≤ eval y x (weights p j) 0 0 (weights q j)) :
    ∃ w, Outcome ij k p q w ∧ ∀ a, weights w a =
      eval x y (weights p a) (weights (PMF.pure k) a) (weights (PMF.pure k) a) (weights q a) := by
  let μ : Profile2 i j := Function.update
    (Function.update (stay i j) i (menuMixture i j i (.inl rfl) x hx.1 hx.2))
    j (menuMixture i j j (.inr rfl) y hy.1 hy.2)
  have ei : zeroProbability μ i = x := by
    simp only [μ,zeroProbability,Function.update_of_ne ij,Function.update_self,
      menuMixture,mix_map,PMF.pure_map,mix_apply_toReal]
    simp [zeroBit,oneAction]
  have ej : zeroProbability μ j = y := by
    simp only [μ,zeroProbability,Function.update_self,
      menuMixture,mix_map,PMF.pure_map,mix_apply_toReal]
    simp [zeroBit,oneAction]
  let f := table i j ij p (PMF.pure k) (PMF.pure k) q
  refine ⟨(independentProduct μ).bind f, ⟨μ, (Observed.stage_nash_iff _ _ _).mpr ?_, rfl⟩, ?_⟩
  · intro a ν
    let μ' : Profile2 i j := Function.update μ a ν
    change weights ((independentProduct μ').bind f) a ≤ weights ((independentProduct μ).bind f) a
    unfold f
    rw [coordinate,coordinate,ei,ej]
    have unchanged (b : R) (ba : b ≠ a) : zeroProbability μ' b = zeroProbability μ b := by
      simp only [zeroProbability,μ',Function.update_of_ne ba]
    by_cases ai : a = i
    · subst a
      have iz : weights (PMF.pure k) i = 0 := by simp [weights,ik]
      rw [unchanged j ij.symm, ej, iz]
      exact row _ ENNReal.toReal_nonneg (pmf_toReal_apply_le_one _ _)
    by_cases aj : a = j
    · subst a
      have jz : weights (PMF.pure k) j = 0 := by simp [weights,jk]
      rw [unchanged i ij, ei, jz, eval_swap, eval_swap x y]
      exact col _ ENNReal.toReal_nonneg (pmf_toReal_apply_le_one _ _)
    rw [unchanged i (Ne.symm ai), unchanged j (Ne.symm aj), ei, ej]
  · intro a
    unfold f
    rw [coordinate,ei,ej]

theorem second (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (p q : PMF R) :
    Outcome ij k p q q := by
  have optimal (a : R) (z : ℝ) (hz : 0 ≤ z) (_ : z ≤ 1) :
      eval z 0 (weights p a) 0 0 (weights q a) ≤
      eval 0 0 (weights p a) 0 0 (weights q a) := by
    simpa [eval,avg] using mul_le_of_le_one_left (show 0 ≤ weights q a from
      ENNReal.toReal_nonneg) (sub_le_self (1 : ℝ) hz)
  obtain ⟨w,hw,eq⟩ := implement ij ik jk p q 0 0 ⟨le_rfl,zero_le_one⟩
    ⟨le_rfl,zero_le_one⟩ (optimal i) (optimal j)
  have wq : w = q := by
    apply weights_injective
    funext a
    simpa [eval,avg] using eq a
  exact wq ▸ hw

/-- Each sum has an actual equilibrium witness. If the old law is the
mismatch outcome, the new pure match suffices. -/
theorem combine (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hp : Eligible i j k p) (hq : Positive i j q) :
    ∃ w, Outcome ij k p q w ∧ Positive i j w ∧
      transform i j k w = transform i j k p + transform i j k q := by
  rcases hp with rfl|hp
  · exact ⟨q,second ij ik jk _ _,hq,by simp⟩
  obtain ⟨w,hw,eq⟩ := implement ij ik jk p q
    (rate (weights p j) (weights q j)) (rate (weights p i) (weights q i))
    (unit_rate hp.2 hq.2) (unit_rate hp.1 hq.1)
    (fun z _ _ => by rw [equalize _ hp.1 hq.1, equalize _ hp.1 hq.1])
    (fun z _ _ => by rw [equalize _ hp.2 hq.2, equalize _ hp.2 hq.2])
  exact ⟨w,hw,transformed_sum ik jk hp hq eq⟩

end KFOL.Rounds.Game.Filtering
