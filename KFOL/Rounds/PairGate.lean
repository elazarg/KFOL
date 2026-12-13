module

public import KFOL.Rounds.CompactValues
public import KFOL.Rounds.Scalar.Diagonal

/-! # Two-player simultaneous tests on an actual stage

The first action of each active player means stay. The four cells have
continuation laws q (both stay), l (row leaves), r (column leaves) and b
(both leave). All coordinate tests apply to the same law q.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.PairGate
open GameTheory GameTheory.Math.Probability Scalar

universe u
variable {Role : Type u}

def avg (x a b : ℝ) := x * a + (1-x) * b

def eval (x y q l r b : ℝ) := avg x (avg y q r) (avg y l b)

theorem eval_swap (x y q l r b : ℝ) : eval x y q l r b = eval y x q r l b := by
  unfold eval avg
  ring

private theorem avg_le {x a b t : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ha : a ≤ t) (hb : b ≤ t) : avg x a b ≤ t := by
  unfold avg
  nlinarith [mul_le_mul_of_nonneg_left ha hx, mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hx')]

private theorem avg_lt {x a b t : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ha : a < t) (hb : b < t) : avg x a b < t :=
  lt_of_le_of_lt (avg_le hx hx' (le_max_left _ _) (le_max_right _ _)) (max_lt ha hb)

/-- If an output share exceeds all exit shares, both players sometimes stay. -/
theorem reach {x y q l r b t : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hl : l < t) (hr : r < t) (hb : b < t)
    (h : t ≤ eval x y q l r b) : 0 < x ∧ 0 < y := by
  have hlb := avg_lt hy hy' hl hb
  constructor
  · by_contra! h0
    rw [le_antisymm h0 hx] at h
    simp [eval,avg] at h
    exact hlb.not_ge h
  · by_contra! h0
    rw [le_antisymm h0 hy] at h
    simp [eval,avg] at h
    exact (avg_lt hx hx' hr hb).not_ge h

/-- Tied exits are harmless when the hole has positive weight. -/
theorem recover {x y q l r b t : ℝ} (hx : 0 < x) (hx' : x ≤ 1)
    (hy : 0 < y) (hy' : y ≤ 1) (hl : l ≤ t) (hr : r ≤ t) (hb : b ≤ t)
    (h : t ≤ eval x y q l r b) : t ≤ q := by
  have step {z a c : ℝ} (hz : 0 < z) (hz' : z ≤ 1) (hc : c ≤ t)
      (he : t ≤ avg z a c) : t ≤ a := by
    unfold avg at he
    by_contra! bad
    nlinarith [mul_lt_mul_of_pos_left bad hz, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hz')]
  exact step hy hy' hr (step hx hx' (avg_le hy.le hy' hl hb) h)

/-- A profitable sure exit rules out any positive play of the hole. -/
theorem incentive {x y q l r b : ℝ} (hx : 0 < x) (hy : 0 < y) (hy' : y ≤ 1)
    (hr : r ≤ b) (dev : eval 0 y q l r b ≤ eval x y q l r b) : l ≤ q := by
  have good : avg y l b ≤ avg y q r := by
    simp only [eval, avg, zero_mul, sub_zero, one_mul, zero_add] at dev
    unfold avg
    by_contra! bad
    nlinarith [mul_lt_mul_of_pos_left bad hx]
  unfold avg at good
  by_contra! bad
  nlinarith [mul_lt_mul_of_pos_left bad hy, mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hy')]

def cells (q l r b : PMF Role) (bits : Fin 2 → Bool) : PMF Role :=
  if bits 0 then if bits 1 then q else r else if bits 1 then l else b

private theorem mass (q l r b : PMF Role) (laws : Fin 2 → PMF Bool) (w : Role) :
    weights ((independentProduct laws).bind (cells q l r b)) w =
      eval (laws 0 true).toReal (laws 1 true).toReal
        (weights q w) (weights l w) (weights r w) (weights b w) := by
  unfold weights
  rw [PMF.bind_apply, ENNReal.tsum_toReal_eq (fun a =>
    ENNReal.mul_ne_top ((independentProduct laws).apply_ne_top a)
      ((cells q l r b a).apply_ne_top w)), ← (finTwoArrowEquiv Bool).symm.tsum_eq]
  simp only [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool,
    independentProduct_apply, Fin.prod_univ_two, finTwoArrowEquiv_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, cells, Bool.false_eq_true, ite_false,
    ite_true, ENNReal.toReal_mul, bit_false_toReal, eval, avg]
  ring

variable [DecidableEq Role] [Fintype Role]

abbrev Profile2 (i j : Role) := (a : Role) → PMF (Fin (binarySizes i j a+1))

def table (i j : Role) (hne : i ≠ j) (q l r b : PMF Role)
    (a : (w : Role) → Fin (binarySizes i j w + 1)) :=
  cells q l r b (twoBits i j hne a)

theorem coordinate (i j : Role) (hne : i ≠ j) (q l r b : PMF Role)
    (μ : Profile2 i j) (w : Role) :
    weights ((independentProduct μ).bind (table i j hne q l r b)) w =
      eval (zeroProbability μ i) (zeroProbability μ j)
        (weights q w) (weights l w) (weights r w) (weights b w) := by
  have h := mass q l r b (fun a => (μ (twoRoles i j hne a)).map zeroBit) w
  rw [← independentProduct_twoBits i j hne, PMF.bind_map] at h
  exact h

/-- At any mixed Nash equilibrium of this stage, reaching the acceptance
threshold for k implies that the all-stay law pays both exit thresholds.
Every other weak test on the output can be pulled back to the same law. -/
theorem sound (i j : Role) (hne : i ≠ j) (q l r b : PMF Role) (μ : Profile2 i j)
    (nash : IsNash (stageForm (binarySizes i j) (table i j hne q l r b)).mixed
      (euPreference (fun winner a => winnerPayoff id a winner)) μ)
    (hi : weights r i ≤ weights b i) (hj : weights l j ≤ weights b j)
    (k : Role) (t : ℝ) (hl : weights l k < t) (hr : weights r k < t) (hb : weights b k < t)
    (pass : t ≤ weights ((independentProduct μ).bind (table i j hne q l r b)) k) :
    weights l i ≤ weights q i ∧ weights r j ≤ weights q j ∧
      ∀ a u, weights l a ≤ u → weights r a ≤ u → weights b a ≤ u →
        u ≤ weights ((independentProduct μ).bind (table i j hne q l r b)) a →
        u ≤ weights q a := by
  have h := (Observed.stage_nash_iff _ _ μ).mp nash
  have row := h i (PMF.pure (oneAction i j i (Or.inl rfl)))
  have col := h j (PMF.pure (oneAction i j j (Or.inr rfl)))
  let f := table i j hne q l r b
  have eq (ν : Profile2 i j) (w : Role) :
      (((independentProduct ν).bind f) w).toReal = eval (zeroProbability ν i)
        (zeroProbability ν j) (weights q w) (weights l w) (weights r w) (weights b w) :=
    coordinate i j hne q l r b ν w
  unfold f at eq
  simp only [eq, zeroProbability_update_one, zeroProbability_update_other i j i j hne.symm,
    zeroProbability_update_other i j j i hne] at row col
  have hx : 0 ≤ zeroProbability μ i := ENNReal.toReal_nonneg
  have hy : 0 ≤ zeroProbability μ j := ENNReal.toReal_nonneg
  have hx' : zeroProbability μ i ≤ 1 := pmf_toReal_apply_le_one _ _
  have hy' : zeroProbability μ j ≤ 1 := pmf_toReal_apply_le_one _ _
  rw [coordinate] at pass
  obtain ⟨px, py⟩ := reach hx hx' hy hy' hl hr hb pass
  rw [eval_swap, eval_swap _ _ (weights q j) (weights l j) (weights r j)] at col
  refine ⟨incentive px py hy' hi row, incentive py px hx' hj col, ?_⟩
  intro a u leL leR leB hv
  rw [coordinate] at hv
  exact recover px hx' py hy' leL leR leB hv


def stay (i j : Role) : Profile2 i j := fun _ => PMF.pure 0

omit [Fintype Role] in
theorem stays (i j a : Role) : zeroProbability (stay i j) a = 1 := by
  simp [zeroProbability, stay, PMF.pure_map, zeroBit]

theorem complete (i j : Role) (hne : i ≠ j) (q l r b : PMF Role)
    (hi : weights l i ≤ weights q i) (hj : weights r j ≤ weights q j) :
    IsNash (stageForm (binarySizes i j) (table i j hne q l r b)).mixed
      (euPreference (fun winner a => winnerPayoff id a winner)) (stay i j) ∧
      (independentProduct (stay i j)).bind (table i j hne q l r b) = q := by
  have played : (independentProduct (stay i j)).bind (table i j hne q l r b) = q := by
    apply weights_injective
    funext a
    rw [coordinate, stays, stays]
    simp [eval,avg]
  refine ⟨(Observed.stage_nash_iff _ _ _).mpr ?_, played⟩
  intro w ν
  let μ : Profile2 i j := Function.update (stay i j) w ν
  change weights ((independentProduct μ).bind (table i j hne q l r b)) w ≤
    weights ((independentProduct (stay i j)).bind (table i j hne q l r b)) w
  rw [played, coordinate]
  have untouched (a : Role) (ha : a ≠ w) : zeroProbability μ a = 1 := by
    simp only [zeroProbability, μ, Function.update_of_ne ha]
    exact stays i j a
  have bound (a : Role) : zeroProbability μ a ≤ 1 := pmf_toReal_apply_le_one _ _
  by_cases hw : w = i
  · subst w
    rw [untouched j hne.symm]
    simp only [eval,avg,one_mul,sub_self,zero_mul,add_zero]
    exact avg_le ENNReal.toReal_nonneg (bound i) le_rfl hi
  by_cases hw' : w = j
  · subst w
    rw [untouched i hne]
    simp only [eval,avg,one_mul,sub_self,zero_mul,add_zero]
    exact avg_le ENNReal.toReal_nonneg (bound j) le_rfl hj
  rw [untouched i (Ne.symm hw), untouched j (Ne.symm hw')]
  simp [eval, avg]

/-- A syntactic two-bit round with the hole only at the all-zero tuple. -/
def gate (i j : Role) (G L R B : Game Role) : Game Role :=
  .round (binarySizes i j) fun a =>
    if (a i).val = 0 then if (a j).val = 0 then G else R
    else if (a j).val = 0 then L else B

open GameTheory.Languages.Bridges.FOSGToEFG

/-- The law at the only all-stay tuple can be chosen independently of
the three closed exits, including when that tuple is off the path. -/
theorem gate_values (i j : Role) (hne : i ≠ j) (G L R B : Game Role)
    (order : ExplicitOrder Role) (l r b : PMF Role)
    (hL : L.sequentialValues order = {l}) (hR : R.sequentialValues order = {r})
    (hB : B.sequentialValues order = {b}) (v : PMF Role) :
    v ∈ (gate i j G L R B).sequentialValues order ↔
      ∃ q ∈ G.sequentialValues order, ∃ μ : Profile2 i j,
        IsNash (stageForm (binarySizes i j) (table i j hne q l r b)).mixed
          (euPreference (fun winner a => winnerPayoff id a winner)) μ ∧
        v = (independentProduct μ).bind (table i j hne q l r b) := by
  unfold gate
  rw [sequentialValues_round_iff]
  constructor
  · rintro ⟨p, hp, μ, hn, hv⟩
    let z : (a : Role) → Fin (binarySizes i j a+1) := fun _ => 0
    have ep : p = table i j hne (p z) l r b := by
      funext a
      have ha := hp a
      by_cases h : (a i).val = 0 <;> by_cases h' : (a j).val = 0
      · have az : a = z := by
          funext w
          apply Fin.ext
          change (a w).val = 0
          by_cases hw : w = i
          · exact hw ▸ h
          by_cases hw' : w = j
          · exact hw' ▸ h'
          have bound := (a w).isLt
          simp [binarySizes, hw, hw'] at bound
          exact congrArg Fin.val bound
        simp [table, cells, twoBits, twoRoles, zeroBit, az, z]
      all_goals
        simp [h, h', hL, hR, hB] at ha
        simpa [table, cells, twoBits, twoRoles, zeroBit, h, h'] using ha
    refine ⟨p z, by simpa [z] using hp z, μ, ?_, ?_⟩
    · exact ep ▸ hn
    · change v = (independentProduct μ).bind p at hv
      exact hv.trans (congrArg (independentProduct μ).bind ep)
  · rintro ⟨q, hq, μ, hn, rfl⟩
    refine ⟨table i j hne q l r b, ?_, μ, hn, rfl⟩
    intro a
    by_cases h : (a i).val = 0 <;> by_cases h' : (a j).val = 0 <;>
      simp [table, cells, twoBits, twoRoles, zeroBit, h, h', hL, hR, hB, hq]

end KFOL.Rounds.Game.PairGate
