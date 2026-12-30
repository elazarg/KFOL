module

public import KFOL.Rounds.Size.Response
public import KFOL.Rounds.Size.Tiny

/-! # The mixed law of the closed side game

Swap columns to put the variable lottery in the top-left cell. Then
both mismatches pay w. The two pure equilibria pay row at least a,
while the mixed law pays row strictly less.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size.Anti
open GameTheory GameTheory.Math.Probability PairGate Scalar

def first (a : ℝ) := a/(1+8*a)
def second (b : ℝ) := 3*b/(3+4*b)
def offer (y : ℝ) := 3*y/(3-4*y)

theorem first_bounds {a : ℝ} (ha : 0 < a) : 0 < first a ∧ first a < a := by
  have d : 0 < 1+8*a := by linarith
  exact ⟨div_pos ha d,(div_lt_iff₀ d).mpr (by nlinarith)⟩

theorem offer_bounds {y : ℝ} (hy : 0 < y) (le : y < 3/8) :
    0 < offer y ∧ offer y < 3/4 := by
  have d : 0 < 3-4*y := by linarith
  exact ⟨div_pos (by linarith) d,(div_lt_iff₀ d).mpr (by linarith)⟩

theorem inverse {y : ℝ} (hy : y < 3/8) : second (offer y) = y := by
  have d : 0 < 3-4*y := by linarith
  have e : offer y*(3-4*y) = 3*y := div_mul_cancel₀ _ d.ne'
  have v : 0 < 3 + 4*offer y := by
    apply pos_of_mul_pos_left _ d.le
    linarith
  exact (div_eq_iff v.ne').mpr (by linarith)

theorem offer_mono {x y : ℝ} (xy : x ≤ y) (hi : y < 3/8) : offer x ≤ offer y := by
  apply (div_le_div_iff₀ (by linarith : 0 < 3-4*x) (by linarith : 0 < 3-4*y)).mpr
  linarith

theorem second_mono {x y : ℝ} (lo : 0 < x) (xy : x ≤ y) : second x ≤ second y := by
  apply (div_le_div_iff₀ (by linarith : 0 < 3+4*x) (by linarith : 0 < 3+4*y)).mpr
  linarith

private theorem both_tied {a b r s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (e : avg s (1/8) 0 = avg s 0 a)
    (g : avg r b 0 = avg r 0 (3/4)) :
    eval r s (1/8) 0 0 a = first a ∧ eval r s b 0 0 (3/4) = second b := by
  have row : avg s (1/8) 0 = first a := by
    apply (eq_div_iff (by linarith : 1+8*a ≠ 0)).mpr
    unfold avg at e ⊢
    linarith
  have col : avg r 0 (3/4) = second b := by
    apply (eq_div_iff (by linarith : 3+4*b ≠ 0)).mpr
    unfold avg at g ⊢
    linarith
  rw [eval_swap r s b 0 0 (3/4)]
  unfold eval
  rw [← e,g,row,col]
  unfold avg
  constructor <;> ring

private theorem classify {a b r s : ℝ} (ha : 0 < a) (le : a ≤ 1/8) (hb : 0 < b)
    (row : Best r (avg s (1/8) 0) (avg s 0 a))
    (col : Best s (avg r b 0) (avg r 0 (3/4))) :
    a ≤ eval r s (1/8) 0 0 a ∨
      avg s (1/8) 0 = avg s 0 a ∧ avg r b 0 = avg r 0 (3/4) := by
  rcases row.lo.eq_or_lt with rz | rp
  · have eq := col.zero (by rw [← rz]; norm_num [avg])
    left
    simp [← rz,eq,eval,avg]
  rcases row.hi.eq_or_lt with ro | ru
  · have eq := col.one (by simpa [ro,avg] using hb)
    left
    simpa [ro,eq,eval,avg] using le
  have e := le_antisymm (row.of_lt ru) (row.of_pos rp)
  have sp : 0 < s := lt_of_le_of_ne col.lo (fun h => by simp [← h,avg] at e; exact ha.ne e)
  have su : s < 1 := lt_of_le_of_ne col.hi (fun h => by norm_num [h,avg] at e)
  exact .inr ⟨e,le_antisymm (col.of_lt su) (col.of_pos sp)⟩

private theorem tie {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ r s : ℝ, (0 ≤ r ∧ r ≤ 1) ∧ (0 ≤ s ∧ s ≤ 1) ∧
      avg s (1/8) 0 = avg s 0 a ∧ avg r b 0 = avg r 0 (3/4) := by
  have d : 0 < 1+8*a := by linarith
  have e : 0 < 3+4*b := by linarith
  let r := 3/(3+4*b)
  let s := 8*a/(1+8*a)
  have hr : r*(3+4*b) = 3 := div_mul_cancel₀ _ e.ne'
  have hs : s*(1+8*a) = 8*a := div_mul_cancel₀ _ d.ne'
  refine ⟨r,s,⟨div_nonneg (by norm_num) e.le,(div_le_one e).mpr (by linarith)⟩,
    ⟨div_nonneg (by linarith) d.le,(div_le_one d).mpr (by linarith)⟩,?_⟩
  unfold avg
  constructor <;> linarith

universe u
variable {R : Type u} [Fintype R] [DecidableEq R] {i j w : R} {a b : ℝ} {q p : PMF R}

private theorem pay (ij : i ≠ j) (iw : i ≠ w) (jw : j ≠ w)
    (top : Pays q i j w (1/8) b (1-1/8-b))
    (bottom : Pays p i j w a (3/4) (1-a-3/4))
    (μ : Profile2 i j)
    (e : avg (zeroProbability μ j) (1/8) 0 = avg (zeroProbability μ j) 0 a)
    (g : avg (zeroProbability μ i) b 0 = avg (zeroProbability μ i) 0 (3/4))
    (ha : 0 < a) (hb : 0 < b) :
    Pays ((independentProduct μ).bind (table i j ij q (PMF.pure w) (PMF.pure w) p))
      i j w (first a) (second b) (1-first a-second b) := by
  let v := (independentProduct μ).bind (table i j ij q (PMF.pure w) (PMF.pure w) p)
  have vi : weights v i = first a := by
    unfold v
    rw [coordinate,top.first,bottom.first,show weights (PMF.pure w) i = 0 by simp [weights,iw]]
    exact (both_tied ha hb e g).1
  have vj : weights v j = second b := by
    unfold v
    rw [coordinate,top.second,bottom.second,show weights (PMF.pure w) j = 0 by simp [weights,jw]]
    exact (both_tied ha hb e g).2
  have other (x : R) (xi : x ≠ i) (xj : x ≠ j) (xw : x ≠ w) : weights v x = 0 := by
    unfold v
    rw [coordinate,top.other x xi xj xw,bottom.other x xi xj xw,
      show weights (PMF.pure w) x = 0 by simp [weights,xw]]
    simp [eval,avg]
  have vw : weights v w = 1-first a-second b := by
    linarith [Lottery.triple_sum v ij iw jw other]
  exact ⟨vi,vj,vw,other⟩

open GameTheory.Languages.Bridges.FOSGToEFG
variable {order : ExplicitOrder R} {G : Game R} {n : ℕ}

theorem mixed (ij : i ≠ j) (iw : i ≠ w) (jw : j ≠ w)
    (ha : 0 < a) (hb : 0 < b) (L : Lottery order n)
    (hq : q ∈ G.sequentialValues order)
    (top : Pays q i j w (1/8) b (1-1/8-b))
    (bottom : Pays L.law i j w a (3/4) (1-a-3/4)) :
    ∃ v ∈ (gate i j G (.leaf w) (.leaf w) L.game).sequentialValues order,
      Pays v i j w (first a) (second b) (1-first a-second b) := by
  obtain ⟨r,s,hr,hs,e,g⟩ := tie ha hb
  have wi : weights (PMF.pure w) i = 0 := by simp [weights,iw]
  have wj : weights (PMF.pure w) j = 0 := by simp [weights,jw]
  obtain ⟨μ,mi,mj,hn⟩ := Best.equilibrium ij q (PMF.pure w) (PMF.pure w) L.law
    (Best.tied hr.1 hr.2 (by rw [top.first,bottom.first,wi]; exact e))
    (Best.tied hs.1 hs.2 (by rw [top.second,bottom.second,wj]; exact g))
  refine ⟨_,?_,pay ij iw jw top bottom μ (by rw [mj]; exact e) (by rw [mi]; exact g) ha hb⟩
  exact (gate_values i j ij G _ _ _ order _ _ _ (sequentialValues_leaf w order)
    (sequentialValues_leaf w order) L.unique _).mpr ⟨q,hq,μ,hn,rfl⟩

theorem outcomes (ij : i ≠ j) (iw : i ≠ w) (jw : j ≠ w)
    (ha : 0 < a) (le : a ≤ 1/8) (L : Lottery order n) {l u : ℝ} (hl : 0 < l)
    (top : ∀ v ∈ G.sequentialValues order, ∃ b, (l ≤ b ∧ b ≤ u) ∧ Pays v i j w (1/8) b (1-1/8-b))
    (bottom : Pays L.law i j w a (3/4) (1-a-3/4)) {v : PMF R}
    (hv : v ∈ (gate i j G (.leaf w) (.leaf w) L.game).sequentialValues order) :
    a ≤ weights v i ∨ ∃ b, (l ≤ b ∧ b ≤ u) ∧
      Pays v i j w (first a) (second b) (1-first a-second b) := by
  obtain ⟨z,hz,μ,hn,rfl⟩ := (gate_values i j ij G _ _ _ order _ _ _
    (sequentialValues_leaf w order) (sequentialValues_leaf w order) L.unique v).mp hv
  obtain ⟨y,hy,Lz⟩ := top z hz
  have yp := hl.trans_le hy.1
  obtain ⟨row,col⟩ := best_responses hn
  have wi : weights (PMF.pure w) i = 0 := by simp [weights,iw]
  have wj : weights (PMF.pure w) j = 0 := by simp [weights,jw]
  rw [Lz.first,bottom.first,wi] at row
  rw [Lz.second,bottom.second,wj] at col
  rcases classify ha le yp row col with high | ⟨e,g⟩
  · left
    rw [coordinate,Lz.first,bottom.first,wi]
    exact high
  · exact .inr ⟨y,hy,pay ij iw jw Lz bottom μ e g ha yp⟩

end KFOL.Rounds.Game.Size.Anti
