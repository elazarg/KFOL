module

public import KFOL.Rounds.Size.Laws
public import KFOL.Rounds.Size.Squeeze

/-! # Exact implementation near a vertex

Invert n one-copy rounds. The inverse has two shares bounded below when
n is chosen by the reciprocal of the distance to the vertex. Its common
denominator grows at most quadratically.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

namespace Vertex

def expand (i w : R) (p : R → ℝ) (n : ℝ) (x : R) : ℝ :=
  let d := 1-n*(1-p w)
  let e := 1-n*p i
  if x = i then p i/e else if x = w then 1-(1-p w)/d else p x/(d*e)

variable {order : ExplicitOrder R} {i w : R} {p : R → ℝ} {C n : ℕ}

private theorem add_step {x t : ℝ} (h : 0 < 1-(t+1)*x) :
    1+x/(1-(t+1)*x) = (1-t*x)/(1-(t+1)*x) := by
  apply (eq_div_iff h.ne').mpr
  rw [add_mul,div_mul_cancel₀ _ h.ne']
  ring

private theorem undo (iw : i ≠ w) (hi : 0 < p i) (le : p i ≤ 1-p w)
    (t : ℝ) (ht : 0 ≤ t) (den : 0 < 1-(t+1)*(1-p w))
    (f : Forces order C (expand i w p (t+1))) :
    Forces order (C+4) (expand i w p t) := by
  obtain ⟨L,hL⟩ := f
  have h₁ : 0 < 1-(t+1)*p i := by
    linarith [mul_le_mul_of_nonneg_left le (show 0 ≤ t+1 by linarith)]
  have h₂ : 0 < 1-t*(1-p w) := by linarith
  have h₃ : 0 < 1-t*p i := by linarith
  have li : weights L.law i = p i/(1-(t+1)*p i) := by simp [hL,expand]
  have lw : weights L.law w = 1-(1-p w)/(1-(t+1)*(1-p w)) := by simp [hL,expand,iw.symm]
  have lp : 0 < weights L.law i := li.symm ▸ div_pos hi h₁
  apply Lottery.closed (small_gate i w L.compact (show small (.leaf w) from trivial)
    (show small (.leaf w) from trivial) (show small (.leaf i) from trivial))
  · rw [nodes_gate iw,nodes_leaf,nodes_leaf]
    have := L.bound
    omega
  intro v hv x
  obtain ⟨q,hq,rel⟩ := Squeezed.backward iw (G := L.game) hv
  rw [L.unique,Set.mem_singleton_iff] at hq
  subst q
  by_cases xi : x = i
  · subst x
    rw [rel.row,li,add_step h₁]
    simp only [expand,ite_true]
    exact div_div_div_cancel_right₀ h₁.ne' _ _
  by_cases xw : x = w
  · subst x
    rw [rel.col lp,lw,sub_sub_cancel,add_step den]
    simp only [expand,ite_eq_right iw.symm,ite_true]
    field_simp
    ring
  rw [rel.other lp x xi xw,lw,li,sub_sub_cancel,add_step h₁,add_step den,hL]
  simp only [expand,ite_eq_right xi,ite_eq_right xw]
  field_simp

/-- Each inverse step costs four nodes in the explicit output tree. -/
theorem iterate (iw : i ≠ w) (hi : 0 < p i) (le : p i ≤ 1-p w)
    (den : 0 < 1-(n:ℝ)*(1-p w)) (f : Forces order C (expand i w p n)) :
    Forces order (C+4*n) p := by
  induction n generalizing C with
  | zero =>
    have eq : expand i w p (0:ℕ) = p := by
      funext x
      by_cases xi : x = i
      · subst x; simp [expand]
      by_cases xw : x = w
      · subst x; simp [expand,xi]
      simp [expand,xi,xw]
    rw [eq] at f
    exact f
  | succ n ih =>
    rw [Nat.cast_succ] at den f
    exact (ih (by linarith) (undo iw hi le n (Nat.cast_nonneg _) den f)).mono (by omega)

private theorem normalized (iw : i ≠ w) (hs : ∑ x, p x = 1)
    (t : ℝ) (d : 0 < 1-t*(1-p w)) (e : 0 < 1-t*p i) :
    ∑ x, expand i w p t x = 1 := by
  let u := 1-t*(1-p w)
  let v := 1-t*p i
  have eq (x : R) : expand i w p t x * (u*v) = p x +
      (if x = i then p i*u-p i else 0) +
      (if x = w then (u-(1-p w))*v-p w else 0) := by
    unfold expand u v
    by_cases xi : x = i
    · subst x
      simp only [ite_true,ite_eq_right iw]
      rw [mul_comm (1-t*(1-p w)),← mul_assoc,div_mul_cancel₀ _ e.ne']
      ring
    by_cases xw : x = w
    · subst x
      simp only [ite_true,ite_eq_right xi]
      rw [← mul_assoc,sub_mul,div_mul_cancel₀ _ d.ne']
      ring
    simp only [ite_eq_right xi,ite_eq_right xw,add_zero]
    exact div_mul_cancel₀ _ (mul_pos d e).ne'
  apply mul_right_cancel₀ (show u*v ≠ 0 from (mul_pos d e).ne')
  rw [Finset.sum_mul]
  simp_rw [eq]
  simp only [Finset.sum_add_distrib,hs,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  unfold u v
  ring

omit [Fintype R] in
theorem denominator {q : ℕ} (hq : 0 < q) (g : ∀ x, OnGrid q (p x))
    (hi : 0 < p i) (le : p i ≤ 1-p w)
    (d : 0 < 1-(n:ℝ)*(1-p w)) :
    ∃ r : ℕ, 0 < r ∧ r ≤ q*q ∧ ∀ x, OnGrid r (expand i w p n x) := by
  let u := 1-(n:ℝ)*(1-p w)
  let v := 1-(n:ℝ)*p i
  have up : 0 < u := d
  have e : 0 < v := by
    unfold v
    linarith [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n)]
  have small : u*v ≤ 1 := by
    have lo : u ≤ 1 := sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (hi.trans_le le).le)
    have hi' : v ≤ 1 := sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hi.le)
    exact (mul_le_of_le_one_left e.le lo).trans hi'
  have dg : OnGrid q u := ((g w).flip.times n).flip
  have eg : OnGrid q v := ((g i).times n).flip
  have pos : 0 < u*v := mul_pos d e
  obtain ⟨r,hr⟩ := (dg.mul eg).nat pos.le
  have qp : (0:ℝ) < ((q*q:ℕ):ℝ) := by positivity
  have rp : (0:ℝ) < r := hr ▸ mul_pos qp pos
  have ub : (r:ℝ) ≤ ((q*q:ℕ):ℝ) := hr ▸ mul_le_of_le_one_right qp.le small
  refine ⟨r,by exact_mod_cast rp,by exact_mod_cast ub,fun x => ?_⟩
  change OnGrid r (if x = i then p i/v else if x = w then 1-(1-p w)/u else p x/(u*v))
  split
  · rw [show p i/v = p i*u/(u*v) by field_simp]
    exact ((g i).mul dg).ratio pos hr
  split
  · rw [show (1-p w)/u = (1-p w)*v/(u*v) by field_simp]
    exact (((g w).flip.mul eg).ratio pos hr).flip
  exact ((g x).scale q).ratio pos hr

private theorem second (w : R) (hs : ∑ x, p x = 1) (hw : p w ≤ 2/3) :
    ∃ i, i ≠ w ∧ 1/(4*(Fintype.card R:ℝ)) ≤ p i := by
  have card : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨w⟩
  have kp : (0:ℝ) < Fintype.card R := by exact_mod_cast card
  let c := 1/(4*(Fintype.card R:ℝ))
  have cp : 0 < c := by unfold c; positivity
  have eq : (Fintype.card R:ℝ)*c = 1/4 := by unfold c; field_simp
  by_contra! bad
  have le (x : R) : p x ≤ c + if x = w then 2/3 else 0 := by
    split
    · subst x; linarith
    · rw [add_zero]; exact (bad x (by assumption)).le
  have t := Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i)
  simp only [hs,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,eq] at t
  norm_num at t

private theorem other_pos (hp : ∀ i, 0 ≤ p i) (hs : ∑ x, p x = 1) (hw : p w < 1) :
    ∃ i, i ≠ w ∧ 0 < p i ∧ p i ≤ 1-p w := by
  have pos : ∃ i, i ≠ w ∧ 0 < p i := by
    by_contra! neg
    rw [Finset.sum_eq_single w (fun i _ ne => le_antisymm (neg i ne) (hp i)) (by simp)] at hs
    exact hw.ne hs
  obtain ⟨a,aw,ha⟩ := pos
  refine ⟨a,aw,ha,?_⟩
  have le := (Finset.sum_le_sum_of_subset_of_nonneg (f := p)
    (Finset.subset_univ ({a,w} : Finset R)) (fun i _ _ => hp i)).trans hs.le
  rw [Finset.sum_insert (by simp [aw]),Finset.sum_singleton] at le
  linarith

private theorem depth {x : ℝ} (lo : 0 < x) (hi : x ≤ 1/3) :
    ∃ n : ℕ, n ≤ ⌊1/x⌋₊ ∧ 2*x ≤ 1-n*x ∧ 1-n*x ≤ 3*x := by
  let m := ⌊1/x⌋₊
  have l : (m:ℝ)*x ≤ 1 := (le_div_iff₀ lo).mp (Nat.floor_le (by positivity))
  have u : 1 < ((m:ℝ)+1)*x := (div_lt_iff₀ lo).mp (Nat.lt_floor_add_one _)
  have two : 2 ≤ m := by
    by_contra! bad
    have em : (m:ℝ) < 2 := by exact_mod_cast bad
    linarith [mul_lt_mul_of_pos_right em lo]
  refine ⟨m-2,Nat.sub_le _ _,?_⟩
  rw [Nat.cast_sub two,Nat.cast_ofNat]
  constructor <;> linarith

private theorem prepared (iw : i ≠ w) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ x, p x = 1) (hi : 0 < p i) (le : p i ≤ 1-p w)
    (lo : 2*(1-p w) ≤ 1-(n:ℝ)*(1-p w)) (up : 1-(n:ℝ)*(1-p w) ≤ 3*(1-p w)) :
    (∀ x, 0 ≤ expand i w p n x) ∧ ∑ x, expand i w p n x = 1 ∧
      ∃ a b, a ≠ b ∧ 1/(4*(Fintype.card R:ℝ)) ≤ expand i w p n a ∧
        1/(4*(Fintype.card R:ℝ)) ≤ expand i w p n b := by
  have d : 0 < 1-(n:ℝ)*(1-p w) := by linarith
  have e : 0 < 1-(n:ℝ)*p i := by
    linarith [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n)]
  have sum := normalized iw hs n d e
  have hw : 1/2 ≤ expand i w p n w ∧ expand i w p n w ≤ 2/3 := by
    simp only [expand,ite_eq_right iw.symm,ite_true]
    have l : 1/3 ≤ (1-p w)/(1-(n:ℝ)*(1-p w)) := (le_div_iff₀ d).mpr (by linarith)
    have u : (1-p w)/(1-(n:ℝ)*(1-p w)) ≤ 1/2 := (div_le_iff₀ d).mpr (by linarith)
    constructor <;> linarith
  refine ⟨?_,sum,?_⟩
  · intro x
    by_cases xw : x = w
    · subst x; linarith [hw.1]
    by_cases xi : x = i
    · subst x
      simp only [expand,ite_true]
      exact (div_pos hi e).le
    simp only [expand,ite_eq_right xi,ite_eq_right xw]
    exact div_nonneg (hp x) (mul_pos d e).le
  obtain ⟨a,aw,large⟩ := second w sum hw.2
  refine ⟨a,w,aw,large,le_trans ?_ hw.1⟩
  have card : 1 ≤ Fintype.card R := Fintype.card_pos_iff.mpr ⟨w⟩
  have kp : (1:ℝ) ≤ Fintype.card R := by exact_mod_cast card
  apply (div_le_iff₀ (by linarith : 0 < 4*(Fintype.card R:ℝ))).mpr
  linarith

/-- The only nonlogarithmic contribution is four nodes for each step
towards the largest coordinate. -/
theorem rational (order : ExplicitOrder R) (K : 0 < Fintype.card R) :
    ∃ C : ℕ, ∀ (q h : ℕ) (p : R → ℝ) (w : R), 0 < q → q ≤ 4^h →
      (∀ x, OnGrid q (p x)) → (∀ i, 0 ≤ p i) → ∑ x, p x = 1 →
      (∀ i, p i ≤ p w) → p w < 1 →
      Forces order (C*(h+1) + 4*⌊1/(1-p w)⌋₊) p := by
  have kp : (0:ℝ) < Fintype.card R := by exact_mod_cast K
  have c : 0 < 1/(4*(Fintype.card R:ℝ)) := by positivity
  obtain ⟨C,realize⟩ := Short.away_from_vertices order c
  refine ⟨2*C,fun q h p w hq bound g hp hs max hw => ?_⟩
  by_cases large : p w ≤ 2/3
  · obtain ⟨i,iw,hi⟩ := second w hs large
    have s := realize p hp hs ⟨i,w,iw,hi,hi.trans (max i)⟩
    exact (s q h hq bound g).mono (by rw [mul_assoc]; omega)
  obtain ⟨i,iw,hi,le⟩ := other_pos hp hs hw
  obtain ⟨n,hn,lo,up⟩ := depth (sub_pos.mpr hw) (by linarith)
  have den : 0 < 1-(n:ℝ)*(1-p w) := by linarith
  obtain ⟨pos,sum,big⟩ := prepared iw hp hs hi le lo up
  obtain ⟨r,hr,ub,grid⟩ := denominator hq g hi le den
  have e : r ≤ 4^(h+h) := by
    rw [pow_add]
    exact ub.trans (Nat.mul_le_mul bound bound)
  have f := realize _ pos sum big r (h+h) hr e grid
  apply (iterate iw hi le den f).mono
  rw [mul_add C,mul_add C,mul_add (2*C)]
  rw [one_div] at hn
  ring_nf
  omega

end Vertex
end KFOL.Rounds.Game.Size
