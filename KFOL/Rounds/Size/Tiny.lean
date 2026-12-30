module

public import KFOL.Rounds.Size.Lottery

/-! # An exact small share using one additional simultaneous pair

In the payoff order a,b,t take row a and column b with table

    (1,0,0)      (0,1/2,1/2)
    (1-x,x,0)    (x,1-x,0).

Column mixes equally, so a always gets one half. The t coordinate
depends on row's mixing probability and may be arbitrarily small.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory GameTheory.Math.Probability PairGate Scalar
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u}

structure Pays (p : PMF R) (a b t : R) (x y z : ℝ) : Prop where
  first : weights p a = x
  second : weights p b = y
  third : weights p t = z
  other : ∀ i, i ≠ a → i ≠ b → i ≠ t → weights p i = 0

namespace Tiny

def row (x : ℝ) := (2*x-1)/(2*x-1/2)

theorem rates {x r s : ℝ} (hx : 1/2 < x)
    (h₁ : Best r (avg s 1 0) (avg s (1-x) x))
    (h₂ : Best s (avg r 0 x) (avg r (1/2) (1-x))) :
    (0 < r ∧ r < 1) ∧ (0 < s ∧ s < 1) ∧ r = row x ∧ s = 1/2 := by
  obtain ⟨hr,hr',hs,hs',a,b⟩ := strict_cycle h₁ h₂ (by linarith) (by linarith)
    (by norm_num) (by linarith)
  unfold avg at a b
  refine ⟨⟨hr,hr'⟩,⟨hs,hs'⟩,
    (eq_div_iff (by linarith : 2*x-1/2 ≠ 0)).mpr (by linarith),?_⟩
  apply mul_right_cancel₀ (by linarith : x ≠ 0)
  linarith

variable [Fintype R] [DecidableEq R] {order : ExplicitOrder R}
variable {c : ℕ} {x : ℝ} {a b t : R}

theorem synthesize (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t)
    (h : Offers order c x) (hx : 1/2 < x) :
    ∃ p : Lottery order (7+2*c), Pays p.law a b t (1/2) (1/2-row x/4) (row x/4) := by
  obtain ⟨L,lb,la,lp⟩ := Lottery.binary h ab.symm
  obtain ⟨T,tb,tt,tp⟩ := Lottery.binary (Offers.half order) bt
  obtain ⟨B,ba,bb,bp⟩ := Lottery.binary h ab
  let f := fun i => eval (row x) (1/2)
    (weights (PMF.pure a) i) (weights L.law i) (weights T.law i) (weights B.law i)
  have qa : weights (PMF.pure a) a = 1 := by simp [weights]
  have qb : weights (PMF.pure a) b = 0 := by simp [weights,ab.symm]
  have fixed (w : PMF R)
      (hw : w ∈ (gate a b (.leaf a) L.game T.game B.game).sequentialValues order)
      (i : R) : weights w i = f i := by
    obtain ⟨q,hq,μ,hn,rfl⟩ := (gate_values a b ab _ _ _ _ order _ _ _
      L.unique T.unique B.unique w).mp hw
    rw [sequentialValues_leaf,Set.mem_singleton_iff] at hq
    subst q
    obtain ⟨h₁,h₂⟩ := best_responses hn
    rw [qa,tp a ab at',la,ba] at h₁
    rw [qb,lb,tb,bb] at h₂
    obtain ⟨_,_,r,s⟩ := rates hx h₁ h₂
    rw [coordinate,r,s]
  have bound : nodes (gate a b (.leaf a) L.game T.game B.game) ≤ 7+2*c := by
    rw [nodes_gate ab,nodes_leaf]
    have := L.bound
    have := T.bound
    have := B.bound
    omega
  obtain ⟨p,pay⟩ := Lottery.closed (small_gate a b (show small (.leaf a) from trivial)
    L.compact T.compact B.compact) bound fixed
  have pa : weights p.law a = 1/2 := by
    rw [pay]
    unfold f
    rw [qa,la,tp a ab at',ba]
    unfold eval avg
    ring
  have pt : weights p.law t = row x/4 := by
    rw [pay]
    unfold f
    rw [tt,lp t bt.symm at'.symm,bp t at'.symm bt.symm,
      show weights (PMF.pure a) t = 0 by simp [weights,at'.symm]]
    unfold eval avg
    ring
  have away (i : R) (ia : i ≠ a) (ib : i ≠ b) (it : i ≠ t) : weights p.law i = 0 := by
    rw [pay]
    simp [f,lp i ib ia,tp i ib it,bp i ia ib,
      show weights (PMF.pure a) i = 0 by simp [weights,ia],eval,avg]
  exact ⟨p,pa,by linarith [Lottery.triple_sum p.law ab at' bt away],pt,away⟩

variable {q : ℕ} {u : ℝ}

private theorem inverse (hq : 0 < q) (g : OnGrid q u) (lo : 0 < u) (hi : u ≤ 1/10) :
    ∃ (r : ℕ) (y : ℝ), 0 < r ∧ r ≤ 2*q ∧ OnGrid r y ∧
      1/2 < y ∧ y ≤ 2/3 ∧ row y / 4 = u := by
  have num : OnGrid q (1-2*u) := by simpa using (g.times 2).flip
  have den : OnGrid q (2-8*u) := by simpa using (OnGrid.natural q 2).sub (g.times 8)
  have d : 0 < 2-8*u := by linarith
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨r,hr⟩ := den.nat d.le
  have rp : (0:ℝ) < r := hr ▸ mul_pos qp d
  have le : (r:ℝ) ≤ 2*q := by linarith [mul_pos qp lo]
  let y := (1-2*u)/(2-8*u)
  have yl : 1/2 < y := (lt_div_iff₀ d).mpr (by linarith)
  have yu : y ≤ 2/3 := (div_le_iff₀ d).mpr (by linarith)
  refine ⟨r,y,by exact_mod_cast rp,by exact_mod_cast le,num.ratio d hr,yl,yu,?_⟩
  have eq : y*(2-8*u) = 1-2*u := div_mul_cancel₀ _ d.ne'
  rw [div_eq_iff (by norm_num : (4:ℝ) ≠ 0),row,div_eq_iff (by linarith : 2*y-1/2 ≠ 0)]
  linarith

theorem low (order : ExplicitOrder R) (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t)
    (h : ℕ) (hq : 0 < q) (bound : q ≤ 4^h) (g : OnGrid q u)
    (hu : 0 ≤ u ∧ u ≤ 1/4) :
    ∃ p : Lottery order (1577+496*h), Pays p.law a b t (1/2) (1/2-u) u := by
  by_cases zero : u = 0
  · subst u
    obtain ⟨p,pa,pb,away⟩ := Lottery.binary (Offers.half order) ab
    exact ⟨p.grow (by omega),pa,by change weights p.law b = 1/2-0; linarith,away t at'.symm bt.symm,
      fun i ia ib _ => away i ia ib⟩
  by_cases small : u ≤ 1/10
  · obtain ⟨r,y,rp,le,gy,yl,yu,eq⟩ := inverse hq g (lt_of_le_of_ne hu.1 (Ne.symm zero)) small
    have Y := Offers.rational order (h+1) 1 rp (by rw [pow_succ]; omega) gy
      (by norm_num; constructor <;> linarith)
    obtain ⟨p,pp⟩ := synthesize ab at' bt Y yl
    rw [eq] at pp
    exact ⟨p.grow (by omega),pp⟩
  have g2 : OnGrid q (2*u) := by simpa using g.times 2
  have Y := Offers.rational order h 3 hq bound g2
    (by norm_num; constructor <;> linarith [hu.2])
  obtain ⟨v,hv⟩ := Lottery.atom order a
  obtain ⟨w,wt,wb,away⟩ := Lottery.binary Y bt.symm
  obtain ⟨p,pay⟩ := Lottery.mean v w
  refine ⟨p.grow (by omega),?_,?_,?_,fun i ia ib it => ?_⟩
  · change weights p.law a = _
    rw [pay,hv,away a at' ab]
    simp [weights]
  · change weights p.law b = _
    rw [pay,hv,wb,show weights (PMF.pure a) b = 0 by simp [weights,ab.symm]]
    ring
  · change weights p.law t = _
    rw [pay,hv,wt,show weights (PMF.pure a) t = 0 by simp [weights,at'.symm]]
    ring
  · change weights p.law i = _
    rw [pay,hv,away i it ib]
    simp [weights,ia]

/-- Every rational law of the displayed half-share form, including both
endpoints, with a cost independent of the smaller share. -/
theorem rational (order : ExplicitOrder R) (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t)
    (h : ℕ) (hq : 0 < q) (bound : q ≤ 4^h) (g : OnGrid q u)
    (hu : 0 ≤ u ∧ u ≤ 1/2) :
    ∃ p : Lottery order (2073+496*h), Pays p.law a b t (1/2) (1/2-u) u := by
  by_cases small : u ≤ 1/4
  · obtain ⟨p,hp⟩ := low order ab at' bt h hq bound g ⟨hu.1,small⟩
    exact ⟨p.grow (by omega),hp⟩
  have half : OnGrid (2*q) (1/2) := by
    simpa using (OnGrid.one q).divide 2 (by norm_num)
  obtain ⟨p,hp⟩ := low order at' ab bt.symm (h+1) (by omega)
    (by rw [pow_succ]; omega) (half.sub (g.scale 2)) (by constructor <;> linarith [hu.2])
  have ht : weights p.law t = u := by linarith [hp.second]
  exact ⟨p.grow (by omega),hp.first,hp.third,ht,fun i ia ib it => hp.other i ia it ib⟩

end Tiny
end KFOL.Rounds.Game.Size
