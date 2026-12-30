module

public import KFOL.Rounds.Filtering.Vertices
public import KFOL.Rounds.Precision
public import KFOL.Rounds.Size.Response

/-! # Exactly two prescribed rational laws

A binary pair suffices whenever at least one of the two laws is not a
vertex. The remaining case fails even with arbitrary finite menus.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering
open GameTheory.Math.Probability PairGate Scalar Size
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} {p q : PMF R}

/-- Each coordinate is a rational number. -/
def RationalLaw (p : PMF R) : Prop := ∀ x, ∃ a : ℚ, weights p x = (a : ℝ)

variable [Fintype R] [DecidableEq R] (order : ExplicitOrder R)

private theorem ticket_of_rational (h : RationalLaw p) :
    ∃ G : Game R, small G ∧ G.sequentialValues order = {p} := by
  choose f eq using h
  have pos (x) : 0 ≤ f x := by
    have le : 0 ≤ (f x : ℝ) := (eq x) ▸ (show 0 ≤ weights p x from ENNReal.toReal_nonneg)
    exact_mod_cast le
  have total : ∑ x, f x = 1 := by
    have sum := Precision.mass p
    simp_rw [eq] at sum
    exact_mod_cast sum
  obtain ⟨ticket⟩ := realize order f pos total
  have law : ticket.law = p :=
    weights_injective (funext fun x => (ticket.pays x).trans (eq x).symm)
  exact ⟨ticket.game,ticket.size,by rw [ticket.unique,law]⟩

omit [DecidableEq R] in
private theorem increase (diff : p ≠ q) : ∃ j, weights p j < weights q j := by
  by_contra! le
  apply diff
  apply weights_injective
  funext a
  apply le_antisymm _ (le a)
  by_contra! lt
  have sum := Finset.sum_lt_sum (s := Finset.univ) (fun b _ => le b)
    ⟨a,Finset.mem_univ a,lt⟩
  rw [Precision.mass,Precision.mass] at sum
  exact lt_irrefl _ sum

omit [Fintype R] [DecidableEq R] in
private theorem other_share (j : R) (nonvertex : ∀ x, q ≠ PMF.pure x) :
    ∃ i, i ≠ j ∧ 0 < weights q i := by
  by_contra! zero
  apply nonvertex j
  apply pmf_eq_pure_of_support_subset_singleton
  intro i hi
  by_contra ne
  exact (ENNReal.toReal_pos hi (q.apply_ne_top i)).not_ge (zero i ne)

/-- The two strict incentives force a match whenever either player
assigns positive probability to the action leading to the upper left. -/
private theorem diagonal_only {x y a b c d : ℝ}
    (row : Best x (avg y a b) (avg y 0 b))
    (col : Best y (avg x c d) (avg x d d))
    (hi : 0 < a) (hj : d < c) :
    (x = 1 ∧ y = 1) ∨ (x = 0 ∧ y = 0) := by
  have first (h : 0 < y) : x = 1 := row.one (by
    unfold avg; linarith [mul_pos h hi])
  have second (h : 0 < x) : y = 1 := col.one (by
    unfold avg; linarith [mul_lt_mul_of_pos_left hj h])
  rcases row.lo.eq_or_lt with z|pos
  · exact .inr ⟨z.symm,le_antisymm (le_of_not_gt (fun h => zero_ne_one (z.trans (first h))))
      col.lo⟩
  · have one := second pos
    exact .inl ⟨first (by rw [one]; norm_num),one⟩

private theorem two_laws_at (K : 3 ≤ Fintype.card R) (diff : p ≠ q)
    (hp : RationalLaw p) (hq : RationalLaw q) (nonvertex : ∀ x, q ≠ PMF.pure x) :
    ∃ G : Game R, small G ∧ G.sequentialValues order = {p,q} := by
  obtain ⟨j,hj⟩ := increase diff
  obtain ⟨i,ij,hi⟩ := other_share j nonvertex
  have space : ({i,j} : Finset R).card < (Finset.univ : Finset R).card := by
    simp [ij]; omega
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card space
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  obtain ⟨t,et⟩ := hp j
  have t0 : 0 ≤ t := by
    have le : 0 ≤ (t : ℝ) := et ▸ (show 0 ≤ weights p j from ENNReal.toReal_nonneg)
    exact_mod_cast le
  have t1 : t ≤ 1 := by
    have le : (t : ℝ) ≤ 1 := et ▸ (show weights p j ≤ 1 from pmf_toReal_apply_le_one _ _)
    exact_mod_cast le
  obtain ⟨b⟩ := realize order (pair j k t) (pair_pos j k t0 t1) (pair_sum j k t)
  have bi : weights b.law i = 0 := by rw [b.pays]; simp [pair,atom,ij,Ne.symm hk.1]
  have bj : weights b.law j = weights p j := by rw [b.pays,et]; simp [pair,atom,Ne.symm hk.2]
  obtain ⟨P,ps,pv⟩ := ticket_of_rational order hp
  obtain ⟨Q,qs,qv⟩ := ticket_of_rational order hq
  refine ⟨gate i j Q b.game P P,small_gate i j qs b.size ps ps,?_⟩
  ext w
  rw [gate_values i j ij _ _ _ _ order _ _ _ b.unique pv pv,qv]
  simp only [Set.mem_singleton_iff,Set.mem_insert_iff,exists_eq_left]
  constructor
  · rintro ⟨μ,hn,rfl⟩
    obtain ⟨row,col⟩ := best_responses hn
    rw [bi] at row
    rw [bj] at col
    rcases diagonal_only row col hi hj with ⟨x,y⟩ | ⟨x,y⟩
    · right
      apply weights_injective
      funext z
      rw [coordinate,x,y]
      simp [eval,avg]
    · left
      apply weights_injective
      funext z
      rw [coordinate,x,y]
      simp [eval,avg]
  · rintro (hw|hw) <;> subst w
    · obtain ⟨μ,x,y,hn⟩ := Best.equilibrium ij q b.law p p (x := 0) (y := 0)
        (Best.tied le_rfl zero_le_one (by simp [avg]))
        (Best.tied le_rfl zero_le_one (by simp [avg,bj]))
      refine ⟨μ,hn,?_⟩
      apply weights_injective
      funext z
      rw [coordinate,x,y]
      simp [eval,avg]
    · obtain ⟨hn,eq⟩ := PairGate.complete i j ij q b.law p p (bi.trans_le hi.le) hj.le
      exact ⟨_,hn,eq.symm⟩

/-- Every pair meeting the necessary condition can be realized using
binary menus as well as at most two active players per round. -/
theorem two_laws_binary (K : 3 ≤ Fintype.card R) (diff : p ≠ q)
    (hp : RationalLaw p) (hq : RationalLaw q)
    (h : (∀ x, p ≠ PMF.pure x) ∨ (∀ x, q ≠ PMF.pure x)) :
    ∃ G : Game R, small G ∧ G.sequentialValues order = {p,q} := by
  rcases h with left|right
  · obtain ⟨G,sm,eq⟩ := two_laws_at order K diff.symm hq hp left
    exact ⟨G,sm,by rw [eq,Set.pair_comm]⟩
  · exact two_laws_at order K diff hp hq right

/-- Complete classification for two distinct rational laws. -/
theorem two_laws_iff (K : 3 ≤ Fintype.card R) (diff : p ≠ q)
    (hp : RationalLaw p) (hq : RationalLaw q) :
    (∃ G : Game R, Vertices.TwoActive G ∧ G.sequentialValues order = {p,q}) ↔
      (∀ x, p ≠ PMF.pure x) ∨ (∀ x, q ≠ PMF.pure x) := by
  constructor
  · rintro ⟨G,two,eq⟩
    by_contra! bad
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := bad
    exact Vertices.no_two_vertices order (fun e => diff (congrArg PMF.pure e)) two eq
  · intro h
    obtain ⟨G,sm,eq⟩ := two_laws_binary order K diff hp hq h
    exact ⟨G,Vertices.of_small sm,eq⟩

end KFOL.Rounds.Game.Filtering
