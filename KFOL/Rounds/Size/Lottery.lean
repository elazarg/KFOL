module

public import KFOL.Rounds.Size.Scalars

/-! # Combining short games with singleton sequential value -/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory GameTheory.Math.Probability PairGate Scalar
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

/-- A closed binary tree with an explicit budget and a unique winner law. -/
structure Lottery (order : ExplicitOrder R) (cost : ℕ) where
  game : Game R
  law : PMF R
  compact : small game
  bound : nodes game ≤ cost
  unique : game.sequentialValues order = {law}

namespace Lottery
variable {order : ExplicitOrder R} {c d : ℕ}

def grow (p : Lottery order c) (h : c ≤ d) : Lottery order d :=
  { p with bound := p.bound.trans h }

omit [DecidableEq R] in
theorem total (p : PMF R) : ∑ i, weights p i = 1 :=
  (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights p)).2

theorem pair_sum (p : PMF R) {a b : R} (ab : a ≠ b)
    (supp : ∀ i, i ≠ a → i ≠ b → weights p i = 0) :
    weights p a + weights p b = 1 := by
  have eq : (∑ i ∈ ({a,b} : Finset R), weights p i) = 1 := by
    rw [← total p]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ h =>
      supp i (by rintro rfl; simp at h) (by rintro rfl; simp at h)
  simpa [ab] using eq

theorem triple_sum (p : PMF R) {a b t : R} (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t)
    (supp : ∀ i, i ≠ a → i ≠ b → i ≠ t → weights p i = 0) :
    weights p a + weights p b + weights p t = 1 := by
  have eq : (∑ i ∈ ({a,b,t} : Finset R), weights p i) = 1 := by
    rw [← total p]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ h =>
      supp i (by rintro rfl; simp at h) (by rintro rfl; simp at h) (by rintro rfl; simp at h)
  simpa [ab,at',bt,add_assoc] using eq

theorem atom (order : ExplicitOrder R) (a : R) :
    ∃ p : Lottery order 1, p.law = PMF.pure a :=
  ⟨⟨.leaf a, PMF.pure a, trivial, le_rfl, sequentialValues_leaf a order⟩,rfl⟩

theorem binary {x : ℝ} (h : Offers order c x) {a b : R} (ab : a ≠ b) :
    ∃ p : Lottery order c, weights p.law a = x ∧ weights p.law b = 1-x ∧
      ∀ i, i ≠ a → i ≠ b → weights p.law i = 0 := by
  obtain ⟨hx,hx',hit⟩ := h
  obtain ⟨G,u,b',k,law⟩ := hit a b ab
  exact ⟨⟨G,_,small_of_pair u b',k,law⟩,distribution_a a b ab x hx hx',
    distribution_b a b ab x hx hx',fun i ia ib => by
      change (distribution a b x hx hx' i).toReal = 0
      rw [distribution_other a b i ia ib,ENNReal.toReal_zero]⟩

theorem closed {G : Game R} (s : small G) (k : nodes G ≤ c) {f : R → ℝ}
    (common : ∀ v ∈ G.sequentialValues order, ∀ i, weights v i = f i) :
    ∃ p : Lottery order c, ∀ i, weights p.law i = f i := by
  obtain ⟨v,hv⟩ := G.sequentialValues_nonempty order
  refine ⟨⟨G,v,s,k,?_⟩,common v hv⟩
  ext w
  constructor
  · intro hw
    exact weights_injective (funext fun i => (common w hw i).trans (common v hv i).symm)
  · rintro rfl; exact hv

omit [DecidableEq R] in
private theorem witness {p q : PMF R} (ne : p ≠ q) : ∃ i, weights q i < weights p i := by
  by_contra! le
  apply ne
  apply weights_injective
  funext i
  apply le_antisymm (le i)
  by_contra! lt
  have := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => le j) ⟨i,Finset.mem_univ _,lt⟩
  rw [total,total] at this
  exact lt_irrefl _ this

/-- Midpoints cost one matching-pennies round and two copies of each input.
Different laws always supply two roles preferring opposite continuations. -/
theorem mean (p : Lottery order c) (q : Lottery order d) :
    ∃ t : Lottery order (1+2*c+2*d), ∀ i,
      weights t.law i = (weights p.law i + weights q.law i)/2 := by
  by_cases eq : p.law = q.law
  · refine ⟨p.grow (by omega),fun i => ?_⟩
    change weights p.law i = _
    rw [eq]
    ring
  obtain ⟨i,hi⟩ := witness eq
  obtain ⟨j,hj⟩ := witness (Ne.symm eq)
  have ij : i ≠ j := by rintro rfl; exact hi.not_ge hj.le
  apply closed (small_gate i j p.compact q.compact q.compact p.compact)
  · rw [nodes_gate ij]
    have := p.bound
    have := q.bound
    omega
  intro w hw a
  obtain ⟨v,hv,μ,hn,rfl⟩ := (gate_values i j ij _ _ _ _ order _ _ _
    q.unique q.unique p.unique w).mp hw
  rw [p.unique,Set.mem_singleton_iff] at hv
  subst v
  exact fair i j ij p.law q.law μ hi hj hn a

end Lottery
end KFOL.Rounds.Game.Size
