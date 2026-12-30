module

public import KFOL.Rounds.Size.Probe

/-! # One simultaneous test followed by the other public offers

The last comparison by w is kept separate, since near a vertex it must
be implemented by a side game with several equilibrium laws.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability PairGate Scalar
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

def outsiders (i j w : R) := (Finset.univ.filter fun x => x ≠ i ∧ x ≠ j ∧ x ≠ w).toList

@[simp] theorem outside {i j w x : R} : x ∈ outsiders i j w ↔ x ≠ i ∧ x ≠ j ∧ x ≠ w := by
  simp [outsiders]

structure Screen (order : ExplicitOrder R) (t : R → ℝ) (i j w : R) (cost : ℕ) where
  ne : i ≠ j
  left : Lottery order cost
  right : Lottery order cost
  both : Lottery order cost
  exitI : weights left.law i = t i
  exitJ : weights right.law j = t j
  joinI : weights right.law i ≤ weights both.law i
  joinJ : weights left.law j ≤ weights both.law j
  lowL : weights left.law w < t w
  lowR : weights right.law w < t w
  lowB : weights both.law w < t w
  cap : ∀ x ∈ outsiders i j w, weights left.law x ≤ t x ∧
    weights right.law x ≤ t x ∧ weights both.law x ≤ t x
  rival : R → Lottery order cost
  probes : PublicTests order w t (fun x => (rival x).game) (outsiders i j w)

namespace Screen
variable {order : ExplicitOrder R} {t : R → ℝ} {i j w : R} {n : ℕ}
variable (S : Screen order t i j w n)

def run (G : Game R) : Game R := chain (fun x => (S.rival x).game) (outsiders i j w)
  (gate i j G S.left.game S.right.game S.both.game)

theorem valid : Experiment S.run :=
  Experiment.chain (.start i j S.ne S.left.compact S.right.compact S.both.compact)
    (fun x => (S.rival x).compact) _

theorem cost (x : R) :
    nodes (S.run (.leaf x)) ≤ 2+3*n+Fintype.card R*(1+n) := by
  apply (nodes_chain (C := n) (exit := fun x => (S.rival x).game) (outsiders i j w)
    (fun x _ => (S.rival x).bound) _).trans
  rw [nodes_gate S.ne,nodes_leaf]
  have le : (outsiders i j w).length ≤ Fintype.card R := by
    rw [outsiders,Finset.length_toList]
    exact Finset.card_le_univ _
  exact Nat.add_le_add (by linarith [S.left.bound,S.right.bound,S.both.bound])
    (Nat.mul_le_mul_right _ le)

theorem retain {G : Game R} {p : PMF R} (hp : p ∈ G.sequentialValues order)
    (pass : ∀ a, t a ≤ weights p a) :
    p ∈ (S.run G).sequentialValues order := by
  apply chain_keep order w t _ _ S.probes _ pass
  rw [gate_values i j S.ne G _ _ _ order _ _ _ S.left.unique S.right.unique S.both.unique]
  obtain ⟨hn,hv⟩ := complete i j S.ne p S.left.law S.right.law S.both.law
    (S.exitI.le.trans (pass i)) (S.exitJ.le.trans (pass j))
  exact ⟨p,hp,stay i j,hn,hv.symm⟩

theorem recover {G : Game R} {v : PMF R} (hv : v ∈ (S.run G).sequentialValues order)
    (pass : t w ≤ weights v w) : Meets order t G := by
  obtain ⟨p,hp,pw,ps⟩ := chain_pull order w t _ _ S.probes _ v hv pass
  rw [gate_values i j S.ne G _ _ _ order _ _ _ S.left.unique S.right.unique S.both.unique] at hp
  obtain ⟨q,hq,μ,hn,rfl⟩ := hp
  obtain ⟨gi,gj,more⟩ := sound i j S.ne q _ _ _ μ hn S.joinI S.joinJ
    w (t w) S.lowL S.lowR S.lowB pw
  refine ⟨q,hq,fun a => ?_⟩
  by_cases ai : a = i
  · subst a; exact S.exitI.ge.trans gi
  by_cases aj : a = j
  · subst a; exact S.exitJ.ge.trans gj
  by_cases aw : a = w
  · subst a; exact more _ _ S.lowL.le S.lowR.le S.lowB.le pw
  have ha := outside.mpr (show a ≠ i ∧ a ≠ j ∧ a ≠ w from ⟨ai,aj,aw⟩)
  obtain ⟨hl,hr,hb⟩ := S.cap a ha
  exact more a (t a) hl hr hb (ps a ha)

private theorem chain_floor {V : R → Lottery order n} (xs : List R)
    (high : ∀ x ∈ xs, t i ≤ weights (V x).law i) {G : Game R}
    (base : ∀ p ∈ G.sequentialValues order, t i ≤ weights p i) :
    ∀ p ∈ (chain (fun x => (V x).game) xs G).sequentialValues order, t i ≤ weights p i := by
  induction xs generalizing G with
  | nil => exact base
  | cons x xs ih =>
    apply ih (fun a ha => high a (List.mem_cons_of_mem _ ha))
    intro v hv
    obtain ⟨p,hp,q,hq,α,ap,au,_,_,e⟩ :=
      (sequentialValues_publicChoice_iff x G (V x).game order v).mp hv
    rw [(V x).unique,Set.mem_singleton_iff] at hq
    subst q
    rw [e]
    have lo := mul_le_mul_of_nonneg_left (base p hp) ap
    have hi := mul_le_mul_of_nonneg_left (high x (by simp)) (sub_nonneg.mpr au)
    simp only [weights,mix_apply_toReal]
    unfold weights at lo hi
    linarith

/-- A unilateral exit secures the row threshold even before checking w. -/
theorem floor (both : t i ≤ weights S.both.law i)
    (pub : ∀ x ∈ outsiders i j w, t i ≤ weights (S.rival x).law i)
    {G : Game R} {v : PMF R} (hv : v ∈ (S.run G).sequentialValues order) :
    t i ≤ weights v i := by
  refine chain_floor _ pub ?_ v hv
  intro q hq
  rw [gate_values i j S.ne G _ _ _ order _ _ _ S.left.unique S.right.unique S.both.unique] at hq
  obtain ⟨p,_,μ,hn,rfl⟩ := hq
  obtain ⟨row,col⟩ := best_responses hn
  rw [coordinate]
  apply le_trans _ row.second
  rw [S.exitI]
  unfold avg
  linarith [mul_le_mul_of_nonneg_left both (sub_nonneg.mpr col.hi)]


/-- A public rival may split the remaining prize arbitrarily between
the two players in the simultaneous test. -/
theorem rivals (a : Threshold t w) (iw : i ≠ w) (jw : j ≠ w) (v : R → ℝ)
    (fallback : Lottery order n)
    (make : ∀ x ∈ outsiders i j w, ∃ L : Lottery order n,
      Pays L.law i x j (v x) (t x) (1-v x-t x)) :
    ∃ V : R → Lottery order n,
      PublicTests order w t (fun x => (V x).game) (outsiders i j w) ∧
      ∀ x ∈ outsiders i j w, weights (V x).law i = v x := by
  have all (x : R) : ∃ L : Lottery order n,
      x ∈ outsiders i j w → Pays L.law i x j (v x) (t x) (1-v x-t x) := by
    by_cases h : x ∈ outsiders i j w
    · obtain ⟨L,e⟩ := make x h
      exact ⟨L,fun _ => e⟩
    exact ⟨fallback,fun e => (h e).elim⟩
  choose V pay using all
  refine ⟨V,⟨?_,?_,?_⟩,fun x hx => (pay x hx).first⟩
  · intro x hx p hp
    rw [(V x).unique,Set.mem_singleton_iff] at hp
    subst p
    exact (pay x hx).second
  · intro x hx p hp
    rw [(V x).unique,Set.mem_singleton_iff] at hp
    subst p
    rw [(pay x hx).other w iw.symm (outside.mp hx).2.2.symm jw.symm]
    exact a.positive
  · intro x hx p hp y hy
    rw [(V x).unique,Set.mem_singleton_iff] at hp
    subst p
    by_cases yx : y = x
    · subst y; exact (pay x hx).second.le
    rw [(pay x hx).other y (outside.mp hy).1 yx (outside.mp hy).2.1]
    exact a.nonneg y

end Screen
end KFOL.Rounds.Game.Size
