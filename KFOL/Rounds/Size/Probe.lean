module

public import KFOL.Rounds.Size.Supply

/-! # Relaying a threshold answer to an arbitrary observer -/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

/-- A successful test can pay r at most u. Failure always pays r more
than u and s zero. The bounded grid for u keeps the relay cost fixed. -/
structure Probe (order : ExplicitOrder R) (t : R → ℝ) (cost : ℕ) where
  E : Game R → Game R
  valid : Experiment E
  bound : ∀ a, nodes (E (.leaf a)) ≤ cost
  r : R
  s : R
  rs : r ≠ s
  u : ℝ
  lo : 1/64 ≤ u
  hi : u ≤ 63/64
  price : Height 3 u
  hit : ∀ G, Meets order t G → ∃ p ∈ (E G).sequentialValues order, weights p r ≤ u
  miss : ∀ G, ¬ Meets order t G → ∀ p ∈ (E G).sequentialValues order,
    u < weights p r ∧ weights p s = 0

/-- The budget counts all nodes, including exactly one marker at the hole. -/
def Tests (order : ExplicitOrder R) (o : R) (t : R → ℝ) (cost : ℕ) : Prop :=
  ∃ E : Game R → Game R, Experiment E ∧ (∀ a, nodes (E (.leaf a)) ≤ cost) ∧
    ∀ G, o ∈ possibleWinners ((E G).sequentialValues order) ↔ Meets order t G

variable {order : ExplicitOrder R} {t : R → ℝ} {C n m : ℕ} {o : R}

theorem Tests.mono (h : Tests order o t n) (le : n ≤ m) : Tests order o t m := by
  obtain ⟨E,he,b,ask⟩ := h
  exact ⟨E,he,fun a => (b a).trans le,ask⟩

omit [Fintype R] [DecidableEq R] in
theorem won {p : PMF R} {x : R} (h : 0 < weights p x) : p x ≠ 0 := by
  intro e
  simp [weights,e] at h

omit [Fintype R] [DecidableEq R] in
theorem lost {p : PMF R} {x : R} (h : weights p x = 0) : p x = 0 :=
  ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right (p.apply_ne_top _)

namespace Probe

def grow (P : Probe order t n) (le : n ≤ m) : Probe order t m :=
  { P with bound := fun a => (P.bound a).trans le }

variable (P : Probe order t n)

private theorem rival (supply : Supply order C) (o : R) :
    ∃ V : Lottery order (8*C), weights V.law P.r = P.u ∧
      (1-P.u)/2 ≤ weights V.law P.s ∧ V.law o ≠ 0 := by
  obtain ⟨rp,ru⟩ := Supply.range P.r
  have l := P.lo
  have h := P.hi
  by_cases same : o = P.r ∨ o = P.s
  · obtain ⟨V,r,s,_⟩ := supply.pair P.rs P.price (by linarith) (by linarith)
    refine ⟨V.grow (by rw [mul_comm]; omega),r,?_,?_⟩
    · change _ ≤ weights V.law P.s
      linarith
    · apply won
      change 0 < weights V.law o
      rcases same with rfl | rfl <;> linarith
  push Not at same
  have y : Height 4 ((1-P.u)/2) := by
    simpa using P.price.flip.divide 2 (by norm_num) (by norm_num : 2 ≤ 4^1)
  obtain ⟨V,pay⟩ := supply.triple same.1.symm P.rs same.2 P.price y
    (by linarith) (by linarith) (by linarith)
  exact ⟨V.grow (by rw [mul_comm]),pay.first,
    (show (1-P.u)/2 ≤ weights V.law P.s by linarith [pay.third]),
    won (show 0 < weights V.law o by linarith [pay.second])⟩

include P in
theorem observer (supply : Supply order C) (K : 3 ≤ Fintype.card R) (o : R) :
    Tests order o t (n+13*C+2) := by
  obtain ⟨V,r,s,vo⟩ := P.rival supply o
  let F := fun G => publicChoice P.r (P.E G) V.game
  have valid : Experiment F := .extend P.r P.valid V.compact
  have cost (a : R) : nodes (F (.leaf a)) ≤ n+8*C+1 := by
    unfold F
    rw [nodes_public]
    have := V.bound
    have := P.bound a
    omega
  have accept (G : Game R) (h : Meets order t G) : V.law ∈ (F G).sequentialValues order := by
    obtain ⟨p,hp,l⟩ := P.hit G h
    exact right order hp (by rw [V.unique]; rfl) (l.trans r.ge)
  have reject (G : Game R) (h : ¬ Meets order t G) :
      ∀ p ∈ (F G).sequentialValues order, weights p P.s = 0 := by
    intro p hp
    obtain ⟨q,hq,v,hv,a,_,a1,_,dev,e⟩ :=
      (sequentialValues_publicChoice_iff P.r (P.E G) V.game order p).mp hp
    rw [V.unique,Set.mem_singleton_iff] at hv
    subst v
    obtain ⟨l,z⟩ := P.miss G h q hq
    have ao : a = 1 := le_antisymm a1 (le_of_not_gt fun lt => l.not_ge ((dev lt).trans r.le))
    subst a
    rw [e,mix_one,z]
  by_cases os : o = P.s
  · subst o
    refine ⟨F,valid,fun a => (cost a).trans (by omega),fun G => ⟨?_,?_⟩⟩
    · rintro ⟨q,hq,hit⟩
      exact Classical.byContradiction fun h => hit (lost (reject G h q hq))
    · exact fun h => ⟨V.law,accept G h,vo⟩
  have card : 0 < ((Finset.univ.erase o).erase P.s).card := by
    rw [Finset.card_erase_of_mem (by simp [Ne.symm os] : P.s ∈ Finset.univ.erase o),
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    omega
  obtain ⟨z,hz⟩ := Finset.card_pos.mp card
  obtain ⟨zs,rest⟩ := Finset.mem_erase.mp hz
  have zo := (Finset.mem_erase.mp rest).1
  have y : Height 4 ((1-P.u)/2) := by
    simpa using P.price.flip.divide 2 (by norm_num) (by norm_num : 2 ≤ 4^1)
  have small := (Supply.range P.s).2
  obtain ⟨W,ws,_,away⟩ := supply.pair zs.symm y
    (by linarith [P.hi]) (by linarith [P.lo])
  refine ⟨fun G => publicChoice P.s (F G) W.game,.extend P.s valid W.compact,?_,fun G => ⟨?_,?_⟩⟩
  · intro a
    rw [nodes_public]
    linarith [cost a,W.bound]
  · rintro ⟨p,hp,hit⟩
    by_contra miss
    have eq := forced_right (G := F G) (x := P.s) order W.unique
      (fun q hq => by rw [reject G miss q hq,ws]; linarith [P.hi])
    rw [eq,Set.mem_singleton_iff] at hp
    subst p
    exact hit (lost (away o os zo.symm))
  · intro yes
    have hw : W.law ∈ W.game.sequentialValues order := by rw [W.unique]; rfl
    exact ⟨V.law,keep order (accept G yes) hw (ws.le.trans s),vo⟩

end Probe
end KFOL.Rounds.Game.Size
