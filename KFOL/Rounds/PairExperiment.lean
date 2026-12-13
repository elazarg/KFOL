module

public import KFOL.Rounds.PairGate
public import KFOL.Rounds.Public.Values

/-! # Propagating tests through a chain of public choices

The games at the exits are actual closed finite trees. The contract only
uses bounds on their laws. No assumptions on resolving ties are needed.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.PairGate
open GameTheory.Math.Probability
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {Role : Type u} [DecidableEq Role] [Fintype Role]

def chain (exit : Role → Game Role) : List Role → Game Role → Game Role
  | [], G => G
  | x :: xs, G => chain exit xs (publicChoice x G (exit x))

variable (order : ExplicitOrder Role)

theorem keep {G V : Game Role} {p v : PMF Role} {x : Role}
    (hp : p ∈ G.sequentialValues order) (hv : v ∈ V.sequentialValues order)
    (h : weights v x ≤ weights p x) :
    p ∈ (publicChoice x G V).sequentialValues order :=
  (sequentialValues_publicChoice_iff x G V order p).mpr
    ⟨p,hp,v,hv,1,zero_le_one,le_rfl,fun _ => h,fun a => (lt_irrefl _ a).elim,
      (mix_one p v).symm⟩

theorem right {G V : Game Role} {p v : PMF Role} {x : Role}
    (hp : p ∈ G.sequentialValues order) (hv : v ∈ V.sequentialValues order)
    (h : weights p x ≤ weights v x) :
    v ∈ (publicChoice x G V).sequentialValues order :=
  (sequentialValues_publicChoice_iff x G V order v).mpr
    ⟨p,hp,v,hv,0,le_rfl,zero_le_one,fun a => (lt_irrefl _ a).elim,fun _ => h,
      (mix_zero p v).symm⟩

theorem forced_right {G V : Game Role} {v : PMF Role} {x : Role}
    (hv : V.sequentialValues order = {v})
    (bad : ∀ p ∈ G.sequentialValues order, weights p x < weights v x) :
    (publicChoice x G V).sequentialValues order = {v} := by
  ext w
  constructor
  · intro hw
    obtain ⟨p,hp,q,hq,a,_,_,hl,_,e⟩ :=
      (sequentialValues_publicChoice_iff x G V order w).mp hw
    rw [hv, Set.mem_singleton_iff] at hq
    subst q
    have az : a = 0 := by
      have := (bad p hp).not_ge
      exact le_antisymm (le_of_not_gt fun h => this (hl h)) (by assumption)
    subst a
    exact e.trans (mix_zero p v)
  · rintro rfl
    obtain ⟨p,hp⟩ := G.sequentialValues_nonempty order
    exact right order hp (by rw [hv]; rfl) (bad p hp).le

theorem forced_left {G V : Game Role} {p v : PMF Role} {x : Role}
    (hp : G.sequentialValues order = {p}) (hv : V.sequentialValues order = {v})
    (h : weights v x < weights p x) :
    (publicChoice x G V).sequentialValues order = {p} := by
  ext w
  constructor
  · intro hw
    obtain ⟨q,hq,r,hr,a,_,ha,_,hR,e⟩ :=
      (sequentialValues_publicChoice_iff x G V order w).mp hw
    rw [hp, Set.mem_singleton_iff] at hq
    rw [hv, Set.mem_singleton_iff] at hr
    subst q r
    have ao : a = 1 := le_antisymm ha (le_of_not_gt fun hl => h.not_ge (hR hl))
    subst a
    exact e.trans (mix_one p v)
  · rintro rfl
    exact keep order (by rw [hp]; rfl) (by rw [hv]; rfl) h.le

variable (k : Role) (t : Role → ℝ) (exit : Role → Game Role)

structure PublicTests (xs : List Role) : Prop where
  pay : ∀ x ∈ xs, ∀ v ∈ (exit x).sequentialValues order, weights v x = t x
  low : ∀ x ∈ xs, ∀ v ∈ (exit x).sequentialValues order, weights v k < t k
  cap : ∀ x ∈ xs, ∀ v ∈ (exit x).sequentialValues order, ∀ a ∈ xs, weights v a ≤ t a

theorem chain_keep (xs : List Role) (tests : PublicTests order k t exit xs)
    {G : Game Role} {q : PMF Role} (hq : q ∈ G.sequentialValues order)
    (pass : ∀ a, t a ≤ weights q a) :
    q ∈ (chain exit xs G).sequentialValues order := by
  induction xs generalizing G with
  | nil => exact hq
  | cons x xs ih =>
    have rest : PublicTests order k t exit xs :=
      ⟨fun a ha => tests.pay a (List.mem_cons_of_mem _ ha),
       fun a ha => tests.low a (List.mem_cons_of_mem _ ha),
       fun a ha v hv b hb => tests.cap a (List.mem_cons_of_mem _ ha) v hv b
         (List.mem_cons_of_mem _ hb)⟩
    obtain ⟨v,hv⟩ := (exit x).sequentialValues_nonempty order
    exact ih rest (keep order hq hv ((tests.pay x (by simp) v hv).le.trans (pass x)))

private theorem pull {x y a t : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hy : y ≤ t) (h : t ≤ a*x+(1-a)*y) : t ≤ x := by
  by_contra! h'
  nlinarith [mul_lt_mul_of_pos_left h' ha, mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ha')]

/-- Passing the last test supplies one witness for the entire list. -/
theorem chain_pull (xs : List Role) (tests : PublicTests order k t exit xs)
    (G : Game Role) (w : PMF Role) (hw : w ∈ (chain exit xs G).sequentialValues order)
    (pass : t k ≤ weights w k) :
    ∃ q ∈ G.sequentialValues order, t k ≤ weights q k ∧ ∀ a ∈ xs, t a ≤ weights q a := by
  induction xs generalizing G with
  | nil => exact ⟨w,hw,pass,by simp⟩
  | cons x xs ih =>
    have rest : PublicTests order k t exit xs :=
      ⟨fun a ha => tests.pay a (List.mem_cons_of_mem _ ha),
       fun a ha => tests.low a (List.mem_cons_of_mem _ ha),
       fun a ha v hv b hb => tests.cap a (List.mem_cons_of_mem _ ha) v hv b
         (List.mem_cons_of_mem _ hb)⟩
    obtain ⟨v,hv,vk,vs⟩ := ih rest (publicChoice x G (exit x)) hw
    obtain ⟨p,hp,u,hu,a,h0,h1,hL,_,e⟩ :=
      (sequentialValues_publicChoice_iff x G (exit x) order v).mp hv
    have low := tests.low x (by simp) u hu
    have pos : 0 < a := by
      by_contra! az
      have eq := le_antisymm az h0
      subst a
      rw [e,mix_zero] at vk
      exact low.not_ge vk
    refine ⟨p,hp,pull pos h1 low.le ?_,?_⟩
    · rw [e] at vk
      simpa only [weights, mix_apply_toReal] using vk
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact (tests.pay y (by simp) u hu).ge.trans (hL pos)
    · apply pull pos h1 (tests.cap x (by simp) u hu y hy)
      have vf := vs y hmem
      rw [e] at vf
      simpa only [weights, mix_apply_toReal] using vf

/-- Exact data required of the four-cell test and its public rivals.
The inequalities allow any implementation by closed games. -/
structure Test (order : ExplicitOrder Role) (k : Role) (t : Role → ℝ) where
  i : Role
  j : Role
  ne : i ≠ j
  L : Game Role
  R : Game Role
  B : Game Role
  l : PMF Role
  r : PMF Role
  b : PMF Role
  left : L.sequentialValues order = {l}
  right : R.sequentialValues order = {r}
  both : B.sequentialValues order = {b}
  exitI : weights l i = t i
  exitJ : weights r j = t j
  joinI : weights r i ≤ weights b i
  joinJ : weights l j ≤ weights b j
  lowL : weights l k < t k
  lowR : weights r k < t k
  lowB : weights b k < t k
  exit : Role → Game Role
  xs : List Role
  publicTests : PublicTests order k t exit xs
  cover : ∀ x, x = i ∨ x = j ∨ x = k ∨ x ∈ xs
  cap : ∀ x ∈ xs, weights l x ≤ t x ∧ weights r x ≤ t x ∧ weights b x ≤ t x
  V : Game Role
  v : PMF Role
  finalLaw : V.sequentialValues order = {v}
  price : weights v k = t k

namespace Test
variable {k t order} (T : Test order k t)

def run (G : Game Role) : Game Role :=
  publicChoice k (chain T.exit T.xs (gate T.i T.j G T.L T.R T.B)) T.V

include T in
theorem accept {G : Game Role} {p : PMF Role} (hp : p ∈ G.sequentialValues order)
    (pass : ∀ a, t a ≤ weights p a) : p ∈ (T.run G).sequentialValues order := by
  apply keep order _ (show T.v ∈ T.V.sequentialValues order by rw [T.finalLaw]; rfl)
    (T.price.le.trans (pass k))
  apply chain_keep order k t T.exit T.xs T.publicTests _ pass
  rw [gate_values T.i T.j T.ne G T.L T.R T.B order T.l T.r T.b T.left T.right T.both]
  obtain ⟨hn,hv⟩ := complete T.i T.j T.ne p T.l T.r T.b
    (T.exitI.le.trans (pass T.i)) (T.exitJ.le.trans (pass T.j))
  exact ⟨p,hp,stay T.i T.j,hn,hv.symm⟩

include T in
theorem reject {G : Game Role}
    (miss : ∀ p ∈ G.sequentialValues order, ∃ a, weights p a < t a) :
    (T.run G).sequentialValues order = {T.v} := by
  apply forced_right order T.finalLaw
  intro w hw
  rw [T.price]
  by_contra! pass
  obtain ⟨v,hv,vk,vs⟩ := chain_pull order k t T.exit T.xs T.publicTests _ w hw pass
  rw [gate_values T.i T.j T.ne G T.L T.R T.B order T.l T.r T.b T.left T.right T.both] at hv
  obtain ⟨q,hq,μ,hn,rfl⟩ := hv
  obtain ⟨gi,gj,more⟩ := sound T.i T.j T.ne q T.l T.r T.b μ hn T.joinI T.joinJ
    k (t k) T.lowL T.lowR T.lowB vk
  obtain ⟨a,bad⟩ := miss q hq
  apply bad.not_ge
  rcases T.cover a with rfl | rfl | rfl | ha
  · exact T.exitI.ge.trans gi
  · exact T.exitJ.ge.trans gj
  · exact more _ _ T.lowL.le T.lowR.le T.lowB.le vk
  · obtain ⟨hl,hr,hb⟩ := T.cap a ha
    exact more _ _ hl hr hb (vs a ha)

end Test

/-- Public decisions can relay a successful selection to an observer
whose own coordinate in the input is zero. -/
theorem relay {G H U W : Game Role} {p v u w : PMF Role} (r s o : Role)
    (success : p ∈ G.sequentialValues order) (failure : H.sequentialValues order = {v})
    (hu : U.sequentialValues order = {u}) (hw : W.sequentialValues order = {w})
    (hp : weights p r ≤ weights u r) (hv : weights u r < weights v r)
    (hs : weights v s < weights w s) (hu' : weights w s ≤ weights u s)
    (won : u o ≠ 0) (lost : w o = 0) :
    o ∈ possibleWinners ((publicChoice s (publicChoice r G U) W).sequentialValues order) ∧
    o ∉ possibleWinners ((publicChoice s (publicChoice r H U) W).sequentialValues order) := by
  have hit := right order success (show u ∈ U.sequentialValues order by rw [hu]; rfl) hp
  refine ⟨⟨u,keep order hit (by rw [hw]; rfl) hu',won⟩,?_⟩
  have eq := forced_left order failure hu hv
  have endLaw : (publicChoice s (publicChoice r H U) W).sequentialValues order = {w} := by
    apply forced_right order hw
    rw [eq]
    simpa using hs
  rw [endLaw]
  rintro ⟨_,rfl,h⟩
  exact h lost

end KFOL.Rounds.Game.PairGate
