module

public import KFOL.Rounds.Size.Probe
public import KFOL.Rounds.Size.Segment
public import KFOL.Rounds.Size.Squeeze

/-! # Testing an interval by four public decisions

A successful witness pays i between L and T and w at least five eighths.
Failure to reach the interval, irrespective of the payment to w, forces
the last rival and excludes w completely.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

structure Window (order : ExplicitOrder R) (i j w : R) (L T : ℝ) (m n : ℕ) where
  low : Lottery order m
  coarse : Lottery order n
  high : Lottery order m
  last : Lottery order n
  lowI : weights low.law i = L
  lowW : weights low.law w = 1/2
  coarseI : weights coarse.law i = 3/8
  coarseW : weights coarse.law w = 5/8
  highI : weights high.law i = T
  highJ : weights high.law j = 1/2
  lastI : weights last.law i = 9/16
  lastJ : weights last.law j = 7/16
  lastW : weights last.law w = 0

namespace Window
variable {order : ExplicitOrder R} {i j w : R} {L T : ℝ} {C h m n : ℕ}

theorem build (supply : Supply order C) (ij : i ≠ j) (iw : i ≠ w) (jw : j ≠ w)
    (lp : 0 < L) (lt : L ≤ T) (tu : T < 3/8) (gl : Height h L) (gt : Height h T) :
    Nonempty (Window order i j w L T (2073+496*h) (3*C)) := by
  obtain ⟨q,qp,qb,qg⟩ := gl
  obtain ⟨r,rp,rb,rg⟩ := gt
  obtain ⟨A,l⟩ := Tiny.rational order jw.symm iw.symm ij.symm h qp qb qg
    (by constructor <;> linarith)
  obtain ⟨B,t⟩ := Tiny.rational order jw ij.symm iw.symm h rp rb rg
    (by constructor <;> linarith)
  have small := (Supply.range i).2
  have coarse : Height 2 (3/8) := ⟨8,by norm_num,by norm_num,3,by norm_num⟩
  have last : Height 2 (9/16) := ⟨16,by norm_num,by norm_num,9,by norm_num⟩
  obtain ⟨D,di,dw,_⟩ := supply.pair iw coarse (by linarith) (by linarith)
  obtain ⟨E,ei,ej,away⟩ := supply.pair ij last (by linarith) (by linarith)
  have cost : C*(2+1) ≤ 3*C := by omega
  exact ⟨⟨A,D.grow cost,B,E.grow cost,l.third,l.first,di,
    show weights D.law w = 5/8 by linarith,t.third,t.first,ei,
    show weights E.law j = 7/16 by linarith,away w iw.symm jw.symm⟩⟩

variable (W : Window order i j w L T m n)

def start (G : Game R) := publicChoice w (publicChoice i G W.low.game) W.coarse.game

def run (G : Game R) := publicChoice j (publicChoice i (W.start G) W.high.game) W.last.game

theorem valid {E : Game R → Game R} (he : Experiment E) :
    Experiment (fun G => W.run (E G)) :=
  .extend j (.extend i (.extend w (.extend i he W.low.compact) W.coarse.compact)
    W.high.compact) W.last.compact

theorem cost (G : Game R) : nodes (W.run G) ≤ nodes G + 4 + 2*m + 2*n := by
  unfold run start
  simp only [nodes_public]
  linarith [W.low.bound,W.coarse.bound,W.high.bound,W.last.bound]

theorem accept {G : Game R} {p : PMF R} (hp : p ∈ G.sequentialValues order)
    (l : L ≤ weights p i) (t : weights p i ≤ T) (hi : 5/8 ≤ weights p w) :
    W.high.law ∈ (W.run G).sequentialValues order := by
  have e := keep order hp
    (show W.low.law ∈ W.low.game.sequentialValues order by rw [W.low.unique]; rfl)
    (W.lowI.le.trans l)
  have f := keep order e
    (show W.coarse.law ∈ W.coarse.game.sequentialValues order by rw [W.coarse.unique]; rfl)
    (W.coarseW.le.trans hi)
  have g := right order f
    (show W.high.law ∈ W.high.game.sequentialValues order by rw [W.high.unique]; rfl)
    (t.trans W.highI.ge)
  exact keep (x := j) order g (by rw [W.last.unique]; rfl) (by rw [W.lastJ,W.highJ]; norm_num)

theorem floor {G : Game R} {p : PMF R} (hp : p ∈ (W.start G).sequentialValues order) :
    5/8 ≤ weights p w := by
  obtain ⟨q,_,v,hv,a,ap,au,keep,_,e⟩ :=
    (sequentialValues_publicChoice_iff w _ W.coarse.game order p).mp hp
  rw [W.coarse.unique,Set.mem_singleton_iff] at hv
  subst v
  rcases ap.eq_or_lt with az | pos
  · subst a; rw [e,mix_zero,W.coarseW]
  have le : weights W.coarse.law w ≤ weights q w := keep pos
  rw [e,weight_mix]
  unfold avg
  linarith [W.coarseW,mul_le_mul_of_nonneg_left le ap]

theorem sound (tu : T < 3/8) {G : Game R} {p : PMF R}
    (hp : p ∈ (W.start G).sequentialValues order) (hit : weights p i ≤ T) :
    ∃ q ∈ G.sequentialValues order, L ≤ weights q i ∧ weights q i ≤ T := by
  obtain ⟨v,hv,b,hb,a,ap,au,keep,_,e⟩ :=
    (sequentialValues_publicChoice_iff w _ W.coarse.game order p).mp hp
  rw [W.coarse.unique,Set.mem_singleton_iff] at hb
  subst b
  have pos : 0 < a := by
    rcases ap.eq_or_lt with az | pos
    · subst a; rw [e,mix_zero,W.coarseI] at hit; linarith
    exact pos
  have vi : weights v i ≤ T := by
    rw [e,weight_mix,W.coarseI] at hit
    unfold avg at hit
    by_contra! bad
    linarith [mul_lt_mul_of_pos_left bad pos,
      mul_le_mul_of_nonneg_left tu.le (sub_nonneg.mpr au)]
  have vw : weights W.coarse.law w ≤ weights v w := keep pos
  obtain ⟨q,hq,b,hb,y,yp,yu,stay,leave,eq⟩ :=
    (sequentialValues_publicChoice_iff i G W.low.game order v).mp hv
  rw [W.low.unique,Set.mem_singleton_iff] at hb
  subst b
  have yp' : 0 < y := by
    rcases yp.eq_or_lt with yz | pos
    · subst y; rw [eq,mix_zero,W.lowW,W.coarseW] at vw; norm_num at vw
    exact pos
  have ql : weights W.low.law i ≤ weights q i := stay yp'
  refine ⟨q,hq,W.lowI.ge.trans ql,?_⟩
  rcases yu.eq_or_lt with yo | rem
  · subst y; rw [eq,mix_one] at vi; exact vi
  have qu : weights q i ≤ weights W.low.law i := leave rem
  rw [eq,weight_mix] at vi
  rw [le_antisymm ql qu] at vi
  unfold avg at vi
  linarith

theorem reject (jw : j ≠ w) (tu : T < 3/8) {G : Game R}
    (miss : ¬ ∃ q ∈ G.sequentialValues order, L ≤ weights q i ∧ weights q i ≤ T) :
    (W.run G).sequentialValues order = {W.last.law} := by
  apply forced_right order W.last.unique
  intro p hp
  obtain ⟨q,hq,b,hb,a,_,au,_,leave,e⟩ :=
    (sequentialValues_publicChoice_iff i (W.start G) W.high.game order p).mp hp
  rw [W.high.unique,Set.mem_singleton_iff] at hb
  subst b
  have lt : T < weights q i := lt_of_not_ge fun hit => miss (W.sound tu hq hit)
  have ao : a = 1 := le_antisymm au (le_of_not_gt fun h => lt.not_ge ((leave h).trans W.highI.le))
  subst a
  rw [e,mix_one,W.lastJ]
  linarith [W.floor hq,Squeezed.sum_le jw q]

include W in
theorem probe {E : Game R → Game R} {t : R → ℝ} {k : ℕ}
    (iw : i ≠ w) (jw : j ≠ w) (tu : T < 3/8)
    (he : Experiment E) (cost : ∀ x, nodes (E (.leaf x)) ≤ k)
    (good : ∀ G, Meets order t G → ∃ p ∈ (E G).sequentialValues order,
      L ≤ weights p i ∧ weights p i ≤ T ∧ 5/8 ≤ weights p w)
    (bad : ∀ G, ∀ p ∈ (E G).sequentialValues order,
      L ≤ weights p i → weights p i ≤ T → Meets order t G) :
    Nonempty (Probe order t (k+4+2*m+2*n)) := by
  refine ⟨⟨fun G => W.run (E G),W.valid he,?_,i,w,iw,1/2,
    by norm_num,by norm_num,⟨2,by norm_num,by norm_num,1,by norm_num⟩,?_,?_⟩⟩
  · intro x
    linarith [W.cost (E (.leaf x)),cost x]
  · intro G yes
    obtain ⟨p,hp,l,u,b⟩ := good G yes
    exact ⟨_,W.accept hp l u b,by linarith [W.highI]⟩
  · intro G miss p hp
    have eq := W.reject jw tu (G := E G) (by
      rintro ⟨v,hv,l,u⟩
      exact miss (bad G v hv l u))
    rw [eq,Set.mem_singleton_iff] at hp
    subst p
    exact ⟨by linarith [W.lastI],W.lastW⟩

end Window
end KFOL.Rounds.Game.Size
