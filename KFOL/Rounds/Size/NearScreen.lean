module

public import KFOL.Rounds.Size.Screen

/-! # The simultaneous test near a vertex -/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size.Screen
open GameTheory.Math.Probability PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R] {t : R → ℝ} {i j w : R} {q h : ℕ}

/-- A sole leaver gets the threshold, the other mover one half and w the
rest. Public rivals pay row one half. Every resulting law therefore pays
row at least the threshold, even when the test fails. -/
theorem near (order : ExplicitOrder R) (a : Threshold t w)
    (iw : i ≠ w) (jw : j ≠ w) (ij : i ≠ j) (high : 1-t w < 3/8)
    (qp : 0 < q) (bound : q ≤ 4^h) (g : ∀ x, OnGrid q (t x)) :
    ∃ S : Screen order t i j w (2073+496*h),
      ∀ G, ∀ v ∈ (S.run G).sequentialValues order, t i ≤ weights v i := by
  have low (x : R) (xw : x ≠ w) : 0 ≤ t x ∧ t x ≤ 1/2 :=
    ⟨a.nonneg x,by linarith [a.two xw,a.leftover]⟩
  obtain ⟨L,l⟩ := Tiny.rational order jw ij.symm iw.symm h qp bound (g i) (low i iw)
  obtain ⟨M,m⟩ := Tiny.rational order iw ij jw.symm h qp bound (g j) (low j jw)
  obtain ⟨B,bi,bj,bout⟩ := Lottery.binary (Offers.half order) ij
  let D := B.grow (by omega : 5 ≤ 2073+496*h)
  have di : weights D.law i = 1/2 := bi
  have dj : weights D.law j = 1/2 := by change weights B.law j = 1/2; linarith
  have db (x : R) (xi : x ≠ i) (xj : x ≠ j) : weights D.law x = 0 := bout x xi xj
  have make (x : R) (hx : x ∈ outsiders i j w) :
      ∃ V : Lottery order (2073+496*h), Pays V.law i x j (1/2) (t x) (1-1/2-t x) := by
    obtain ⟨xi,xj,xw⟩ := outside.mp hx
    obtain ⟨V,pay⟩ := Tiny.rational order ij xi.symm xj.symm h qp bound (g x) (low x xw)
    exact ⟨V,pay.first,pay.third,by linarith [pay.second],
      fun y yi yx yj => pay.other y yi yj yx⟩
  obtain ⟨V,v,vi⟩ := rivals a iw jw (fun _ => 1/2) D make
  have cap (x : R) (hx : x ∈ outsiders i j w) : weights L.law x ≤ t x ∧
      weights M.law x ≤ t x ∧ weights D.law x ≤ t x := by
    obtain ⟨xi,xj,xw⟩ := outside.mp hx
    rw [l.other x xj xw xi,m.other x xi xw xj,db x xi xj]
    exact ⟨a.nonneg x,a.nonneg x,a.nonneg x⟩
  let S : Screen order t i j w (2073+496*h) :=
    ⟨ij,L,M,D,l.third,m.third,m.first.le.trans di.ge,l.first.le.trans dj.ge,
      by linarith [l.second,a.nonneg i],by linarith [m.second,a.nonneg j],
      by rw [db w iw.symm jw.symm]; exact a.positive,cap,V,v⟩
  exact ⟨S,fun _ _ hv => S.floor ((low i iw).2.trans di.ge)
    (fun x hx => (low i iw).2.trans (vi x hx).ge) hv⟩

end KFOL.Rounds.Game.Size.Screen
