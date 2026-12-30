module

public import KFOL.Rounds.Size.Screen

/-! # Threshold experiments when the largest share is at most five eighths -/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

namespace Away

universe u
variable {R : Type u} [Fintype R] [DecidableEq R] {t : R → ℝ} {i j w : R}
variable {order : ExplicitOrder R} {C q h : ℕ}

private def fee (t : R → ℝ) (w : R) := (t w - 2*slack t)/4

private theorem exit (supply : Supply order C) (a : Threshold t w) (iw : i ≠ w)
    (qp : 0 < q) (bound : q ≤ 4^h) (g : ∀ x, OnGrid q (t x)) :
    ∃ L : Lottery order (C*(2*h+2)), weights L.law i = t i + (slack t + fee t w) ∧
      weights L.law w < t w ∧ ∀ x, x ≠ i → x ≠ w → weights L.law x = t x := by
  let d := fee t w
  let p (x : R) := t x - (if x = w then d else 0) + (if x = i then slack t + d else 0)
  have dp : 0 < d := by unfold d fee; linarith [a.gap]
  have pi : p i = t i + (slack t+d) := by simp [p,iw]
  have pw : p w = t w-d := by simp [p,iw.symm]
  have big := Supply.large a
  have large : reserve R ≤ p i ∧ reserve R ≤ p w := by
    rw [pi,pw]
    unfold d fee
    constructor <;> linarith [a.leftover,a.nonneg i,(Supply.range w).1]
  have other (x : R) (xi : x ≠ i) (xw : x ≠ w) : p x = t x := by simp [p,xi,xw]
  have pos (x : R) : 0 ≤ p x := by
    by_cases xi : x = i
    · subst x; exact (Supply.range w).1.le.trans large.1
    by_cases xw : x = w
    · subst x; exact (Supply.range w).1.le.trans large.2
    rw [other x xi xw]
    exact a.nonneg x
  have sum : ∑ x, p x = 1 := by
    simp only [p,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    unfold slack
    ring
  have dg : OnGrid (4*q) d := by
    simpa [d,fee] using ((g w).sub ((Threshold.grid g).times 2)).divide 4 (by norm_num)
  have grid (x : R) : OnGrid (4*q) (p x) := by
    unfold p
    refine (((g x).scale 4).sub ?_).add ?_
    · split
      · exact dg
      exact OnGrid.zero _
    · split
      · exact ((Threshold.grid g).scale 4).add dg
      exact OnGrid.zero _
  obtain ⟨L,e⟩ := supply p pos sum ⟨i,w,iw,large⟩ (4*q) (h+1) (by positivity)
    (by rw [pow_succ]; omega) grid
  refine ⟨L.grow (Nat.mul_le_mul_left _ (by omega)),(e i).trans pi,?_,
    fun x xi xw => (e x).trans (other x xi xw)⟩
  change weights L.law w < t w
  rw [e,pw]
  linarith

theorem screen (supply : Supply order C) (a : Threshold t w)
    (iw : i ≠ w) (jw : j ≠ w) (ij : i ≠ j) (mid : 3/8 ≤ 1-t w)
    (qp : 0 < q) (bound : q ≤ 4^h) (g : ∀ x, OnGrid q (t x)) :
    Nonempty (Screen order t i j w (C*(2*h+2))) := by
  obtain ⟨L,lj,lw,lo⟩ := exit supply a jw qp bound g
  obtain ⟨M,mi,mw,mo⟩ := exit supply a iw qp bound g
  let u := (1+t i-t j)/2
  have ug : Height (h+1) u := by
    refine ⟨2*q,by positivity,by rw [pow_succ]; omega,?_⟩
    simpa [u] using (((OnGrid.one q).add (g i)).sub (g j)).divide 2 (by norm_num)
  have room := a.three iw jw ij
  have big := Supply.large a
  have ul : reserve R ≤ u := by unfold u; linarith [a.nonneg i,a.leftover,(Supply.range i).1]
  have ur : reserve R ≤ 1-u := by unfold u; linarith [a.nonneg j,a.leftover,(Supply.range i).1]
  obtain ⟨B,bi,bj,bo⟩ := supply.pair ij ug ul ur
  let D := B.grow (Nat.mul_le_mul_left C (by omega : h+1+1 ≤ 2*h+2))
  have di : weights D.law i = u := bi
  have dj : weights D.law j = 1-u := bj
  have db (x : R) (xi : x ≠ i) (xj : x ≠ j) : weights D.law x = 0 := bo x xi xj
  have make (x : R) (hx : x ∈ outsiders i j w) :
      ∃ V : Lottery order (C*(2*h+2)),
        Pays V.law i x j ((1-t x)/2) (t x) (1-(1-t x)/2-t x) := by
    obtain ⟨xi,xj,_⟩ := outside.mp hx
    have hg : Height h (t x) := ⟨q,qp,bound,g x⟩
    have g' : Height (h+1) ((1-t x)/2) := by
      simpa using hg.flip.divide 2 (by norm_num) (by norm_num : 2 ≤ 4^1)
    have cap := a.largest x
    have small := (Supply.range w).2
    obtain ⟨V,e⟩ := supply.triple xi.symm ij xj g' hg (by linarith) (a.nonneg x) (by linarith)
    exact ⟨V.grow (Nat.mul_le_mul_left _ (by omega)),e⟩
  obtain ⟨V,v,_⟩ := Screen.rivals a iw jw (fun x => (1-t x)/2) L make
  refine ⟨⟨ij,L,M,D,lo i ij iw,mo j ij.symm jw,?_,?_,lw,mw,?_,?_,V,v⟩⟩
  · rw [mi,di]
    unfold u fee
    linarith [a.positive]
  · rw [lj,dj]
    unfold u fee
    linarith [a.positive]
  · rw [db w iw.symm jw.symm]
    exact a.positive
  · intro x hx
    obtain ⟨xi,xj,xw⟩ := outside.mp hx
    rw [lo x xj xw,mo x xi xw,db x xi xj]
    exact ⟨le_rfl,le_rfl,a.nonneg x⟩

private theorem price {D M : ℝ} (lo : 3/8 ≤ M) (hi : M ≤ 1)
    (pos : 0 ≤ D) (small : D < 1/3) :
    ∃ u : ℝ, 1/64 ≤ u ∧ u ≤ 63/64 ∧ Height 3 u ∧ (M+D)/2 < u ∧ u < M := by
  let n := ⌊64*((M+D)/2)⌋₊
  have l : (n:ℝ) ≤ 64*((M+D)/2) := Nat.floor_le (by linarith)
  have h : 64*((M+D)/2) < (n:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨((n:ℝ)+1)/64,by linarith,by linarith,?_,by linarith,by linarith⟩
  refine ⟨64,by norm_num,by norm_num,(n:ℤ)+1,?_⟩
  push_cast
  ring

theorem probe (supply : Supply order C) (a : Threshold t w)
    (iw : i ≠ w) (jw : j ≠ w) (ij : i ≠ j) (small : t i ≤ t j) (mid : 3/8 ≤ 1-t w)
    (qp : 0 < q) (bound : q ≤ 4^h) (g : ∀ x, OnGrid q (t x)) :
    Nonempty (Probe order t
      (3+3*(C*(2*h+2))+Fintype.card R*(1+C*(2*h+2))+C*(h+1))) := by
  obtain ⟨S⟩ := screen supply a iw jw ij mid qp bound g
  obtain ⟨u,lo,hi,hg,l,r⟩ := price mid (by linarith [a.positive]) a.leftover a.third
  have smallc := (Supply.range i).2
  have gw : Height h (t w) := ⟨q,qp,bound,g w⟩
  obtain ⟨V,vw,vi,off⟩ := supply.pair iw.symm gw
    (by linarith [Supply.large a,(Supply.range i).1]) (by linarith)
  let E := fun G => publicChoice w (S.run G) V.game
  refine ⟨⟨E,.extend w S.valid V.compact,?_,i,j,ij,u,lo,hi,hg,?_,?_⟩⟩
  · intro x
    unfold E
    rw [nodes_public]
    linarith [S.cost x,V.bound]
  · rintro G ⟨p,hp,pass⟩
    exact ⟨p,keep order (S.retain hp pass) (by rw [V.unique]; rfl) (vw.le.trans (pass w)),
      by linarith [Threshold.ceiling pass i,a.three iw jw ij]⟩
  · intro G miss p hp
    have bad (v : PMF R) (hv : v ∈ (S.run G).sequentialValues order) :
        weights v w < weights V.law w := by
      rw [vw]
      exact lt_of_not_ge fun h => miss (S.recover hv h)
    change p ∈ (publicChoice w (S.run G) V.game).sequentialValues order at hp
    rw [forced_right order V.unique bad,Set.mem_singleton_iff] at hp
    subst p
    exact ⟨by linarith,off j jw ij.symm⟩

end Away
end KFOL.Rounds.Game.Size
