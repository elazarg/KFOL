module

public import KFOL.Rounds.Size.NearScreen
public import KFOL.Rounds.Size.Side
public import KFOL.Rounds.Size.Window

/-! # Exact threshold testing close to a vertex

An intermediate row payoff forces w to mix between the screen and the
side game. The tie certifies the high threshold without forcing a law
near the vertex in any closed continuation.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

namespace Near
universe u
variable {R : Type u} [Fintype R] [DecidableEq R] {t : R → ℝ} {i j w : R}
variable {order : ExplicitOrder R} {a x L T : ℝ} {B C U V q h : ℕ}

/-- A genuine tie permits any intermediate payment to i. -/
private theorem choose {G H : Game R} {p v : PMF R}
    (hp : p ∈ G.sequentialValues order) (hv : v ∈ H.sequentialValues order)
    (tie : weights p w = weights v w) (lo : weights v i < L) (hi : L < weights p i) :
    ∃ z ∈ (publicChoice w G H).sequentialValues order,
      weights z i = L ∧ weights z w = weights p w := by
  have d : 0 < weights p i - weights v i := by linarith
  let r := (L-weights v i)/(weights p i-weights v i)
  have rp : 0 ≤ r := div_nonneg (by linarith) d.le
  have ru : r ≤ 1 := (div_le_one d).mpr (by linarith)
  have eq : r*(weights p i-weights v i) = L-weights v i := div_mul_cancel₀ _ d.ne'
  refine ⟨mix r rp ru p v,?_,?_,?_⟩
  · exact (sequentialValues_publicChoice_iff _ _ _ _ _).mpr
      ⟨p,hp,v,hv,r,rp,ru,fun _ => tie.ge,fun _ => tie.le,rfl⟩
  · rw [weight_mix]
    unfold avg; linarith
  · rw [weight_mix,tie]
    unfold avg; ring

variable (S : Screen order t i j w B) (D : Side order i w a x (t w) (t w+slack t) C)

private theorem success (high : 1-t w < 3/8) (low : x < L) (le : L ≤ T) (top : T < t i)
    (G : Game R) (yes : Meets order t G) :
    ∃ v ∈ (publicChoice w (S.run G) D.game).sequentialValues order,
      L ≤ weights v i ∧ weights v i ≤ T ∧ 5/8 ≤ weights v w := by
  obtain ⟨p,hp,pass⟩ := yes
  obtain ⟨q,hq,qi,qw⟩ := D.take _ (pass w) (Threshold.ceiling pass w)
  obtain ⟨v,hv,vi,vw⟩ := choose (i := i) (L := L) (S.retain hp pass) hq qw.symm
    (qi.trans_lt low) (le.trans_lt (top.trans_le (pass i)))
  exact ⟨v,hv,vi.ge,vi.le.trans le,by linarith [pass w]⟩

private theorem sound (low : x < L) (top : T < a) (big : a ≤ t i)
    (floor : ∀ G, ∀ v ∈ (S.run G).sequentialValues order, t i ≤ weights v i)
    (G : Game R) (v : PMF R) (hv : v ∈ (publicChoice w (S.run G) D.game).sequentialValues order)
    (l : L ≤ weights v i) (u : weights v i ≤ T) : Meets order t G := by
  obtain ⟨p,hp,q,hq,r,rp,ru,keep,_,e⟩ :=
    (sequentialValues_publicChoice_iff w (S.run G) D.game order v).mp hv
  have pi := floor G p hp
  have qi : weights q i < a := by
    by_contra! ge
    rw [e,weight_mix] at u
    unfold avg at u
    linarith [mul_le_mul_of_nonneg_left (big.trans pi) rp,
      mul_le_mul_of_nonneg_left ge (sub_nonneg.mpr ru)]
  obtain ⟨eq,qw,_⟩ := (D.all q hq).resolve_left qi.not_ge
  have pos : 0 < r := by
    rcases rp.eq_or_lt with rz | h
    · subst r
      rw [e,mix_zero,eq] at l
      exact (low.not_ge l).elim
    exact h
  exact S.recover hp (qw.trans (keep pos))

include S D in
theorem combine (W : Window order i j w L T U V) (iw : i ≠ w) (jw : j ≠ w)
    (high : 1-t w < 3/8) (low : x < L) (le : L ≤ T) (top : T < a)
    (big : a ≤ t i) (tu : T < 3/8)
    (floor : ∀ G, ∀ v ∈ (S.run G).sequentialValues order, t i ≤ weights v i) :
    Nonempty (Probe order t
      (3+3*B+Fintype.card R*(1+B)+C+4+2*U+2*V)) := by
  refine W.probe iw jw tu (.extend w S.valid D.compact) ?_
    (success S D high low le (top.trans_le big)) (sound S D low top big floor)
  intro i
  rw [nodes_public]
  linarith [S.cost i,D.bound]

def budget (K C h : ℕ) :=
  let B := 2073+496*h
  let D := 4+C*(13*h+32)
  let U := 2073+496*(3*h+8)
  3+3*B+K*(1+B)+D+4+2*U+2*(3*C)

/-- Trisect the strict gap between the mixed and pure row payments.
All four endpoints used in the construction have bounded height. -/
theorem probe (supply : Supply order C) (A : Threshold t w)
    (iw : i ≠ w) (jw : j ≠ w) (ij : i ≠ j) (high : 1-t w < 3/8)
    (pos : 0 < t i) (qp : 0 < q) (bound : q ≤ 4^h) (g : ∀ x, OnGrid q (t x)) :
    Nonempty (Probe order t (budget (Fintype.card R) C h)) := by
  let a := t i / 16
  let x := Anti.first a
  let L := (2*x+a)/3
  let T := (x+2*a)/3
  have room := A.two iw
  have ap : 0 < a := div_pos pos (by norm_num)
  have au : a ≤ 1/8 := by unfold a; linarith [A.leftover]
  have at' : a ≤ t i := by unfold a; linarith
  obtain ⟨xp,xu⟩ := Anti.first_bounds ap
  change 0 < x at xp
  change x < a at xu
  have xl : x < L := by unfold L; linarith
  have lt : L ≤ T := by unfold L T; linarith
  have ta : T < a := by unfold T; linarith
  have tu : T < 3/8 := by linarith
  have gl : Height h (t w) := ⟨q,qp,bound,g w⟩
  have gu : Height h (t w + slack t) := ⟨q,qp,bound,(g w).add (Threshold.grid g)⟩
  have ga : Height (h+2) a := by
    have base : Height h (t i) := ⟨q,qp,bound,g i⟩
    simpa [a] using base.divide 16 (by norm_num) (by norm_num : 16 ≤ 4^2)
  have gx : Height (2*h+5) x := (Anti.first_height ap au ga).mono (by omega)
  have gL : Height (3*h+8) L := by
    have gx' : Height (2*h+5) (2*x) := by simpa using gx.times 2
    have e := (gx'.add ga).divide 3 (by norm_num) (by norm_num : 3 ≤ 4^1)
    exact (show Height (2*h+5+(h+2)+1) L by simpa [L] using e).mono (by omega)
  have gT : Height (3*h+8) T := by
    have ga' : Height (h+2) (2*a) := by simpa using ga.times 2
    have e := (gx.add ga').divide 3 (by norm_num) (by norm_num : 3 ≤ 4^1)
    exact (show Height (2*h+5+(h+2)+1) T by simpa [T] using e).mono (by omega)
  obtain ⟨S,floor⟩ := Screen.near order A iw jw ij high qp bound g
  obtain ⟨D⟩ := Anti.side supply ij iw jw ap au ga (by linarith : 5/8 < t w)
    (le_add_of_nonneg_right A.leftover) (show t w + slack t < 1-x by linarith) gl gu
  obtain ⟨W⟩ := Window.build supply ij iw jw (xp.trans xl) lt tu gL gT
  exact combine S D W iw jw high xl lt ta at' tu floor

end Near
end KFOL.Rounds.Game.Size
