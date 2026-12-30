module

public import KFOL.Rounds.Size.Anti
public import KFOL.Rounds.Size.Segment
public import KFOL.Rounds.Size.Supply

/-! # Offering a whole interval of high shares in a short closed side game -/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

/-- The interval is offered at the low row payoff x. Every other
equilibrium pays row at least a. -/
structure Side (order : ExplicitOrder R) (i w : R) (a x l u : ℝ) (n : ℕ) where
  game : Game R
  compact : small game
  bound : nodes game ≤ n
  all : ∀ v ∈ game.sequentialValues order, a ≤ weights v i ∨
    weights v i = x ∧ l ≤ weights v w ∧ weights v w ≤ u
  take : ∀ z, l ≤ z → z ≤ u → ∃ v ∈ game.sequentialValues order,
    weights v i = x ∧ weights v w = z

namespace Anti
variable {order : ExplicitOrder R} {i j w : R} {a l u : ℝ} {C h : ℕ}

theorem first_height (ha : 0 < a) (le : a ≤ 1/8) (g : Height h a) :
    Height (2*h+1) (first a) := by
  have den : Height (0+h) (1+8*a) := by simpa using Height.one.add (g.times 8)
  exact (g.ratio den (by linarith) (by linarith)).mono (by omega)

theorem offer_height {y : ℝ} (hy : 0 < y) (le : y < 3/8) (g : Height h y) :
    Height (2*h+1) (offer y) := by
  have num : Height h (3*y) := by simpa using g.times 3
  have den : Height (0+h) (3-4*y) := by simpa using (Height.natural 3).sub (g.times 4)
  exact (num.ratio den (by linarith) (by linarith)).mono (by omega)

private theorem endpoint (supply : Supply order C) (ij : i ≠ j) (iw : i ≠ w) (jw : j ≠ w)
    (ha : 0 < a) (le : a ≤ 1/8) (ga : Height (h+2) a)
    (lo : 5/8 < l) (up : l < 1-first a) (gl : Height h l) :
    ∃ P : Lottery order (C*(6*h+14)),
      Pays P.law i j w (1/8) (offer (1-first a-l)) (1-1/8-offer (1-first a-l)) := by
  have y : 0 < 1-first a-l := by linarith
  have yu : 1-first a-l < 3/8 := by linarith [(first_bounds ha).1]
  obtain ⟨bl,bu⟩ := offer_bounds y yu
  have by' : Height (6*h+11) (offer (1-first a-l)) :=
    (offer_height y yu ((first_height ha le ga).flip.sub gl)).mono (by omega)
  have x : Height 2 (1/8) := ⟨8,by norm_num,by norm_num,1,by norm_num⟩
  have small := (Supply.range i).2
  obtain ⟨P,pay⟩ := supply.triple ij iw jw x by' (by linarith) bl.le (by linarith)
  exact ⟨P.grow (Nat.mul_le_mul_left _ (by omega)),pay⟩

private theorem bottom (supply : Supply order C) (ij : i ≠ j) (iw : i ≠ w) (jw : j ≠ w)
    (ha : 0 < a) (le : a ≤ 1/8) (ga : Height (h+2) a) :
    ∃ L : Lottery order (C*(h+4)), Pays L.law i j w a (3/4) (1-a-3/4) := by
  have x : Height 1 (3/4) := ⟨4,by norm_num,by norm_num,3,by norm_num⟩
  have small := (Supply.range i).2
  obtain ⟨L,pay⟩ := supply.triple ij.symm jw iw x ga (by linarith) ha.le (by linarith)
  have third : weights L.law w = 1-a-3/4 := by linarith [pay.third]
  exact ⟨L.grow (Nat.mul_le_mul_left _ (by omega)),pay.second,pay.first,third,
    fun k ki kj kw => pay.other k kj ki kw⟩

/-- The variable entry ranges over a segment by public indifference.
The mixed equilibria then sweep out the prescribed interval at w. -/
theorem side (supply : Supply order C) (ij : i ≠ j) (iw : i ≠ w) (jw : j ≠ w)
    (ha : 0 < a) (le : a ≤ 1/8) (ga : Height (h+2) a)
    (lo : 5/8 < l) (mid : l ≤ u) (up : u < 1-first a)
    (gl : Height h l) (gu : Height h u) :
    Nonempty (Side order i w a (first a) l u (4+C*(13*h+32))) := by
  obtain ⟨L,bottom⟩ := bottom supply ij iw jw ha le ga
  obtain ⟨P,left⟩ := endpoint supply ij iw jw ha le ga (lo.trans_le mid) up gu
  obtain ⟨Q,right⟩ := endpoint supply ij iw jw ha le ga lo (mid.trans_lt up) gl
  have xp := (first_bounds ha).1
  have yp : 0 < 1-first a-u := by linarith
  have yl : 1-first a-u < 3/8 := by linarith
  have yu : 1-first a-l < 3/8 := by linarith
  have ord := offer_mono (show 1-first a-u ≤ 1-first a-l by linarith) yu
  obtain ⟨S⟩ := Segment.build P Q ord left right
  let B := gate i j S.game (.leaf w) (.leaf w) L.game
  have cost : nodes B ≤ 4+C*(13*h+32) := by
    unfold B
    rw [nodes_gate ij,nodes_leaf]
    linarith [L.bound,S.bound]
  refine ⟨⟨B,small_gate i j S.compact (show small (.leaf w) from trivial)
    (show small (.leaf w) from trivial) L.compact,cost,?_,?_⟩⟩
  · intro v hv
    have bl := (offer_bounds yp yl).1
    rcases outcomes ij iw jw ha le L bl S.all bottom hv with high | ⟨b,hb,pay⟩
    · exact .inl high
    have low := second_mono bl hb.1
    have high := second_mono (bl.trans_le hb.1) hb.2
    rw [inverse yl] at low
    rw [inverse yu] at high
    exact .inr ⟨pay.first,by linarith [pay.third],by linarith [pay.third]⟩
  intro z zl zu
  have pos : 0 < 1-first a-z := by linarith
  have hi : 1-first a-z < 3/8 := by linarith
  obtain ⟨v,hv,top⟩ := S.take (offer (1-first a-z))
    (offer_mono (by linarith) hi) (offer_mono (by linarith) yu)
  obtain ⟨p,hp,pay⟩ := mixed ij iw jw ha (offer_bounds pos hi).1 L hv top bottom
  refine ⟨p,hp,pay.first,?_⟩
  rw [pay.third,inverse hi]
  ring

end Anti
end KFOL.Rounds.Game.Size
