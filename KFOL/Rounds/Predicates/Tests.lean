module

public import KFOL.Rounds.Predicates.Writing
public import KFOL.Rounds.Predicates.Bilinear

/-! # A rational test menu for every quadratic system -/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison

universe u

inductive Query (U H V E : Type u) where
  | copy (v : V) (d : Bool)
  | pair (v : V)
  | markB (h : H)
  | markP (h : H) (i : U)
  | simplex (h : H)
  | share (h : H) (i : U)
  | counter (h : H)
  | equation (e : E)
  deriving Fintype, DecidableEq

variable {U H V E : Type u} [Fintype U] [Fintype H] [Fintype V] [Fintype E]
variable [DecidableEq U] [DecidableEq H] [DecidableEq V]

abbrev Report (U H V E : Type u) := Tuple U H V (Query U H V E)
abbrev Announcement (U H V E : Type u) := Strategy U H V (Query U H V E)

def flag {X : Type*} [DecidableEq X] (v m : X) : ℚ := if m = v then 1 else 0

theorem cast_flag {X : Type*} [DecidableEq X] (v m : X) :
    (flag v m : ℝ) = atom v m := by
  by_cases h : m = v <;> simp [flag,atom,h]

def firstSignal (v : V) (m : Option (Move H V)) : ℚ :=
  2 * Fintype.card V * flag (some (slot v true)) m

def secondSignal (v : V) (m : Move H V) : ℚ :=
  2 * Fintype.card V * flag (slot v true) m

omit [Fintype H] in
theorem cast_first (v : V) (m : Option (Move H V)) :
    (firstSignal v m : ℝ) = signalB v m := by
  simp [firstSignal,signalB,Slot.scale,cast_flag]

omit [Fintype H] in
theorem cast_second (v : V) (m : Move H V) :
    (secondSignal v m : ℝ) = signalP v m := by
  simp [secondSignal,signalP,Slot.scale,cast_flag]

namespace System

variable (D : System U H V E) (o : U)

def inspect (t : Query U H V E) (x : Report U H V E) : ℚ :=
  let l (v : V) := firstSignal v (x B : Option (Move H V))
  let r (v : V) := secondSignal v (x (P o) : Move H V)
  let a := 1 / (8 * (Fintype.card V : ℚ))
  match t with
  | .copy v d => flag (some (slot v d)) (x B : Option (Move H V)) -
      flag (slot v d) (x (P o) : Move H V)
  | .pair v => 2 * Fintype.card V *
      (flag (some (slot v true)) (x B : Option (Move H V)) +
       flag (some (slot v false)) (x B : Option (Move H V))) - 1
  | .markB h => flag (some (mark h)) (x B : Option (Move H V)) - a * r D.signal
  | .markP h i => flag (mark h) (x (P i) : Move H V) - a
  | .simplex h => (∑ i, l (D.coord h i)) - 1
  | .share h i => l (D.share h i) - l D.signal * r (D.coord h (P i))
  | .counter h => l (D.counter h) - (l D.signal - l D.signal * r (D.coord h (P o)))
  | .equation e =>
    let q := D.equations e
    q.constant + (∑ v, q.linear v * l v) + ∑ v, ∑ w, q.product v w * (l v * r w)

def residual (t : Query U H V E) (σ : Announcement U H V E) : ℝ :=
  match t with
  | .copy v d => weights (σ B) (some (slot v d)) - weights (σ (P o)) (slot v d)
  | .pair v => Slot.scale V *
      (weights (σ B) (some (slot v true)) + weights (σ B) (some (slot v false))) - 1
  | .markB h => weights (σ B) (some (mark h)) - α V * right o σ D.signal
  | .markP h i => weights (σ (P i)) (mark h) - α V
  | .simplex h => (∑ i, left σ (D.coord h i)) - 1
  | .share h i => left σ (D.share h i) - left σ D.signal * right o σ (D.coord h (P i))
  | .counter h => left σ (D.counter h) - (left σ D.signal - left σ D.signal * right o σ (D.coord h (P o)))
  | .equation e =>
    let q := D.equations e
    q.constant + (∑ v, q.linear v * left σ v) +
      ∑ v, ∑ w, q.product v w * (left σ v * right o σ w)

theorem inspect_mean (σ : Announcement U H V E) (t : Query U H V E) :
    (expect (independentProduct σ) fun x => (D.inspect o t x : ℝ)) = D.residual o t σ := by
  have hl (v : V) : (expect (independentProduct σ) fun x => signalB v (x B)) = left σ v :=
    (mean_coord σ B (signalB v)).trans (left_mean v σ)
  have hr (v : V) : (expect (independentProduct σ) fun x => signalP v (x (P o))) = right o σ v :=
    (mean_coord σ (P o) (signalP v)).trans (right_mean v σ o)
  have hab (v w : V) :
      (expect (independentProduct σ) fun x => signalB v (x B) * signalP w (x (P o))) =
        left σ v * right o σ w := by
    rw [mean_pair,left_mean,right_mean]
  have hb (a : Option (Move H V)) :
      (expect (independentProduct σ) fun x => atom a (x B)) = weights (σ B) a :=
    (mean_coord σ B (atom a)).trans (mean_atom (σ B) a)
  have hp (i : U) (a : Move H V) :
      (expect (independentProduct σ) fun x => atom a (x (P i))) = weights (σ (P i)) a :=
    (mean_coord σ (P i) (atom a)).trans (mean_atom (σ (P i)) a)
  cases t <;>
    simp only [inspect,residual,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,
      Rat.cast_sum,Rat.cast_intCast,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat,
      cast_first,cast_second,cast_flag,mean_add,mean_sub,mean_sum,expect_const_mul,
      expect_constant,hab,hl,hr,hb,hp,α,Slot.scale]

omit [Fintype H] [Fintype E] [DecidableEq U] [DecidableEq H] [DecidableEq V] in
theorem residual_iff (σ : Announcement U H V E) :
    (∀ t, D.residual o t σ = 0) ↔ Announced D o σ := by
  constructor
  · intro h
    have hc (v : V) (d : Bool) :
        weights (σ B) (some (slot v d)) = weights (σ (P o)) (slot v d) :=
      sub_eq_zero.mp (h (.copy v d))
    have he : right o σ = left σ := by
      funext v
      rw [right,left,hc]
    refine ⟨hc,fun v => sub_eq_zero.mp (h (.pair v)), fun k => sub_eq_zero.mp (h (.markB k)),
      fun k i => sub_eq_zero.mp (h (.markP k i)),fun k => sub_eq_zero.mp (h (.simplex k)),
      fun k i => sub_eq_zero.mp (h (.share k i)),?_,?_⟩
    · intro k
      rw [mul_sub,mul_one]
      exact sub_eq_zero.mp (h (.counter k))
    · intro e
      simpa only [residual,he,Quadratic.eval] using h (.equation e)
  · intro h t
    cases t with
    | copy v d => exact sub_eq_zero.mpr (h.copy v d)
    | pair v => exact sub_eq_zero.mpr (h.pair v)
    | markB k => exact sub_eq_zero.mpr (h.markB k)
    | markP k i => exact sub_eq_zero.mpr (h.markP k i)
    | simplex k => exact sub_eq_zero.mpr (h.simplex k)
    | share k i => exact sub_eq_zero.mpr (h.share k i)
    | counter k => simp only [residual,h.counter,mul_sub,mul_one,sub_self]
    | equation e => simpa only [residual,h.same,Quadratic.eval] using h.equations e

end System

end KFOL.Rounds.Game.Predicates
