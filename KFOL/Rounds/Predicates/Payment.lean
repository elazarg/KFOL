module

public import KFOL.Rounds.Predicates.Marks

/-! # Mark payments and announced coordinates

The parameters are normalized so that a positive slot for a variable z
has mass 4αz. No condition on the probability of an unreached hole is
needed in the payoff calculation.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison

universe u
variable {U H V T : Type u}

/-- Slot labels for the B-coordinate, the scaled shares of the remaining
players, and the scaled complement of the observer share. -/
structure Labels (U H V : Type u) where
  beta : H → V
  share : H → U → V
  counter : H → V

abbrev Laws (U H : Type u) := H → PMF (Actor U)

/-- A projection of the announcements onto exactly the slots used in payments. -/
structure Recorded (o : U) (L : Labels U H V) (α : ℝ) (σ : Strategy U H V T)
    (s : ℝ) (z : Laws U H) : Prop where
  markB (h : H) : weights (σ B) (some (mark h)) = α * s
  markP (h : H) (i : U) : weights (σ (P i)) (mark h) = α
  trueB (h : H) : weights (σ (P o)) (slot (L.beta h) true) = 4 * α * weights (z h) B
  falseB (h : H) : weights (σ (P o)) (slot (L.beta h) false) = 4 * α * (1 - weights (z h) B)
  share (h : H) (i : U) :
    weights (σ B) (some (slot (L.share h i) true)) = 4 * α * (s * weights (z h) (P i))
  counter (h : H) :
    weights (σ B) (some (slot (L.counter h) true)) = 4 * α * (s * (1 - weights (z h) (P o)))

variable [Fintype U] [DecidableEq U] [DecidableEq H] [DecidableEq V]

/-- Conditional changes when B marks h. The observer's own mark triggers
the hole. The two beta slots trigger the 1/16 and 5/16 payments. -/
def changeB (L : Labels U H V) (q : Laws U H) (h : H) (m : Move H V) : ℝ :=
  (weights (q h) B - 1 / 4) * atom (mark h) m -
    (3 / 16) * atom (slot (L.beta h) true) m + (1 / 16) * atom (slot (L.beta h) false) m

/-- Conditional changes when i marks h. B's corresponding slot cancels
the quarter, while B's own mark triggers the hole. -/
def changeP (L : Labels U H V) (q : Laws U H) (h : H) (i : U) (m : Option (Move H V)) : ℝ :=
  weights (q h) (P i) * atom (some (mark h)) m -
    (1 / 4) * atom (some (slot (L.share h i) true)) m

/-- Pure-cell payment rules used at acceptance. -/
structure Payments (o : U) (L : Labels U H V) (p : Stage U H V T)
    (b : Reference U H V) (q : Laws U H) [Fintype H] : Prop where
  observer (x : Tuple U H V T) : Normal x → ref b (P o) x = ∑ h, 1 / 4 *
    (atom (some (slot (L.share h o) true)) (x B) + atom (some (slot (L.counter h) true)) (x B))
  markB (h : H) (x : Tuple U H V T) : Normal x →
    response p B (some (mark h)) x = ref b B x + block o h (fun _ => 1) (changeB L q h) x
  markP (h : H) (i : U) (x : Tuple U H V T) : Normal x →
    response p (P i) (mark h) x = ref b (P i) x +
      block i h (changeP L q h i) (fun _ => 1) x
  otherB (m : Move H V) (hm : ∀ h, m ≠ mark h) (x : Tuple U H V T) : Normal x →
    response p B (some m) x = ref b B x
  otherP (i : U) (m : Move H V) (hm : ∀ h, m ≠ mark h) (x : Tuple U H V T) : Normal x →
    response p (P i) m x = ref b (P i) x

variable [Fintype H] [Fintype V] [Fintype T]
variable {o : U} {L : Labels U H V} {α s : ℝ} {σ : Strategy U H V T} {z : Laws U H}
variable {p : Stage U H V T} {b : Reference U H V} {q : Laws U H}

namespace Recorded

variable (D : Recorded o L α σ s z)
include D

omit [DecidableEq H] [DecidableEq V] [Fintype H] [Fintype V] [Fintype T] in
theorem simultaneous (h : H) (i : U) :
    (∏ j ∈ Finset.univ.erase i, weights (σ (P j)) (mark h)) = α ^ (Fintype.card U - 1) := by
  simp only [D.markP, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ]

omit [Fintype U] [DecidableEq U] [Fintype T] in
theorem differenceB (h : H) :
    expect (σ (P o)) (changeB L q h) = α * (weights (q h) B - weights (z h) B) := by
  unfold changeB
  simp only [mean_add,mean_sub,expect_const_mul,mean_atom,D.markP,D.trueB,D.falseB]
  ring

omit [Fintype U] [DecidableEq U] [Fintype T] in
theorem differenceP (h : H) (i : U) :
    expect (σ B) (changeP L q h i) = α * s * (weights (q h) (P i) - weights (z h) (P i)) := by
  unfold changeP
  simp only [mean_sub,expect_const_mul,mean_atom,D.markB,D.share]
  ring

end Recorded

namespace Payments

variable (C : Payments o L p b q) (D : Recorded o L α σ s z) (hn : Agree σ)
include C D hn

theorem observer_value :
    benchmark b σ (P o) = Fintype.card H * α * s := by
  have he (a : Option (Move H V)) :
      (expect (independentProduct σ) fun x => atom a (x B)) = weights (σ B) a :=
    (mean_coord σ B (atom a)).trans (mean_atom (σ B) a)
  unfold benchmark
  rw [expect_congr_on_support (fun x hx => C.observer x (hn x hx)),mean_sum]
  simp only [expect_const_mul, mean_add, he, D.share, D.counter]
  have h (r : ℝ) : 1 / 4 * (4 * α * (s * r) + 4 * α * (s * (1 - r))) = α * s := by ring
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [mul_assoc]

theorem advantageB (h : H) :
    value p σ B (some (mark h)) - benchmark b σ B =
      α ^ (Fintype.card U - 1) * α * (weights (q h) B - weights (z h) B) := by
  have he := expect_congr_on_support (μ := independentProduct σ)
    (fun x hx => C.markB h x (hn x hx))
  rw [mean_add,mean_block,expect_constant,D.differenceB,D.simultaneous] at he
  unfold value gain benchmark
  rw [he]
  ring

theorem advantageP (h : H) (i : U) :
    value p σ (P i) (mark h) - benchmark b σ (P i) =
      α ^ (Fintype.card U - 1) * α * s * (weights (q h) (P i) - weights (z h) (P i)) := by
  have he := expect_congr_on_support (μ := independentProduct σ)
    (fun x hx => C.markP h i x (hn x hx))
  rw [mean_add,mean_block,expect_constant,D.differenceP,D.simultaneous] at he
  unfold value gain benchmark
  rw [he]
  ring

end Payments

end KFOL.Rounds.Game.Predicates
