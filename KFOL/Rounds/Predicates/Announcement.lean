module

public import KFOL.Rounds.Predicates.Holes
public import KFOL.Rounds.Comparison.Quadratic

/-! # Quadratic announcement systems

The original cube variables include a distinguished signal and one
variable for every advertised probability. The checker also tests that
the advertised vectors are laws and validates the extra scaled slots
needed for the payments.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison

universe u
variable {U H V E T : Type u}

structure System (U H V E : Type u) where
  equations : E → Quadratic V
  signal : V
  coord : H → Actor U → V
  share : H → U → V
  counter : H → V

namespace System

variable (D : System U H V E)

def labels : Labels U H V :=
  ⟨fun h => D.coord h B,D.share,D.counter⟩

variable [Fintype V]

def admits (o : U) (s : ℝ) (z : Laws U H) : Prop :=
  ∃ a, Solution D.equations a ∧ a D.signal = s ∧
    (∀ h i, a (D.coord h i) = weights (z h) i) ∧
    (∀ h i, a (D.share h i) = s * weights (z h) (P i)) ∧
    ∀ h, a (D.counter h) = s * (1 - weights (z h) (P o))

end System

def α (V : Type u) [Fintype V] : ℝ := 1 / (8 * Fintype.card V)

theorem α_pos (V : Type u) [Fintype V] [Nonempty V] : 0 < α V :=
  one_div_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos))

theorem four_α (V : Type u) [Fintype V] : 4 * α V = 1 / Slot.scale V := by
  unfold α Slot.scale
  ring

variable [Fintype V]

def left (σ : Strategy U H V T) (v : V) : ℝ :=
  Slot.scale V * weights (σ B) (some (slot v true))

def right (o : U) (σ : Strategy U H V T) (v : V) : ℝ :=
  Slot.scale V * weights (σ (P o)) (slot v true)

variable [Fintype U]

/-- Exact equations checked by the signed test family. -/
structure Announced (D : System U H V E) (o : U) (σ : Strategy U H V T) : Prop where
  copy (v : V) (d : Bool) :
    weights (σ B) (some (slot v d)) = weights (σ (P o)) (slot v d)
  pair (v : V) : Slot.scale V *
    (weights (σ B) (some (slot v true)) + weights (σ B) (some (slot v false))) = 1
  markB (h : H) : weights (σ B) (some (mark h)) = α V * right o σ D.signal
  markP (h : H) (i : U) : weights (σ (P i)) (mark h) = α V
  simplex (h : H) : ∑ i, left σ (D.coord h i) = 1
  share (h : H) (i : U) : left σ (D.share h i) = left σ D.signal * right o σ (D.coord h (P i))
  counter (h : H) : left σ (D.counter h) = left σ D.signal * (1 - right o σ (D.coord h (P o)))
  equations (e : E) : (D.equations e).eval (left σ) = 0

namespace Announced

variable {D : System U H V E} {o : U} {σ : Strategy U H V T}
variable (X : Announced D o σ)
include X

theorem same : right o σ = left σ := by
  funext v
  rw [right,left,X.copy]

theorem cube : Slot.InCube (left σ) := by
  let : Nonempty V := ⟨D.signal⟩
  intro v
  have hs := (Slot.scale_pos V).le
  exact ⟨mul_nonneg hs ENNReal.toReal_nonneg,
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ENNReal.toReal_nonneg) hs).trans
      (X.pair v).le⟩

omit [Fintype U] X in
theorem true_slot (v : V) :
    weights (σ B) (some (slot v true)) = 4 * α V * left σ v := by
  let : Nonempty V := ⟨v⟩
  rw [four_α,left,one_div,inv_mul_cancel_left₀ (Slot.scale_pos V).ne']

theorem false_slot (v : V) :
    weights (σ B) (some (slot v false)) = 4 * α V * (1 - left σ v) := by
  let : Nonempty V := ⟨D.signal⟩
  rw [four_α,left,one_div,← div_eq_inv_mul,eq_div_iff (Slot.scale_pos V).ne']
  linarith [X.pair v]

theorem read :
    ∃ s z, D.admits o s z ∧ Recorded o D.labels (α V) σ s z := by
  have hs (h : H) : (fun i => left σ (D.coord h i)) ∈ simplexWeights (Actor U) :=
    mem_simplexWeights.mpr ⟨fun i => (X.cube _).1, X.simplex h⟩
  let z : Laws U H := fun h => PMF.ofSimplex (hs h)
  have he (h : H) (i : Actor U) : left σ (D.coord h i) = weights (z h) i :=
    (congrFun (PMF.ofSimplex_toReal (hs h)) i).symm
  have hw (h : H) (i : U) : left σ (D.share h i) = left σ D.signal * weights (z h) (P i) := by
    rw [X.share,X.same,he]
  have hc (h : H) : left σ (D.counter h) = left σ D.signal * (1 - weights (z h) (P o)) := by
    rw [X.counter,X.same,he]
  refine ⟨left σ D.signal,z,⟨left σ,⟨X.cube,X.equations⟩,rfl,he,hw,hc⟩,
    ⟨?_,X.markP,?_,?_,?_,?_⟩⟩
  · intro h
    rw [X.markB,X.same]
  · intro h
    rw [← X.copy,true_slot]
    simp only [System.labels,he]
  · intro h
    rw [← X.copy,X.false_slot]
    simp only [System.labels,he]
  · intro h i
    rw [true_slot]
    simp only [System.labels,hw]
  · intro h
    rw [true_slot]
    simp only [System.labels,hc]

end Announced

end KFOL.Rounds.Game.Predicates
