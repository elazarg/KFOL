module

public import KFOL.Rounds.Coordination

/-! # Additive coordinates for coordination games

For two deciding players `i,j` and the winner `k` of a mismatch, translate the
winner law by the point mass at `k`, then divide by the product of the deciding
players' shares. This change of coordinates records every player, also when
the game has more than three roles.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering
open GameTheory.Math.Probability

universe u
variable {R : Type u}

/-- Both deciding players receive a positive share. -/
def Positive (i j : R) (p : PMF R) : Prop := 0 < weights p i ∧ 0 < weights p j

/-- Exactly the two cases on which the change of coordinates will be used. -/
def Eligible (i j k : R) (p : PMF R) : Prop := p = PMF.pure k ∨ Positive i j p

/-- The mismatch law becomes zero. For a positive law the entries at the
deciding players are the reciprocals of one another's shares. -/
def transform (i j k : R) (p : PMF R) (a : R) : ℝ :=
  (weights p a - weights (PMF.pure k) a) / (weights p i * weights p j)

@[simp] theorem transform_pure (i j k : R) : transform i j k (PMF.pure k) = 0 := by
  funext a
  simp [transform]

variable {i j k : R} {p q : PMF R}

theorem transform_first (ik : i ≠ k) (jk : j ≠ k) (hp : Eligible i j k p) :
    transform i j k p i = (weights p j)⁻¹ := by
  rcases hp with rfl | hp
  · simp [weights,jk]
  · have iz : weights (PMF.pure k) i = 0 := by simp [weights,ik]
    rw [transform, iz, sub_zero]
    have hi := hp.1
    have hj := hp.2
    field_simp

theorem transform_second (ik : i ≠ k) (jk : j ≠ k) (hp : Eligible i j k p) :
    transform i j k p j = (weights p i)⁻¹ := by
  rcases hp with rfl | hp
  · simp [weights,ik]
  · have jz : weights (PMF.pure k) j = 0 := by simp [weights,jk]
    rw [transform, jz, sub_zero]
    have hi := hp.1
    have hj := hp.2
    field_simp

/-- Recover the law, including the empty family via the zero vector. -/
theorem recover (ik : i ≠ k) (jk : j ≠ k) (hp : Eligible i j k p) (a : R) :
    weights p a = weights (PMF.pure k) a +
      transform i j k p a * (transform i j k p j)⁻¹ * (transform i j k p i)⁻¹ := by
  rcases hp with rfl | hp
  · simp
  rw [transform_first ik jk (.inr hp), transform_second ik jk (.inr hp), inv_inv, inv_inv,
      transform]
  have hi := hp.1
  have hj := hp.2
  field_simp
  ring

theorem transform_injective (ik : i ≠ k) (jk : j ≠ k)
    (hp : Eligible i j k p) (hq : Eligible i j k q)
    (e : transform i j k p = transform i j k q) : p = q := by
  apply weights_injective
  funext a
  rw [recover ik jk hp a, recover ik jk hq a, e]

end KFOL.Rounds.Game.Filtering
