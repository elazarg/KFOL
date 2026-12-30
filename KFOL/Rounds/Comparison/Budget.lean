module

public import KFOL.Rounds.Comparison.Tickets

/-! # Winner lotteries for the three active roles -/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Comparison
open GameTheory.Math.Probability Seat

universe v
variable {R : Type v} {m : ℕ} {a b c : ℝ}

structure Budget (m : ℕ) (a b c : ℝ) : Prop where
  first : 0 ≤ a
  second : 0 ≤ b
  third : 0 ≤ c
  total : a + b + c = 1
  xgrid : Grid m a
  ygrid : Grid m b
  zgrid : Grid m c

namespace Budget

variable (D : Budget m a b c) (owner : Seat ↪ R) [Fintype R] [DecidableEq R]

def shares (owner : Seat ↪ R) (a b c : ℝ) (r : R) : ℝ :=
  (if owner row = r then a else 0) +
  (if owner col = r then b else 0) +
  (if owner judge = r then c else 0)

theorem simplex (D : Budget m a b c) :
    shares owner a b c ∈ simplexWeights R := by
  rw [mem_simplexWeights]
  constructor
  · intro r
    exact add_nonneg (add_nonneg (ite_nonneg D.first le_rfl) (ite_nonneg D.second le_rfl))
      (ite_nonneg D.third le_rfl)
  · simpa [shares, Finset.sum_add_distrib] using D.total

def pay (D : Budget m a b c) (owner : Seat ↪ R) : PMF R :=
  PMF.ofSimplex (simplex owner D)

theorem pay_weights (D : Budget m a b c) (r : R) :
    weights (D.pay owner) r = shares owner a b c r :=
  congrFun (PMF.ofSimplex_toReal (simplex owner D)) r

theorem pay_row (D : Budget m a b c) :
    weights (D.pay owner) (owner row) = a := by simp [pay_weights, shares]

theorem pay_col (D : Budget m a b c) :
    weights (D.pay owner) (owner col) = b := by simp [pay_weights, shares]

theorem pay_judge (D : Budget m a b c) :
    weights (D.pay owner) (owner judge) = c := by simp [pay_weights, shares]

theorem pay_outside (D : Budget m a b c) (r : R) (hr : r ∉ Set.range owner) :
    weights (D.pay owner) r = 0 := by
  have h (i : Seat) : owner i ≠ r := fun e => hr ⟨i,e⟩
  simp [pay_weights, shares, h]

theorem ticket (D : Budget m a b c) : Ticket owner m (D.pay owner) := by
  constructor
  · intro r
    by_cases h : r ∈ Set.range owner
    · obtain ⟨i,rfl⟩ := h
      cases i with
      | row => rw [pay_row]; exact D.xgrid
      | col => rw [pay_col]; exact D.ygrid
      | judge => rw [pay_judge]; exact D.zgrid
    · rw [pay_outside owner D r h]
      exact Grid.zero _
  · intro r hr hs
    have hp : 0 < weights (D.pay owner) r :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ r).mp hs) (PMF.apply_ne_top _ r)
    rw [pay_outside owner D r hr] at hp
    exact (lt_irrefl 0 hp).elim

end Budget

end KFOL.Rounds.Game.Comparison
