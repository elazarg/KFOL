module

public import KFOL.Rounds.Size.Response

/-! # Two-by-two stages with no pure equilibrium

Every tie leads to a pure equilibrium. If no cell is an equilibrium, the
strict comparisons alternate around the table. Both marginals are then
uniquely determined by the two indifferences.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory GameTheory.Math.Probability PairGate Scalar

universe u
variable {R : Type u}

def Cycle (i j : R) (q l r b : PMF R) : Prop :=
  weights l i < weights q i ∧ weights r i < weights b i ∧
  weights q j < weights r j ∧ weights b j < weights l j

def Alternates (i j : R) (q l r b : PMF R) : Prop :=
  Cycle i j q l r b ∨ Cycle i j r b q l

theorem pure_or_cycle (i j : R) (q l r b : PMF R) :
    (weights l i ≤ weights q i ∧ weights r j ≤ weights q j) ∨
    (weights q i ≤ weights l i ∧ weights b j ≤ weights l j) ∨
    (weights b i ≤ weights r i ∧ weights q j ≤ weights r j) ∨
    (weights r i ≤ weights b i ∧ weights l j ≤ weights b j) ∨
    Alternates i j q l r b := by
  by_cases u : weights l i ≤ weights q i
  · by_cases v : weights r j ≤ weights q j
    · exact .inl ⟨u,v⟩
    by_cases w : weights b i ≤ weights r i
    · exact .inr (.inr (.inl ⟨w,(lt_of_not_ge v).le⟩))
    by_cases x : weights l j ≤ weights b j
    · exact .inr (.inr (.inr (.inl ⟨(lt_of_not_ge w).le,x⟩)))
    by_cases y : weights q i ≤ weights l i
    · exact .inr (.inl ⟨y,(lt_of_not_ge x).le⟩)
    exact .inr (.inr (.inr (.inr (.inl
      ⟨lt_of_not_ge y,lt_of_not_ge w,lt_of_not_ge v,lt_of_not_ge x⟩))))
  by_cases v : weights b j ≤ weights l j
  · exact .inr (.inl ⟨(lt_of_not_ge u).le,v⟩)
  by_cases w : weights r i ≤ weights b i
  · exact .inr (.inr (.inr (.inl ⟨w,(lt_of_not_ge v).le⟩)))
  by_cases x : weights q j ≤ weights r j
  · exact .inr (.inr (.inl ⟨(lt_of_not_ge w).le,x⟩))
  exact .inr (.inr (.inr (.inr (.inr
    ⟨lt_of_not_ge w,lt_of_not_ge u,lt_of_not_ge x,lt_of_not_ge v⟩))))

namespace Alternates
variable {i j : R} {q l r b : PMF R}

private theorem swap (t x y : ℝ) : avg (1-t) y x = avg t x y := by unfold avg; ring

theorem indifferent (cyc : Alternates i j q l r b) {x y : ℝ}
    (row : Best x (avg y (weights q i) (weights r i)) (avg y (weights l i) (weights b i)))
    (col : Best y (avg x (weights q j) (weights l j)) (avg x (weights r j) (weights b j))) :
    avg y (weights q i) (weights r i) = avg y (weights l i) (weights b i) ∧
    avg x (weights q j) (weights l j) = avg x (weights r j) (weights b j) := by
  rcases cyc with ⟨a,c,e,g⟩ | ⟨a,c,e,g⟩
  · exact (strict_cycle row col a c e g).2.2.2.2
  have row' : Best x (avg (1-y) (weights r i) (weights q i))
      (avg (1-y) (weights b i) (weights l i)) := by rw [swap,swap]; exact row
  have col' : Best (1-y) (avg x (weights r j) (weights b j))
      (avg x (weights q j) (weights l j)) := by
    refine ⟨sub_nonneg.mpr col.hi,sub_le_self _ col.lo,?_,?_⟩
    · rw [swap]; exact col.second
    · rw [swap]; exact col.first
  obtain ⟨u,v⟩ := (strict_cycle row' col' a c e g).2.2.2.2
  rw [swap,swap] at u
  exact ⟨u,v.symm⟩

theorem row_ne (cyc : Alternates i j q l r b) :
    weights q i + weights b i - weights r i - weights l i ≠ 0 := by
  rcases cyc with ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ <;> linarith

theorem col_ne (cyc : Alternates i j q l r b) :
    weights q j + weights b j - weights l j - weights r j ≠ 0 := by
  rcases cyc with ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ <;> linarith

theorem probability {a b c d x : ℝ} (hne : a+d-b-c ≠ 0)
    (e : avg x a b = avg x c d) : x = (d-b)/(a+d-b-c) := by
  apply (eq_div_iff hne).mpr
  unfold avg at e
  linarith

variable [Fintype R] [DecidableEq R] {ij : i ≠ j} {μ ν : Profile2 i j}

theorem rates (cyc : Alternates i j q l r b)
    (hn : IsNash (stageForm (binarySizes i j) (table i j ij q l r b)).mixed
      (euPreference (fun winner a => winnerPayoff id a winner)) μ) :
    zeroProbability μ i = (weights b j - weights l j) /
      (weights q j + weights b j - weights l j - weights r j) ∧
    zeroProbability μ j = (weights b i - weights r i) /
      (weights q i + weights b i - weights r i - weights l i) := by
  obtain ⟨row,col⟩ := best_responses hn
  obtain ⟨p,t⟩ := cyc.indifferent row col
  exact ⟨probability cyc.col_ne t,probability cyc.row_ne p⟩

theorem unique (cyc : Alternates i j q l r b)
    (hn : IsNash (stageForm (binarySizes i j) (table i j ij q l r b)).mixed
      (euPreference (fun winner a => winnerPayoff id a winner)) μ)
    (hn' : IsNash (stageForm (binarySizes i j) (table i j ij q l r b)).mixed
      (euPreference (fun winner a => winnerPayoff id a winner)) ν) :
    (independentProduct μ).bind (table i j ij q l r b) =
      (independentProduct ν).bind (table i j ij q l r b) := by
  apply weights_injective
  funext w
  rw [coordinate,coordinate,(cyc.rates hn).1,(cyc.rates hn).2,
    (cyc.rates hn').1,(cyc.rates hn').2]

end Alternates
end KFOL.Rounds.Game.Size
