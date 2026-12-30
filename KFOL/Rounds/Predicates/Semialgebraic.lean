module

public import KFOL.Rounds.Predicates.Connectives

/-! # Semialgebraic predicates over the rationals

Polynomials are generated from rational constants and coordinates by
addition and multiplication. The predicate grammar is closed under all
finite Boolean combinations of weak and strict sign tests. These are
propositions on the denoted functions, independent of a choice of syntax.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates

universe u
variable {I : Type u}

/-- The rational polynomial functions in the displayed coordinates. -/
inductive Polynomial : ((I → ℝ) → ℝ) → Prop where
  | constant (r : ℚ) : Polynomial (fun _ => (r : ℝ))
  | input (i : I) : Polynomial (fun x => x i)
  | add {f g} : Polynomial f → Polynomial g → Polynomial (fun x => f x + g x)
  | mul {f g} : Polynomial f → Polynomial g → Polynomial (fun x => f x * g x)

/-- The finite Boolean closure of polynomial inequalities. -/
inductive Semialgebraic : ((I → ℝ) → Prop) → Prop where
  | weak {f} : Polynomial f → Semialgebraic (fun x => 0 ≤ f x)
  | strict {f} : Polynomial f → Semialgebraic (fun x => 0 < f x)
  | both {S T} : Semialgebraic S → Semialgebraic T → Semialgebraic (fun x => S x ∧ T x)
  | either {S T} : Semialgebraic S → Semialgebraic T → Semialgebraic (fun x => S x ∨ T x)
  | compl {S} : Semialgebraic S → Semialgebraic (fun x => ¬S x)

namespace Polynomial

variable {f g : (I → ℝ) → ℝ}

theorem neg (hf : Polynomial f) : Polynomial (fun x => -f x) := by
  simpa only [Rat.cast_neg,Rat.cast_one,neg_one_mul] using (constant (-1)).mul hf

theorem sub (hf : Polynomial f) (hg : Polynomial g) : Polynomial (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem zero : Polynomial (I := I) (fun _ => 0) := by
  simpa only [Rat.cast_zero] using (constant (I := I) 0)

theorem one : Polynomial (I := I) (fun _ => 1) := by
  simpa only [Rat.cast_one] using (constant (I := I) 1)

theorem pow (hf : Polynomial f) (n : ℕ) : Polynomial (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (one (I := I))
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem arithmetic [Fintype I] (hf : Polynomial f) : Arithmetic f := by
  induction hf with
  | constant r => exact Arithmetic.rational r
  | input i => exact Arithmetic.input i
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh

end Polynomial

namespace Semialgebraic

variable {f g : (I → ℝ) → ℝ} {S : (I → ℝ) → Prop}

theorem le (hf : Polynomial f) (hg : Polynomial g) : Semialgebraic (fun x => f x ≤ g x) := by
  simpa only [sub_nonneg] using weak (hg.sub hf)

theorem lt (hf : Polynomial f) (hg : Polynomial g) : Semialgebraic (fun x => f x < g x) := by
  simpa only [sub_pos] using strict (hg.sub hf)

theorem eq (hf : Polynomial f) (hg : Polynomial g) : Semialgebraic (fun x => f x = g x) := by
  simpa only [le_antisymm_iff] using (le hf hg).both (le hg hf)

theorem questions [Fintype I] (h : Semialgebraic S) :
    Question S ∧ Question (fun x => ¬S x) := by
  induction h with
  | weak hf =>
    refine ⟨Question.weak hf.arithmetic,?_⟩
    simpa only [neg_pos,not_le] using Question.strict hf.neg.arithmetic
  | strict hf =>
    refine ⟨Question.strict hf.arithmetic,?_⟩
    simpa only [neg_nonneg,not_lt] using Question.weak hf.neg.arithmetic
  | both _ _ ih jh =>
    refine ⟨ih.1.both jh.1,?_⟩
    simpa only [not_and_or] using ih.2.either jh.2
  | either _ _ ih jh =>
    refine ⟨ih.1.either jh.1,?_⟩
    simpa only [not_or] using ih.2.both jh.2
  | compl _ ih => exact ⟨ih.2,by simpa only [not_not] using ih.1⟩

end Semialgebraic

end KFOL.Rounds.Game.Predicates
