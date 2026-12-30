module

public import KFOL.Equational.FiniteTables
public import KFOL.Owner.Several.Lower
public import KFOL.Owner.Several.Separation

/-! # Exact variable bounds with any nonempty set of guarded owners -/

@[expose] public section

namespace KFOL.Owner.Several

open Equational

variable {D R : Type*} [Fintype R] (ι : D ↪ R)

open scoped Classical in
/-- The variable count depends on whether two players lack guards. -/
noncomputable def width (ι : D ↪ R) :=
  if TwoOutside ι then 5 else 2 * Fintype.card R + 2

theorem five_le (three : Fin 3 ↪ R) : 5 ≤ width ι := by
  have h := Fintype.card_le_of_injective three three.injective
  rw [Fintype.card_fin] at h
  unfold width
  split <;> omega

variable [Fintype D]

def symbols (D : Type*) : (Σ k, Symbol D k) ≃ Option D where
  toFun := fun ⟨_,f⟩ => match f with
    | .reset => none
    | .guarded j => some j
  invFun
    | none => ⟨2,.reset⟩
    | some j => ⟨3,.guarded j⟩
  left_inv := by rintro ⟨k,f⟩; cases f <;> rfl
  right_inv := by intro i; cases i <;> rfl

theorem finite_signature (D : Type*) [Fintype D] : Finite (Σ k, Symbol D k) :=
  Finite.of_equiv (Option D) (symbols D).symm

theorem upper [Nonempty D] (three : Fin 3 ↪ R) :
    letI := (players ι).model
    ∃ T : Theory (Symbol D), T.Finite ∧ IsBasis (WinnerSet R) T ∧ HasVariableBound T (width ι) := by
  classical
  let _ := (players ι).model
  let _ := finite_signature D
  let T := Tables.theory (Symbol D) (WinnerSet R) (width ι)
  refine ⟨T,Tables.finite _ _ _,?_,Tables.bound _ _ _⟩
  intro e
  refine ⟨fun valid => ?_,fun h => h.sound _ (Tables.models _ _ _)⟩
  apply derives_of_valid_in_models
  intro M str _ hm v
  have transfer : Transfers (players ι) (ops D M) (width ι) := by
    intro a ha hv u
    change (ops D M).eval u a.lhs = (ops D M).eval u a.rhs
    rw [eval_ops, eval_ops]
    exact (Tables.derive _ _ _ _ ha hv).sound M hm u
  have large : ¬TwoOutside ι → 2 * Fintype.card R + 2 ≤ width ι :=
    fun h => by simp [width,h]
  obtain ⟨j⟩ := ‹Nonempty D›
  have eq := transfer.complete (five_le ι three) large three j e.lhs e.rhs valid v
  rwa [eval_ops, eval_ops] at eq

theorem lower [Nonempty D] (three : Fin 3 ↪ R) (T : Theory (Symbol D)) (n : ℕ) :
    letI := (players ι).model
    IsBasis (WinnerSet R) T → HasVariableBound T n → width ι ≤ n := by
  classical
  let _ := (players ι).model
  intro basis bound
  by_contra small
  unfold width at small
  split at small
  · rename_i two
    obtain ⟨j⟩ := ‹Nonempty D›
    exact Five.lower j ι three two T basis fun e he => (bound e he).trans (by omega)
  · rename_i few
    have missing : ∃ s, ∀ x, x ≠ s → x ∈ Set.range ι := by
      by_cases all : Function.Surjective ι
      · exact ⟨three 0,fun x _ => all x⟩
      obtain ⟨s,hs⟩ := not_forall.mp all
      exact ⟨s,fun x ne => Classical.byContradiction (fun hx => few ⟨x,s,hx,hs,ne⟩)⟩
    obtain ⟨s,hs⟩ := missing
    exact Paired.lower ι s three hs T basis fun e he => (bound e he).trans (by omega)

/-- The upper bound has a finite witness. The lower bound includes infinite
theories and counts only variables actually appearing in each equation. -/
theorem sharp [Nonempty D] (three : Fin 3 ↪ R) :
    letI := (players ι).model
    (∃ T : Theory (Symbol D), T.Finite ∧ IsBasis (WinnerSet R) T ∧ HasVariableBound T (width ι)) ∧
      ∀ (T : Theory (Symbol D)) n, IsBasis (WinnerSet R) T → HasVariableBound T n → width ι ≤ n :=
  ⟨upper ι three, lower ι three⟩

end KFOL.Owner.Several
