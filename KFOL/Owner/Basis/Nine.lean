module

public import KFOL.Owner.Basis.NineLaws

/-! # Nine equations of width five for one guarded owner

Delete the expansion law from the ten-equation family. Every model still
satisfies all thirty-six equations used by word normalization.
-/

@[expose] public section
namespace KFOL.Owner.FiniteBasis.Nine

universe u

/-- The retained positions in the ten-equation list, indexed from zero. -/
def positions : Fin 9 → Fin 10 := ![0, 1, 2, 4, 5, 6, 7, 8, 9]

/-- The nine equations in their displayed order. -/
def equation (i : Fin 9) : Equational.Identity (Symbol Unit) := Ten.equation (positions i)

def theory : Equational.Theory (Symbol Unit) := Set.range equation

theorem equation_injective : Function.Injective equation :=
  Ten.equation_injective.comp (show Function.Injective positions from by decide)

theorem theory_ncard : theory.ncard = 9 := by
  rw [theory, Set.ncard_range_of_injective equation_injective, Nat.card_fin]

theorem subset_ten : theory ⊆ Ten.theory := by
  rintro e ⟨i, rfl⟩
  exact ⟨positions i, rfl⟩

theorem variable_bound : Equational.HasVariableBound theory 5 :=
  fun e he => Ten.variable_bound e (subset_ten he)

theorem models_iff {M : Type u} [(Equational.language (Symbol Unit)).Structure M] :
    Equational.Models theory M ↔ Laws (resetOperation M) (guardedOperation M) := by
  constructor
  · intro hm
    constructor
    · intro r
      simpa [Ten.equation] using hm (Ten.equation 0) ⟨0, rfl⟩ ![r, r, r, r, r]
    · intro r a b
      simpa [Ten.equation] using hm (Ten.equation 1) ⟨1, rfl⟩ ![r, a, b, r, r]
    · intro r a
      simpa [Ten.equation] using hm (Ten.equation 2) ⟨2, rfl⟩ ![r, a, r, r, r]
    · intro r a b u v
      simpa [Ten.equation] using hm (Ten.equation 4) ⟨3, rfl⟩ ![r, a, b, u, v]
    · intro r a b u
      simpa [Ten.equation] using hm (Ten.equation 5) ⟨4, rfl⟩ ![r, a, b, u, r]
    · intro r a b u v
      simpa [Ten.equation] using hm (Ten.equation 6) ⟨5, rfl⟩ ![r, a, b, u, v]
    · intro r b u
      simpa [Ten.equation] using hm (Ten.equation 7) ⟨6, rfl⟩ ![r, r, b, u, r]
    · intro r a b u
      simpa [Ten.equation] using hm (Ten.equation 8) ⟨7, rfl⟩ ![r, a, b, u, r]
    · intro r u a b c
      simpa [Ten.equation] using hm (Ten.equation 9) ⟨8, rfl⟩ ![r, u, a, b, c]
  · intro L e he
    exact Ten.models_iff.mpr L.to_ten e (subset_ten he)

/-- Root expansion in every model of the other nine equations. -/
theorem models_ten {M : Type u} [(Equational.language (Symbol Unit)).Structure M]
    (hm : Equational.Models theory M) : Equational.Models Ten.theory M :=
  Ten.models_iff.mpr (models_iff.mp hm).to_ten

theorem models_old {M : Type u} [(Equational.language (Symbol Unit)).Structure M]
    (hm : Equational.Models theory M) : Equational.Models FiniteBasis.theory M :=
  Ten.models_old (models_ten hm)

theorem models_five {M : Type u} [(Equational.language (Symbol Unit)).Structure M]
    (hm : Equational.Models theory M) : Equational.Models fiveVariableTheory M :=
  Ten.models_five (models_ten hm)

theorem models_four :
    letI := fourStructure (Role := Unit); Equational.Models theory Four := by
  intro e he
  exact Ten.models_four e (subset_ten he)

/-- Nine native equations suffice over arbitrary algebras. -/
theorem isBasis :
    letI := fourStructure (Role := Unit); Equational.IsBasis Four theory := by
  let _ := fourStructure (Role := Unit)
  intro e
  constructor
  · intro hv
    apply Equational.derives_of_valid_in_models theory e.lhs e.rhs
    intro M _ _ hm v
    exact (((Ten.isBasis e).mp hv).sound M (models_ten hm)) v
  · intro hd
    exact hd.sound Four models_four

/-- The basis transfers unchanged to the one-owner winner-set algebra. -/
theorem isBasis_winnerSet {Role : Type u} (three : Fin 3 ↪ Role)
    (owner observer : Role) (ho : observer ≠ owner) :
    letI := oneOwnerStructure owner; Equational.IsBasis (WinnerSet Role) theory := by
  intro e
  exact (winnerSet_holds_iff_four three owner observer ho e).trans (isBasis e)

end KFOL.Owner.FiniteBasis.Nine
