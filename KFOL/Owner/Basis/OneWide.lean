module

public import KFOL.Owner.Basis.Compact

/-! # A single identity above four variables

Keep the first two equations, replace splitting by its same-root and
one-sided instances, and retain the last equation unchanged. -/

@[expose] public section

namespace KFOL.Owner.FiniteBasis.Compact

universe u

/-- The two instances of splitting can each omit one variable. -/
def narrowEquation (i : Fin 4) : Equational.Identity (Symbol Unit) :=
  let r : Term Unit (Fin 5) := .var 0
  let a : Term Unit (Fin 5) := .var 1
  let b : Term Unit (Fin 5) := .var 2
  let u : Term Unit (Fin 5) := .var 3
  let v : Term Unit (Fin 5) := .var 4
  let f := Term.step (Role := Unit) (Var := Fin 5)
  let h := Term.guarded (Var := Fin 5) ()
  let join := fun x y => f (f x r) (f y r)
  let pair : Term Unit (Fin 5) × Term Unit (Fin 5) := match i.val with
    | 0 => ((equation 0).lhs, (equation 0).rhs)
    | 1 => ((equation 1).lhs, (equation 1).rhs)
    | 2 => (h r (f u a) (f v a), join (h r a (f u a)) (h r (f v a) a))
    | _ => (h r (f u a) b, join (h r b (f u a)) (h r b a))
  ⟨5, pair.1, pair.2⟩

def narrow : Equational.Theory (Symbol Unit) := Set.range narrowEquation

theorem narrow_bound : Equational.HasVariableBound narrow 4 := by
  rintro e ⟨i, rfl⟩
  exact (show ∀ j : Fin 4, (narrowEquation j).variableCount ≤ 4 from by decide) i

theorem full_count : (equation 3).variableCount = 5 := by decide

theorem models_nine_insert {M : Type u} [(Equational.language (Symbol Unit)).Structure M]
    (hm : Equational.Models (insert (equation 3) narrow) M) : Equational.Models Nine.theory M := by
  have base (i : Fin 4) := hm (narrowEquation i) (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have U (x : M) : Two.padF (resetOperation M) (guardedOperation M) x x = x := by
    simpa [narrowEquation, equation, Two.padF] using base 0 (fun _ => x)
  have P : Padded (resetOperation M) (guardedOperation M) := by
    intro r b c t
    simpa [narrowEquation, equation, Two.padF, Two.padH] using base 1 ![r, r, b, t, c]
  obtain ⟨idem, diag, project⟩ := unpad _ _ U P
  apply Nine.models_iff.mpr
  apply Laws.recover
  refine ⟨idem, diag, project, ?_, ?_, ?_⟩
  · intro r a t c
    simpa [narrowEquation] using base 2 ![r, a, a, t, c]
  · intro r a b t
    simpa [narrowEquation] using base 3 ![r, a, b, t, b]
  · intro r a b c t
    simpa [equation] using hm (equation 3) (Set.mem_insert ..) ![r, a, b, t, c]

theorem models_four_insert :
    letI := fourStructure (Role := Unit)
    Equational.Models (insert (equation 3) narrow) Four := by
  let _ := fourStructure (Role := Unit)
  have base : Equational.Models theory Four := models_four
  have L := Nine.models_iff.mp Nine.models_four
  intro e he
  rcases Set.mem_insert_iff.mp he with rfl | ⟨i, rfl⟩
  · exact base (equation 3) ⟨3, rfl⟩
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · exact base (equation 0) ⟨0, rfl⟩
  · exact base (equation 1) ⟨1, rfl⟩
  · intro v
    change Fin 5 → Four at v
    simpa [narrowEquation, equation] using
      base (equation 2) ⟨2, rfl⟩ ![v 0, v 1, v 1, v 3, v 4]
  · intro v
    change Fin 5 → Four at v
    simpa [narrowEquation, equation, L.idem] using
      base (equation 2) ⟨2, rfl⟩ ![v 0, v 1, v 2, v 3, v 2]

theorem insert_isBasis :
    letI := fourStructure (Role := Unit)
    Equational.IsBasis Four (insert (equation 3) narrow) := by
  let _ := fourStructure (Role := Unit)
  intro e
  constructor
  · intro hv
    apply Equational.derives_of_valid_in_models _ e.lhs e.rhs
    intro M _ _ hm v
    exact (((Nine.isBasis e).mp hv).sound M (models_nine_insert hm)) v
  · intro hd
    exact hd.sound Four models_four_insert

theorem insert_isBasis_winnerSet {Role : Type u} (three : Fin 3 ↪ Role)
    (owner observer : Role) (ho : observer ≠ owner) :
    letI := oneOwnerStructure owner
    Equational.IsBasis (WinnerSet Role) (insert (equation 3) narrow) := by
  intro e
  exact (winnerSet_holds_iff_four three owner observer ho e).trans (insert_isBasis e)

end KFOL.Owner.FiniteBasis.Compact
