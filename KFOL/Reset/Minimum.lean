module

public import KFOL.Reset.Basis
public import KFOL.Equational.Rooted.Single

/-! # The least number of equations for reset -/

@[expose] public section

namespace KFOL.Reset

open Equational Rooted

variable {R V : Type*}

def product : Product Symbol where
  port := fun {_} f => match f with | .reset => 1
  term := Term.step (.var false) (.var true)
  right := rfl

theorem product_root (p : Reset.Term V) : root product.port p = p.root := by
  induction p using Term.induction_reset with
  | var => rfl
  | step _ _ _ ih => exact ih

theorem only_iff (p : Reset.Term V) (j : V) :
    Only j p ↔ ∀ i, p.Selected Set.univ i → i = j := by
  induction p with
  | var i => simp [Only]
  | @func k f a ih =>
    cases f
    simp only [Only, Term.Selected, Set.mem_univ, true_and, Fin.forall_fin_two,ih]
    exact ⟨fun h i t => t.elim (h.2 i) (h.1 i),
      fun h => ⟨fun i t => h i (.inr t),fun i t => h i (.inl t)⟩⟩

/-- A finite basis of two equations exists, and every finite basis has
at least two members. -/
theorem minimum_count (three : Fin 3 ↪ R) :
    letI := structureOf (WinnerSet.reset (Role := R))
    Minimum Symbol (WinnerSet R) 2 := by
  let _ := structureOf (WinnerSet.reset (Role := R))
  let eqv : Op Symbol ≃ Unit :=
    ⟨fun _ => (),fun _ => ⟨_,.reset⟩,by rintro ⟨_,f⟩; cases f; rfl,fun _ => rfl⟩
  let _ := Finite.of_equiv Unit eqv.symm
  have law := winnerSet_laws R
  have laws : product.Laws (WinnerSet R) := by
    refine ⟨?_,law.repeat_right,law.left_comm,?_⟩
    · intro k f x
      cases f
      exact law.idem x
    · intro k f a
      cases f
      exact law.repeat_right _ _
  have pres : Preserves product.port (WinnerSet R) := by
    intro e h
    rw [product_root,product_root]
    have eq := Term.selected_iff_of_chain_eq e.lhs e.rhs three (fun v _ => h v) ∅ (Term.root e.lhs)
    exact (Term.selected_empty _ _).mp (eq.mp (Term.selected_root _ _))
  have reg : Regular Symbol (WinnerSet R) := by
    intro e h j
    rw [only_iff,only_iff]
    have eq := Term.selected_iff_of_chain_eq e.lhs e.rhs three (fun v _ => h v) Set.univ
    simp only [eq]
  have result := minimum laws pres (hasFiniteBasis three) (.inr ⟨reg,2,le_rfl,⟨.reset⟩⟩)
  rwa [Nat.card_congr eqv,Nat.card_eq_fintype_card,Fintype.card_unit] at result

end KFOL.Reset
