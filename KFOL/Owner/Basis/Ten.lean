module

public import KFOL.Owner.Basis.TenLaws

/-! # Ten equations of width five for one guarded owner

The displayed family uses only reset and the single owner's guarded choice.
Its soundness is checked on the four-element generator. The derivation in
`TenLaws` gives completeness over algebras of arbitrary cardinality.
-/

@[expose] public section

namespace KFOL.Owner.FiniteBasis.Ten

universe u

/-- B1 through B10, each written with five variable slots. In B10 the
slots are read in the order used in `exchangeAxiom`. -/
def equation (i : Fin 10) : Equational.Identity (Symbol Unit) :=
  let r : Term Unit (Fin 5) := .var 0
  let a : Term Unit (Fin 5) := .var 1
  let b : Term Unit (Fin 5) := .var 2
  let u : Term Unit (Fin 5) := .var 3
  let v : Term Unit (Fin 5) := .var 4
  let f := Term.step (Role := Unit) (Var := Fin 5)
  let h := Term.guarded (Var := Fin 5) ()
  let join := fun x y => f (f x r) (f y r)
  let action := fun x => h r (f x a) b
  let pair := match i.val with
    | 0 => (f r r, r)
    | 1 => (h r a b, h r b a)
    | 2 => (h r a a, f a r)
    | 3 => (h (f u r) a b, f (f u r) (h r a b))
    | 4 => (h r (f u a) (f v b), join (h r (f u a) b) (h r a (f v b)))
    | 5 => (f (h a u b) r, f (f (h r u b) a) r)
    | 6 => (action (join u v), join (action u) (action v))
    | 7 => (h r (f u r) b, f b (h r u b))
    | 8 => (h r (h a u b) b, action u)
    | _ => (h r (h r (f a b) u) v, h r v (h r (h b a v) u))
  ⟨5, pair.1, pair.2⟩

theorem equation_exchange : equation 9 = exchangeAxiom := rfl

/-- The native theory is the range of the displayed finite list. -/
def theory : Equational.Theory (Symbol Unit) := Set.range equation

local instance : (n : ℕ) → DecidableEq (Symbol Unit n)
  | _, .reset, .reset => isTrue rfl
  | _, .guarded (), .guarded () => isTrue rfl

theorem equation_injective : Function.Injective equation := by
  have hp : Function.Injective (fun i : Fin 10 =>
      ((equation i).lhs, (equation i).rhs) :
        Fin 10 → Term Unit (Fin 5) × Term Unit (Fin 5)) := by decide
  intro i j hij
  apply hp
  have hh := Equational.Identity.mk.inj hij
  exact Prod.ext (eq_of_heq hh.2.1) (eq_of_heq hh.2.2)

theorem theory_ncard : theory.ncard = 10 := by
  rw [theory, Set.ncard_range_of_injective equation_injective, Nat.card_fin]

theorem variable_bound : Equational.HasVariableBound theory 5 := by
  rintro e ⟨i, rfl⟩
  have hs := Finset.card_le_card (Finset.subset_univ (equation i).support)
  rw [Finset.card_univ, Fintype.card_fin] at hs
  exact hs

theorem models_iff {M : Type u} [(Equational.language (Symbol Unit)).Structure M] :
    Equational.Models theory M ↔ Laws (resetOperation M) (guardedOperation M) := by
  constructor
  · intro hm
    constructor
    · intro r
      simpa [equation] using hm (equation 0) ⟨0, rfl⟩ ![r, r, r, r, r]
    · intro r a b
      simpa [equation] using hm (equation 1) ⟨1, rfl⟩ ![r, a, b, r, r]
    · intro r a
      simpa [equation] using hm (equation 2) ⟨2, rfl⟩ ![r, a, r, r, r]
    · intro r a b u
      simpa [equation] using hm (equation 3) ⟨3, rfl⟩ ![r, a, b, u, r]
    · intro r a b u v
      simpa [equation] using hm (equation 4) ⟨4, rfl⟩ ![r, a, b, u, v]
    · intro r a b u
      simpa [equation] using hm (equation 5) ⟨5, rfl⟩ ![r, a, b, u, r]
    · intro r a b u v
      simpa [equation] using hm (equation 6) ⟨6, rfl⟩ ![r, a, b, u, v]
    · intro r b u
      simpa [equation] using hm (equation 7) ⟨7, rfl⟩ ![r, r, b, u, r]
    · intro r a b u
      simpa [equation] using hm (equation 8) ⟨8, rfl⟩ ![r, a, b, u, r]
    · intro r u a b c
      simpa [equation] using hm (equation 9) ⟨9, rfl⟩ ![r, u, a, b, c]
  · rintro L e ⟨i, rfl⟩ v
    change Fin 5 → M at v
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 9 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [equation] using L.idem (v 0)
    · simpa [equation] using L.sym (v 0) (v 1) (v 2)
    · simpa [equation] using L.minor (v 0) (v 1)
    · simpa [equation] using L.expand (v 0) (v 1) (v 2) (v 3)
    · simpa [equation] using L.split (v 0) (v 1) (v 2) (v 3) (v 4)
    · simpa [equation] using L.reroot (v 0) (v 1) (v 2) (v 3)
    · simpa [equation] using L.join (v 0) (v 1) (v 2) (v 3) (v 4)
    · simpa [equation] using L.project (v 0) (v 2) (v 3)
    · simpa [equation] using L.collapse (v 0) (v 1) (v 2) (v 3)
    · simpa [equation] using L.exchange (v 0) (v 1) (v 2) (v 3) (v 4)

/-- Each model satisfies the full thirty-six-equation word presentation. -/
theorem models_old {M : Type u} [(Equational.language (Symbol Unit)).Structure M]
    (hm : Equational.Models theory M) : Equational.Models FiniteBasis.theory M :=
  models_theory_iff.mpr (models_iff.mp hm).to_full

/-- The presentation also implies the exchange variant of the old theory. -/
theorem models_five {M : Type u} [(Equational.language (Symbol Unit)).Structure M]
    (hm : Equational.Models theory M) : Equational.Models fiveVariableTheory M := by
  rintro e ⟨i, rfl⟩
  by_cases hi : i = 21
  · subst i
    exact hm (equation 9) ⟨9, rfl⟩
  · rw [fiveVariableAxiom, ite_eq_right hi]
    exact models_old hm (basisAxiom i) ⟨i, rfl⟩

theorem four_laws : Laws Four.reset Four.guarded where
  idem := law_R1
  sym := law_h_sym
  minor := law_h_minor
  expand := law_h_expand
  split := law_h_split
  reroot := law_h_reroot
  join r a b u v := by
    simpa only [law_R3, ← law_h_back] using law_F_join r a b u v
  project r b u := by cases r <;> cases b <;> cases u <;> rfl
  collapse r a b u := by cases r <;> cases a <;> cases b <;> cases u <;> rfl
  exchange r u a b c := FiveVariables.exchange_holds ![r, u, a, b, c]

theorem models_four :
    letI := fourStructure (Role := Unit); Equational.Models theory Four := by
  let _ := fourStructure (Role := Unit)
  exact models_iff.mpr four_laws

/-- Ten native identities of width five axiomatize the four-state generator. -/
theorem isBasis :
    letI := fourStructure (Role := Unit); Equational.IsBasis Four theory := by
  let _ := fourStructure (Role := Unit)
  intro e
  constructor
  · intro hv
    apply Equational.derives_of_valid_in_models theory e.lhs e.rhs
    intro M _ _ hm v
    exact (((FiniteBasis.isBasis e).mp hv).sound M (models_old hm)) v
  · intro hd
    exact hd.sound Four models_four

/-- The same ten identities axiomatize the one-owner winner-set algebra
on any carrier containing three distinct roles. -/
theorem isBasis_winnerSet {Role : Type u} (three : Fin 3 ↪ Role)
    (owner observer : Role) (ho : observer ≠ owner) :
    letI := oneOwnerStructure owner; Equational.IsBasis (WinnerSet Role) theory := by
  intro e
  exact (winnerSet_holds_iff_four three owner observer ho e).trans (isBasis e)

end KFOL.Owner.FiniteBasis.Ten
