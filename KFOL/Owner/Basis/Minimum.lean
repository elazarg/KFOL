module

public import KFOL.Owner.Basis.Two

/-! # No single equation suffices

A pair of two-element algebras forces distinct axioms. The first has
constant operations, the second uses first projections. A valid identity
with a bare-variable side holds in the second because on the two ambiguous
elements of the generator both operations take the join of all inputs.
-/

@[expose] public section

namespace KFOL.Owner.FiniteBasis.Two

universe u

@[instance_reducible] private def test (projection : Bool) :
    (Equational.language (Symbol Unit)).Structure Bool where
  funMap g v := match g with
    | .reset => if projection then v 0 else false
    | .guarded _ => if projection then v 0 else false
  RelMap g := nomatch g

private def passes (b : Bool) (e : Equational.Identity (Symbol Unit)) : Prop :=
  let _ := test b
  e.Holds Bool

private def color (x y : Bool) : Four := if y = x then .ambiguous else .winning

private theorem selected {X : Type} (v : X → Bool) (x : Bool) (t : Term Unit X) :
    let _ := test true
    let w := color x ∘ v
    t.evalFour w = .winning ∨ t.evalFour w = .ambiguous ∧ t.realize v = x := by
  let _ := test true
  let w := color x ∘ v
  induction t using Term.induction_owner with
  | var j =>
    by_cases hj : v j = x
    · exact Or.inr ⟨by simp [color, hj], hj⟩
    · exact Or.inl (by simp [color, hj])
  | step s t hs ht =>
    change Four.reset (s.evalFour w) (t.evalFour w) = _ ∨
      Four.reset (s.evalFour w) (t.evalFour w) = _ ∧ s.realize v = x
    rcases hs with hs | ⟨hs, he⟩ <;> rcases ht with ht | ⟨ht, _⟩ <;>
      simp_all [w, Four.reset]
  | guarded a s t u hs ht hu =>
    change Four.guarded (s.evalFour w) (t.evalFour w) (u.evalFour w) = _ ∨
      Four.guarded (s.evalFour w) (t.evalFour w) (u.evalFour w) = _ ∧ s.realize v = x
    rcases hs with hs | ⟨hs, he⟩ <;> rcases ht with ht | ⟨ht, _⟩ <;>
      rcases hu with hu | ⟨hu, _⟩ <;> simp_all [w, Four.guarded]

private theorem bare {X : Type} (i : X) (t : Term Unit X)
    (h : ∀ w, t.evalFour w = w i) (v : X → Bool) :
    let _ := test true; t.realize v = v i := by
  have hc : t.evalFour (color (v i) ∘ v) = .ambiguous := by
    rw [h]; simp [color]
  exact ((selected v (v i) t).resolve_left (by rw [hc]; decide)).2

private theorem alternative (e : Equational.Identity (Symbol Unit))
    (he : letI := fourStructure (Role := Unit); e.Holds Four) :
    passes false e ∨ passes true e := by
  rcases e with ⟨n, s, t⟩
  cases s with
  | var i => exact Or.inr (fun v => (bare i t (fun w => (he w).symm) v).symm)
  | func g p =>
    cases t with
    | var j => exact Or.inr (fun v => bare j (.func g p) he v)
    | func k q => exact Or.inl (fun _ => by cases g <;> cases k <;> rfl)

private theorem necessary {T : Equational.Theory (Symbol Unit)}
    (B : letI := fourStructure (Role := Unit); Equational.IsBasis Four T) (b : Bool) :
    ∃ e ∈ T, ¬passes b e := by
  let _ := fourStructure (Role := Unit)
  let _ := test b
  by_contra! h
  have M : Equational.Models T Bool := h
  have N : Equational.Models Nine.theory Bool := by
    intro e he
    exact ((B e).mp (Nine.models_four e he)).sound Bool M
  have L := Nine.models_iff.mp N
  cases b
  · have hx := L.idem true
    contradiction
  · have hx := L.minor true false
    contradiction

/-- Every basis, finite or infinite, contains two distinct identities. -/
theorem two_members {T : Equational.Theory (Symbol Unit)}
    (B : letI := fourStructure (Role := Unit); Equational.IsBasis Four T) :
    ∃ e ∈ T, ∃ d ∈ T, e ≠ d := by
  let _ := fourStructure (Role := Unit)
  obtain ⟨e, he, hu⟩ := necessary B false
  obtain ⟨d, hd, hv⟩ := necessary B true
  refine ⟨e, he, d, hd, ?_⟩
  rintro rfl
  exact hv ((alternative e (B.models _ he)).resolve_left hu)

theorem two_members_winnerSet {Role : Type u} (three : Fin 3 ↪ Role)
    (owner observer : Role) (ho : observer ≠ owner) {T : Equational.Theory (Symbol Unit)}
    (B : letI := oneOwnerStructure owner; Equational.IsBasis (WinnerSet Role) T) :
    ∃ e ∈ T, ∃ d ∈ T, e ≠ d := by
  apply two_members
  intro e
  exact (winnerSet_holds_iff_four three owner observer ho e).symm.trans (B e)

end KFOL.Owner.FiniteBasis.Two
