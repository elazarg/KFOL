module

public import KFOL.Owner.Basis.Nine

/-! # Seven equations in five variables for one guarded owner

Reversing the arguments of the two guarded terms on the right of the
split equation recovers symmetry by specialization. This keeps the
optimal variable bound. A second saving comes from exchanging the
innermost test between the two outer parameters. Specializing the
outer one to the root recovers collapse.
-/

@[expose] public section

namespace KFOL.Owner.FiniteBasis.Seven

universe u

/-- Reset idempotence, the diagonal law, reversed splitting, rerooting,
preservation of joins, projection and exchange. -/
def equation (i : Fin 7) : Equational.Identity (Symbol Unit) :=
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
    | 1 => (h r a a, f a r)
    | 2 => (h r (f u a) (f v b), join (h r b (f u a)) (h r (f v b) a))
    | 3 => (f (h a u b) r, f (f (h r u b) a) r)
    | 4 => (action (join u v), join (action u) (action v))
    | 5 => (h r (f u r) b, f b (h r u b))
    | _ => (h r (h r (h a u b) b) v, h r (h r (h a u v) b) v)
  ⟨5, pair.1, pair.2⟩

/-- The native theory is the range of the displayed finite list. -/
def theory : Equational.Theory (Symbol Unit) := Set.range equation

local instance : (n : ℕ) → DecidableEq (Symbol Unit n)
  | _, .reset, .reset => isTrue rfl
  | _, .guarded (), .guarded () => isTrue rfl

theorem equation_injective : Function.Injective equation := by
  have hp : Function.Injective (fun i : Fin 7 =>
      ((equation i).lhs, (equation i).rhs) :
        Fin 7 → Term Unit (Fin 5) × Term Unit (Fin 5)) := by decide
  intro i j hij
  apply hp
  have hh := Equational.Identity.mk.inj hij
  exact Prod.ext (eq_of_heq hh.2.1) (eq_of_heq hh.2.2)

theorem theory_ncard : theory.ncard = 7 := by
  rw [theory, Set.ncard_range_of_injective equation_injective, Nat.card_fin]

theorem variable_bound : Equational.HasVariableBound theory 5 := by
  rintro e ⟨i, rfl⟩
  have hs := Finset.card_le_card (Finset.subset_univ (equation i).support)
  rw [Finset.card_univ, Fintype.card_fin] at hs
  exact hs

theorem split_symmetry {M : Type u} {f : M → M → M} {h : M → M → M → M}
    (idem : ∀ r, f r r = r) (minor : ∀ r a, h r a a = f a r)
    (split : ∀ r a b u v,
      h r (f u a) (f v b) = f (f (h r b (f u a)) r) (f (h r (f v b) a) r))
    (r a b : M) : h r a b = h r b a := by
  have rev (x y : M) : h r x y = f (h r y x) r := by
    simpa only [idem] using split r x y x y
  have twice (x : M) : f x r = f (f x r) r := by
    simpa only [minor] using rev x x
  calc
    h r a b = f (h r b a) r := rev a b
    _ = f (f (h r a b) r) r := by rw [rev b a]
    _ = f (h r a b) r := (twice _).symm
    _ = h r b a := (rev b a).symm

/-- The exchange identity with its two alternative inner tests gives
both of the original laws. -/
theorem recover {M : Type u} {f : M → M → M} {h : M → M → M → M}
    (idem : ∀ r, f r r = r) (minor : ∀ r a, h r a a = f a r)
    (rev : ∀ r a b u v,
      h r (f u a) (f v b) = f (f (h r b (f u a)) r) (f (h r (f v b) a) r))
    (reroot : ∀ r a b u, f (h a u b) r = f (f (h r u b) a) r)
    (join : ∀ r a b u v,
      h r (f (f (f u r) (f v r)) a) b = f (f (h r (f u a) b) r) (f (h r (f v a) b) r))
    (project : ∀ r b u, h r (f u r) b = f b (h r u b))
    (swap : ∀ r a b u c, h r (h r (h a u b) b) c = h r (h r (h a u c) b) c) :
    Nine.Laws f h := by
  have sym := split_symmetry idem minor rev
  have split (r a b u v : M) :
      h r (f u a) (f v b) = f (f (h r (f u a) b) r) (f (h r a (f v b)) r) :=
    (rev r a b u v).trans (by rw [sym r b (f u a), sym r (f v b) a])
  have closed (r a b : M) : f (h r a b) r = h r a b := by
    simpa only [idem] using (split r a b a b).symm
  have twice (r x : M) : f (f x r) r = f x r := by
    simpa only [minor] using closed r x x
  have back (r a b u : M) : h r (f (f u r) a) b = h r (f u a) b := by
    simpa only [idem, closed] using join r a b u u
  have fixed {r x : M} (hx : f x r = x) : h r x r = x := by
    have eq := split r r r x x
    rw [hx, minor, hx, sym r r x, closed, idem] at eq
    exact eq.symm
  have left {r x : M} (hx : f x r = x) : f r x = x := by
    have eq := split r r r r x
    rw [idem, hx, sym r r x, fixed hx, minor, idem, idem, hx] at eq
    exact eq.symm
  have unit (r u : M) : h r u r = f u r := by
    have eq := project r r u
    rw [fixed (twice r u), left (closed r u r)] at eq
    exact eq.symm
  have collapse (r a b u : M) : h r (h a u b) b = h r (f u a) b := by
    have eq := swap r a b u r
    rw [fixed (closed r _ _), fixed (closed r _ _)] at eq
    rw [eq, ← closed a u r, ← back r a b (h a u r), ← reroot a r r u, unit, back]
  refine ⟨idem, sym, minor, split, reroot, join, project, collapse, ?_⟩
  intro r u a b c
  have eq := swap r a b u c
  rw [collapse] at eq
  exact eq.trans (sym r _ _)

theorem models_iff {M : Type u} [(Equational.language (Symbol Unit)).Structure M] :
    Equational.Models theory M ↔ Nine.Laws (resetOperation M) (guardedOperation M) := by
  constructor
  · intro hm
    apply recover
    · intro r
      simpa [equation] using hm (equation 0) ⟨0, rfl⟩ ![r, r, r, r, r]
    · intro r a
      simpa [equation] using hm (equation 1) ⟨1, rfl⟩ ![r, a, r, r, r]
    · intro r a b u v
      simpa [equation] using hm (equation 2) ⟨2, rfl⟩ ![r, a, b, u, v]
    · intro r a b u
      simpa [equation] using hm (equation 3) ⟨3, rfl⟩ ![r, a, b, u, r]
    · intro r a b u v
      simpa [equation] using hm (equation 4) ⟨4, rfl⟩ ![r, a, b, u, v]
    · intro r b u
      simpa [equation] using hm (equation 5) ⟨5, rfl⟩ ![r, r, b, u, r]
    · intro r a b u c
      simpa [equation] using hm (equation 6) ⟨6, rfl⟩ ![r, a, b, u, c]
  · rintro L e ⟨i, rfl⟩ v
    change Fin 5 → M at v
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [equation] using L.idem (v 0)
    · simpa [equation] using L.minor (v 0) (v 1)
    · have hs := L.split (v 0) (v 1) (v 2) (v 3) (v 4)
      rw [L.sym (v 0) (resetOperation M (v 3) (v 1)) (v 2),
        L.sym (v 0) (v 1) (resetOperation M (v 4) (v 2))] at hs
      simpa [equation] using hs
    · simpa [equation] using L.reroot (v 0) (v 1) (v 2) (v 3)
    · simpa [equation] using L.join (v 0) (v 1) (v 2) (v 3) (v 4)
    · simpa [equation] using L.project (v 0) (v 2) (v 3)
    · have hs := L.exchange (v 0) (v 3) (v 1) (v 2) (v 4)
      rw [← L.collapse, L.sym (v 0) (v 4)] at hs
      simpa [equation] using hs

theorem models_nine {M : Type u} [(Equational.language (Symbol Unit)).Structure M]
    (hm : Equational.Models theory M) : Equational.Models Nine.theory M :=
  Nine.models_iff.mpr (models_iff.mp hm)

theorem models_four :
    letI := fourStructure (Role := Unit); Equational.Models theory Four := by
  let _ := fourStructure (Role := Unit)
  exact models_iff.mpr (Nine.models_iff.mp Nine.models_four)

/-- Seven native equations suffice over arbitrary algebras. -/
theorem isBasis :
    letI := fourStructure (Role := Unit); Equational.IsBasis Four theory := by
  let _ := fourStructure (Role := Unit)
  intro e
  constructor
  · intro hv
    apply Equational.derives_of_valid_in_models theory e.lhs e.rhs
    intro M _ _ hm v
    exact (((Nine.isBasis e).mp hv).sound M (models_nine hm)) v
  · intro hd
    exact hd.sound Four models_four

/-- The basis transfers unchanged to the one-owner winner-set algebra. -/
theorem isBasis_winnerSet {Role : Type u} (three : Fin 3 ↪ Role)
    (owner observer : Role) (ho : observer ≠ owner) :
    letI := oneOwnerStructure owner; Equational.IsBasis (WinnerSet Role) theory := by
  intro e
  exact (winnerSet_holds_iff_four three owner observer ho e).trans (isBasis e)

end KFOL.Owner.FiniteBasis.Seven
