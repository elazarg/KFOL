module

public import KFOL.Owner.Basis.CompactLaws

/-! # Four equations in five variables for reset and one guarded owner -/

@[expose] public section

universe u

namespace KFOL.Owner.FiniteBasis.Two

variable {M : Type u} (f : M → M → M) (h : M → M → M → M)

/-- The unary equation makes both modified operations idempotent. -/
def padF (p q : M) : M := f (h p p p) (h q q q)
def padH (p q s : M) : M := f (h p q s) (h p q s)

end KFOL.Owner.FiniteBasis.Two

namespace KFOL.Owner.FiniteBasis.Compact

/-- A unary diagonal, projection (with modified operations), reversed
splitting and exchange with a change of root. Each equation uses at
most five distinct variables. -/
def equation (i : Fin 4) : Equational.Identity (Symbol Unit) :=
  let r : Term Unit (Fin 5) := .var 0
  let a : Term Unit (Fin 5) := .var 1
  let b : Term Unit (Fin 5) := .var 2
  let t : Term Unit (Fin 5) := .var 3
  let c : Term Unit (Fin 5) := .var 4
  let f := Term.step (Role := Unit) (Var := Fin 5)
  let h := Term.guarded (Var := Fin 5) ()
  let g := Two.padF f h
  let k := Two.padH f h
  let join := fun x y => f (f x r) (f y r)
  let pair := match i.val with
    | 0 => (g r r, r)
    | 1 => let z := g c (k r (g t r) b)
           (f z z, g (k r c c) (g b (k r t b)))
    | 2 => (h r (f t a) (f c b), join (h r b (f t a)) (h r (f c b) a))
    | _ => (h r (f (h c a b) (h r (h a (h r t b) c) b)) c, h r (h r (f t a) b) c)
  ⟨5, pair.1, pair.2⟩

/-- The native theory is the range of the displayed finite list. -/
def theory : Equational.Theory (Symbol Unit) := Set.range equation

local instance : (n : ℕ) → DecidableEq (Symbol Unit n)
  | _, .reset, .reset => isTrue rfl
  | _, .guarded (), .guarded () => isTrue rfl

theorem equation_injective : Function.Injective equation := by
  have hp : Function.Injective (fun i : Fin 4 =>
      ((equation i).lhs, (equation i).rhs) :
        Fin 4 → Term Unit (Fin 5) × Term Unit (Fin 5)) := by decide
  intro i j hij
  apply hp
  have hh := Equational.Identity.mk.inj hij
  exact Prod.ext (eq_of_heq hh.2.1) (eq_of_heq hh.2.2)

theorem theory_ncard : theory.ncard = 4 := by
  rw [theory, Set.ncard_range_of_injective equation_injective, Nat.card_fin]

theorem variable_bound : Equational.HasVariableBound theory 5 := by
  rintro e ⟨i, rfl⟩
  have hs := Finset.card_le_card (Finset.subset_univ (equation i).support)
  rw [Finset.card_univ, Fintype.card_fin] at hs
  exact hs

variable {M : Type u} (f : M → M → M) (h : M → M → M → M)

def Padded : Prop :=
  ∀ r b c t,
    let g := Two.padF f h
    let k := Two.padH f h
    let z := g c (k r (g t r) b)
    f z z = g (k r c c) (g b (k r t b))

theorem unpad (U : ∀ x, Two.padF f h x x = x) (P : Padded f h) :
    (∀ x, f x x = x) ∧ (∀ x, h x x x = x) ∧
    ∀ r b c t, f c (h r (f t r) b) = f (h r c c) (f b (h r t b)) := by
  have D (x : M) : Two.padH f h x x x = x := U x
  have idem (z : M) : f z z = z := by simpa only [U, D] using P z z z z
  have diag (z : M) : h z z z = z := (idem _).symm.trans (U z)
  have hf : Two.padF f h = f := by funext p q; simp only [Two.padF, diag]
  have hh : Two.padH f h = h := by funext p q s; simp only [Two.padH, idem]
  exact ⟨idem, diag, by simpa only [Padded, hf, hh, idem] using P⟩

theorem models_laws [(Equational.language (Symbol Unit)).Structure M]
    (hm : Equational.Models theory M) : Laws (resetOperation M) (guardedOperation M) := by
  have U (x : M) : Two.padF (resetOperation M) (guardedOperation M) x x = x := by
    simpa [equation, Two.padF] using hm (equation 0) ⟨0, rfl⟩ (fun _ => x)
  have P : Padded (resetOperation M) (guardedOperation M) := by
    intro r b c t
    simpa [equation, Two.padF, Two.padH] using hm (equation 1) ⟨1, rfl⟩ ![r, r, b, t, c]
  obtain ⟨idem, diag, project⟩ := unpad _ _ U P
  refine ⟨idem, diag, project, ?_, ?_, ?_⟩
  · intro r a t c
    simpa [equation] using hm (equation 2) ⟨2, rfl⟩ ![r, a, a, t, c]
  · intro r a b t
    simpa [equation, idem] using hm (equation 2) ⟨2, rfl⟩ ![r, a, b, t, b]
  · intro r a b c t
    simpa [equation] using hm (equation 3) ⟨3, rfl⟩ ![r, a, b, t, c]

theorem models_nine [(Equational.language (Symbol Unit)).Structure M]
    (hm : Equational.Models theory M) : Equational.Models Nine.theory M :=
  Nine.models_iff.mpr (models_laws hm).recover

private theorem mix_four (r a b c t : Four) :
    Four.guarded r (Four.reset (Four.guarded c a b)
      (Four.guarded r (Four.guarded a (Four.guarded r t b) c) b)) c =
    Four.guarded r (Four.guarded r (Four.reset t a) b) c := by
  cases r <;> first | rfl | (cases a <;> cases b <;> cases c <;> cases t <;> rfl)

private theorem projection_four (r b c t : Four) :
    Four.reset c (Four.guarded r (Four.reset t r) b) =
    Four.reset (Four.guarded r c c) (Four.reset b (Four.guarded r t b)) := by
  cases r <;> first | rfl | (cases b <;> cases c <;> cases t <;> rfl)

theorem models_four :
    letI := fourStructure (Role := Unit); Equational.Models theory Four := by
  let _ := fourStructure (Role := Unit)
  have L := Nine.models_iff.mp Nine.models_four
  have diag (z : Four) : guardedOperation Four z z z = z := (L.minor z z).trans (L.idem z)
  rintro e ⟨i, rfl⟩ v
  change Fin 5 → Four at v
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · simp [equation, Two.padF, diag, L.idem]
  · simp [equation, Two.padF, Two.padH, diag, L.idem]
    exact projection_four (v 0) (v 2) (v 4) (v 3)
  · exact Seven.models_four (Seven.equation 2) ⟨2, rfl⟩ v
  · exact mix_four (v 0) (v 1) (v 2) (v 4) (v 3)

/-- Four native equations suffice over arbitrary algebras. -/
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

end KFOL.Owner.FiniteBasis.Compact
