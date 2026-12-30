module

public import KFOL.Owner.Basis.TwoLaws

/-! # Two native equations for reset and one guard

The unary identity makes two modified operations idempotent. On a
constant tuple, the other identity then gives idempotence of reset.
The modification disappears, leaving the equation of TwoLaws.
-/

@[expose] public section

namespace KFOL.Owner.FiniteBasis.Two

universe u
variable {M : Type u} (f : M → M → M) (h : M → M → M → M)

/-- One unary identity for the diagonal maps. -/
def unary : Equational.Identity (Symbol Unit) :=
  let x : Term Unit (Fin 1) := .var 0
  ⟨1, padF Term.step (Term.guarded ()) x x, x⟩

/-- Split and exchange share the projection to the root. -/
def packed : Equational.Identity (Symbol Unit) :=
  let x : Fin 13 → Term Unit (Fin 13) := .var
  let f' := padF Term.step (Term.guarded ()) (M := Term Unit (Fin 13))
  let h' := padH Term.step (Term.guarded ()) (M := Term Unit (Fin 13))
  let l := lhs f' h' (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12)
  let r := rhs f' h' (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12)
  ⟨13, Term.step l l, r⟩

def theory : Equational.Theory (Symbol Unit) := {unary, packed}

theorem theory_ncard : theory.ncard = 2 := by
  have hne : unary ≠ packed := fun he => by
    have ha : (1 : ℕ) = 13 := congrArg Equational.Identity.arity he
    contradiction
  exact Set.ncard_pair hne

theorem variable_bound : Equational.HasVariableBound theory 13 := by
  intro e he
  have hs := Finset.card_le_card (Finset.subset_univ e.support)
  rw [Finset.card_univ, Fintype.card_fin] at hs
  have har : e.arity ≤ 13 := by
    rcases (show e = unary ∨ e = packed from he) with rfl | rfl
    · exact Nat.le_of_ble_eq_true rfl
    · exact le_rfl
  exact hs.trans har

def Padded : Prop :=
  ∀ s a b c t d y r w p q u v,
    let f' := padF f h
    let h' := padH f h
    let l := lhs f' h' s a b c t d y r w p q u v
    f l l = rhs f' h' s a b c t d y r w p q u v

variable {f h}

theorem unpad (U : ∀ x, padF f h x x = x) (P : Padded f h) :
    Compact.Laws f h := by
  have D (x : M) : padH f h x x x = x := U x
  have idem (z : M) : f z z = z := by
    simpa only [lhs, rhs, testL, testR, U, D] using P z z z z z z z z z z z z z
  have diag (z : M) : h z z z = z := (idem _).symm.trans (U z)
  have hf : padF f h = f := by funext p q; simp only [padF, diag]
  have hh : padH f h = h := by funext p q s; simp only [padH, idem]
  unfold Padded at P
  apply separate idem diag
  simpa only [hf, hh, idem, Combined] using P

theorem pad (L : Compact.Laws f h) : Padded f h := by
  have diag (z : M) : h z z z = z := (L.minor z z).trans (L.idem z)
  have hf : padF f h = f := by funext p q; simp only [padF, diag]
  have hh : padH f h = h := by funext p q s; simp only [padH, L.idem]
  simpa only [Padded, hf, hh, L.idem, Combined] using combined L

section Semantics

variable [(Equational.language (Symbol Unit)).Structure M]

private theorem evalF {X : Type} (p q : Term Unit X) (v : X → M) :
    (padF Term.step (Term.guarded ()) p q).realize v =
      padF (resetOperation M) (guardedOperation M) (p.realize v) (q.realize v) := by
  simp only [padF, realize_step, realize_guarded]

private theorem evalH {X : Type} (p q z : Term Unit X) (v : X → M) :
    (padH Term.step (Term.guarded ()) p q z).realize v =
      padH (resetOperation M) (guardedOperation M) (p.realize v) (q.realize v) (z.realize v) := by
  simp only [padH, realize_step, realize_guarded]

private theorem evalPacked (w : Fin 13 → M) :
    packed.lhs.realize w = packed.rhs.realize w ↔
    let f := resetOperation M
    let h := guardedOperation M
    let f' := padF f h
    let h' := padH f h
    let l := lhs f' h' (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9) (w 10) (w 11) (w 12)
    f l l = rhs f' h' (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9) (w 10) (w 11) (w 12) := by
  simp only [packed, lhs, rhs, testL, testR, realize_step, evalF, evalH,
    FirstOrder.Language.Term.realize_var]

theorem models_iff :
    Equational.Models theory M ↔ Compact.Laws (resetOperation M) (guardedOperation M) := by
  constructor
  · intro hm
    apply unpad
    · intro x
      simpa only [unary, evalF, FirstOrder.Language.Term.realize_var]
        using hm unary (Set.mem_insert _ _) (fun _ => x)
    · intro s a b c t d y r w p q u v
      let σ := ![s, a, b, c, t, d, y, r, w, p, q, u, v]
      exact (evalPacked σ).mp (hm packed (by simp [theory]) σ)
  · intro L e he w
    rcases (show e = unary ∨ e = packed from he) with rfl | rfl
    · change Fin 1 → M at w
      simp only [unary, padF, realize_step, realize_guarded, FirstOrder.Language.Term.realize_var,
        L.minor, L.idem]
    · change Fin 13 → M at w
      exact (evalPacked w).mpr (pad L (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9) (w 10) (w 11) (w 12))

end Semantics

theorem models_four :
    letI := fourStructure (Role := Unit); Equational.Models theory Four := by
  let _ := fourStructure (Role := Unit)
  exact models_iff.mpr (Compact.models_laws Compact.models_four)

theorem isBasis :
    letI := fourStructure (Role := Unit); Equational.IsBasis Four theory := by
  let _ := fourStructure (Role := Unit)
  intro e
  constructor
  · intro hv
    apply Equational.derives_of_valid_in_models theory e.lhs e.rhs
    intro M _ _ hm v
    have hn := Nine.models_iff.mpr (models_iff.mp hm).recover
    exact (((Nine.isBasis e).mp hv).sound M hn) v
  · intro hd
    exact hd.sound Four models_four

theorem isBasis_winnerSet {Role : Type u} (three : Fin 3 ↪ Role)
    (owner observer : Role) (ho : observer ≠ owner) :
    letI := oneOwnerStructure owner; Equational.IsBasis (WinnerSet Role) theory := by
  intro e
  exact (winnerSet_holds_iff_four three owner observer ho e).trans (isBasis e)

end KFOL.Owner.FiniteBasis.Two
