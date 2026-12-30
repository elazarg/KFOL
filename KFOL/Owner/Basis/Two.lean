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

def padF (p q : M) : M := f (h p p p) (h q q q)
def padH (p q s : M) : M := f (h p q s) (h p q s)

/-- One unary identity for the diagonal maps. -/
def unary : Equational.Identity (Symbol Unit) :=
  let x : Term Unit (Fin 1) := .var 0
  ⟨1, padF Term.step (Term.guarded ()) x x, x⟩

/-- One equation with all six rooted laws, using 24 variable slots. -/
def packed : Equational.Identity (Symbol Unit) :=
  let x : Fin 24 → Term Unit (Fin 24) := .var
  let v (i : Fin 18) := x (i.castAdd 6)
  let f' := padF Term.step (Term.guarded ()) (M := Term Unit (Fin 24))
  let h' := padH Term.step (Term.guarded ()) (M := Term Unit (Fin 24))
  let y := anchor f' h' (x 19) (x 20) (x 21) (x 22) (x 23)
  let l := f' (lhs f' h' (x 18) v) y
  let r := f' (f' y (x 19)) (f' (rhs f' h' (x 18) v) (x 19))
  ⟨24, Term.step l l, r⟩

def theory : Equational.Theory (Symbol Unit) := {unary, packed}

theorem theory_ncard : theory.ncard = 2 := by
  have hne : unary ≠ packed := fun he => by
    have ha : (1 : ℕ) = 24 := congrArg Equational.Identity.arity he
    contradiction
  exact Set.ncard_pair hne

theorem variable_bound : Equational.HasVariableBound theory 24 := by
  intro e he
  have hs := Finset.card_le_card (Finset.subset_univ e.support)
  rw [Finset.card_univ, Fintype.card_fin] at hs
  have har : e.arity ≤ 24 := by
    rcases (show e = unary ∨ e = packed from he) with rfl | rfl
    · exact Nat.le_of_ble_eq_true rfl
    · exact le_rfl
  exact hs.trans har

def Padded : Prop :=
  ∀ (s : M) (v : Fin 18 → M) (r x y a b : M),
    let f' := padF f h
    let h' := padH f h
    let t := anchor f' h' r x y a b
    let l := f' (lhs f' h' s v) t
    f l l = f' (f' t r) (f' (rhs f' h' s v) r)

variable {f h}

theorem unpad (U : ∀ x, padF f h x x = x) (P : Padded f h) :
    Nine.Laws f h := by
  have D (x : M) : padH f h x x x = x := U x
  have idem (z : M) : f z z = z := by
    simpa only [lhs, rhs, anchor, U, D] using P z (fun _ => z) z z z z z
  have diag (z : M) : h z z z = z := (idem _).symm.trans (U z)
  have hf : padF f h = f := by funext p q; simp only [padF, diag]
  have hh : padH f h = h := by funext p q s; simp only [padH, idem]
  unfold Padded at P
  apply separate idem diag
  simpa only [hf, hh, idem, Combined] using P

theorem pad (L : Nine.Laws f h) : Padded f h := by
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

private theorem evalPacked (w : Fin 24 → M) :
    packed.lhs.realize w = packed.rhs.realize w ↔
    let f := resetOperation M
    let h := guardedOperation M
    let f' := padF f h
    let h' := padH f h
    let v (i : Fin 18) := w (i.castAdd 6)
    let t := anchor f' h' (w 19) (w 20) (w 21) (w 22) (w 23)
    let l := f' (lhs f' h' (w 18) v) t
    f l l = f' (f' t (w 19)) (f' (rhs f' h' (w 18) v) (w 19)) := by
  simp only [packed, lhs, rhs, anchor, realize_step, evalF, evalH,
    FirstOrder.Language.Term.realize_var]

theorem models_iff :
    Equational.Models theory M ↔ Nine.Laws (resetOperation M) (guardedOperation M) := by
  constructor
  · intro hm
    apply unpad
    · intro x
      simpa only [unary, evalF, FirstOrder.Language.Term.realize_var]
        using hm unary (Set.mem_insert _ _) (fun _ => x)
    · intro s v r x y a b
      let w := Fin.append v ![s, r, x, y, a, b]
      have eq := (evalPacked w).mp (hm packed (by simp [theory]) w)
      have hcast (i : Fin 18) : w (i.castAdd 6) = v i := Fin.append_left _ _ _
      have hs : w 18 = s := rfl
      have hr : w 19 = r := rfl
      have hx : w 20 = x := rfl
      have hy : w 21 = y := rfl
      have ha : w 22 = a := rfl
      have hb : w 23 = b := rfl
      simpa only [hcast, hs, hr, hx, hy, ha, hb] using eq
  · intro L e he w
    rcases (show e = unary ∨ e = packed from he) with rfl | rfl
    · change Fin 1 → M at w
      simp only [unary, padF, realize_step, realize_guarded, FirstOrder.Language.Term.realize_var,
        L.minor, L.idem]
    · change Fin 24 → M at w
      exact (evalPacked w).mpr (pad L (w 18) (fun i => w (i.castAdd 6))
        (w 19) (w 20) (w 21) (w 22) (w 23))

end Semantics

theorem models_four :
    letI := fourStructure (Role := Unit); Equational.Models theory Four := by
  let _ := fourStructure (Role := Unit)
  exact models_iff.mpr (Nine.models_iff.mp Nine.models_four)

theorem isBasis :
    letI := fourStructure (Role := Unit); Equational.IsBasis Four theory := by
  let _ := fourStructure (Role := Unit)
  intro e
  constructor
  · intro hv
    apply Equational.derives_of_valid_in_models theory e.lhs e.rhs
    intro M _ _ hm v
    have hn := Nine.models_iff.mpr (models_iff.mp hm)
    exact (((Nine.isBasis e).mp hv).sound M hn) v
  · intro hd
    exact hd.sound Four models_four

theorem isBasis_winnerSet {Role : Type u} (three : Fin 3 ↪ Role)
    (owner observer : Role) (ho : observer ≠ owner) :
    letI := oneOwnerStructure owner; Equational.IsBasis (WinnerSet Role) theory := by
  intro e
  exact (winnerSet_holds_iff_four three owner observer ho e).trans (isBasis e)

end KFOL.Owner.FiniteBasis.Two
