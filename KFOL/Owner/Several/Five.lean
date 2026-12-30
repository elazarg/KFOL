module

public import KFOL.Owner.Several.Transfer
public import KFOL.Owner.FourVariableObstruction

/-! # The five-variable obstruction with two unguarded players

On the four-element copy for one guard, every other guard is a reset
term. Interpreting those guards by the same term on the obstruction
transfers every four-variable equation and preserves the failed one.
-/

@[expose] public section

namespace KFOL.Owner.Several

open Equational

variable {D R : Type*}

/-- Two distinct players have no operation of their own in the signature. -/
def TwoOutside (ι : D ↪ R) : Prop :=
  ∃ k b, k ∉ Set.range ι ∧ b ∉ Set.range ι ∧ k ≠ b

namespace Five

open FourVariableObstruction

variable {V : Type*} (j : D)

open scoped Classical in
noncomputable def expand : Ops D Carrier :=
  ⟨reset, fun d x y z =>
    if d = j then guarded x y z else reset (reset y x) (reset z x)⟩

open scoped Classical in
noncomputable def translate : Owner.Term D V → Owner.Term Unit V
  | .var x => .var x
  | .func .reset a => Term.step (translate (a 0)) (translate (a 1))
  | .func (.guarded d) a =>
    let x := translate (a 0)
    let y := translate (a 1)
    let z := translate (a 2)
    if d = j then Term.guarded () x y z else Term.step (Term.step y x) (Term.step z x)

@[simp] theorem tr_step (x y : Owner.Term D V) :
    translate j (Term.step x y) = Term.step (translate j x) (translate j y) := rfl

open scoped Classical in
@[simp] theorem tr_guarded (d : D) (x y z : Owner.Term D V) :
    translate j (Term.guarded d x y z) =
    if d = j then Term.guarded () (translate j x) (translate j y) (translate j z)
    else Term.step (Term.step (translate j y) (translate j x))
      (Term.step (translate j z) (translate j x)) := rfl

theorem tr_eval (v : V → Carrier) (p : Owner.Term D V) :
    (expand j).eval v p = (translate j p).realize v := by
  classical
  induction p using Term.induction_owner with
  | var => rfl
  | step x y hx hy => rw [Ops.step, tr_step, hx, hy]; rfl
  | guarded d x y z hx hy hz =>
    rw [Ops.guarded, tr_guarded, hx, hy, hz]
    by_cases h : d = j <;> simp only [expand, h, ite_true, ite_false] <;> rfl

theorem unguarded (d : R) (X Y Z : WinnerSet R)
    (hy : Y ≠ WinnerSet.singleton d) (hz : Z ≠ WinnerSet.singleton d) :
    (WinnerSet.choice d Y Z).reset X = (Y.reset X).reset (Z.reset X) := by
  apply Subtype.ext
  ext r
  simp [WinnerSet.choice, hy, hz]
  tauto

theorem embedded_ne (o k b d : R) (ho : o ≠ d) (hb : b ≠ d) (x : Four) :
    Four.embed o k b x ≠ WinnerSet.singleton d := by
  cases x <;> simp [Four.embed, WinnerSet.union_eq_singleton_iff, ho, hb]

variable (ι : D ↪ R)

theorem tr_four {k b : R} (hb : b ∉ Set.range ι) (v : V → Four) (p : Owner.Term D V) :
    (players ι).eval (Four.embed (ι j) k b ∘ v) p =
      Four.embed (ι j) k b (Term.evalFour (translate j p) v) := by
  classical
  have ne : ∀ d, ι d ≠ b := fun d h => hb ⟨d,h⟩
  induction p using Term.induction_owner with
  | var => rfl
  | step x y hx hy => rw [Ops.step, tr_step, hx, hy, Term.evalFour_step, Four.embed_reset _ _ _ (ne j)]; rfl
  | guarded d x y z hx hy hz =>
    rw [Ops.guarded, tr_guarded, hx, hy, hz]
    split
    · subst d
      rw [Term.evalFour_guarded, Four.embed_guarded _ _ _ (ne j)]
      rfl
    · rename_i h
      have no := embedded_ne (ι j) k b (ι d) (ι.injective.ne (Ne.symm h)) (Ne.symm (ne d))
      simp only [players_guard, Term.evalFour_step, Four.embed_reset _ _ _ (ne j)]
      exact unguarded _ _ _ _ (no _) (no _)

theorem small (two : TwoOutside ι) : Transfers (players ι) (expand j) 4 := by
  obtain ⟨k,b,hk,hb,hkb⟩ := two
  have hko : k ≠ ι j := fun h => hk ⟨j,h.symm⟩
  have hob : ι j ≠ b := fun h => hb ⟨j,h⟩
  let _ := fourStructure (Role := Unit)
  intro e hn he v
  change (expand j).eval v e.lhs = (expand j).eval v e.rhs
  rw [tr_eval, tr_eval]
  let f : Identity (Symbol Unit) := ⟨e.arity, translate j e.lhs, translate j e.rhs⟩
  have hsize : f.variableCount ≤ 4 := by
    apply (Finset.card_le_card (Finset.subset_univ f.support)).trans
    rwa [Finset.card_univ, Fintype.card_fin]
  refine holds_of_variableCount_le f hsize ?_ v
  intro w
  have eq : (players ι).eval (Four.embed (ι j) k b ∘ w) e.lhs =
      (players ι).eval (Four.embed (ι j) k b ∘ w) e.rhs := he _
  rw [tr_four j ι hb, tr_four j ι hb] at eq
  exact (Function.LeftInverse.injective
    (Four.project_embed _ _ _ hko hkb hob)) eq

include j in
theorem lower (three : Fin 3 ↪ R) (two : TwoOutside ι) (T : Theory (Symbol D)) :
    letI := (players ι).model
    IsBasis (WinnerSet R) T → ¬HasVariableBound T 4 := by
  let _ := (players ι).model
  let _ := (expand j).model
  have : Nonempty (WinnerSet R) := ⟨WinnerSet.singleton (ι j)⟩
  intro basis bound
  have hmod : Models T Carrier := by
    intro e he
    exact e.holds_of_small_arity 4 (bound e he) (basis.models e he) (small j ι two)
  have h := (basis_transfer (players ι) (expand j) T 5 basis hmod).reduct j
  have he : (expand j).reduct j = (⟨reset, fun _ => guarded⟩ : Ops Unit Carrier) := by
    simp [Ops.reduct, expand]
  rw [he] at h
  obtain ⟨k,hk,_⟩ := exists_role_outside_pair three (ι j) (ι j)
  apply actionBand_fails
  exact h actionBand le_rfl ((FiniteBasis.winnerSet_holds_iff_four three (ι j) k hk _).mpr
    actionBand_holds)

end Five
end KFOL.Owner.Several
