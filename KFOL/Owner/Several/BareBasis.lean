module

public import KFOL.Owner.Several.Bare

/-! # The variable count survives removing reset -/

@[expose] public section

namespace KFOL.Owner.Several.Bare

open Equational

variable {D R M : Type*} {n : ℕ} (ι : D ↪ R)

/-- The bounded theory of the smaller language transfers the bounded
theory of the expansion. -/
theorem transfer (j : D) [(language (Guard D)).Structure M] :
    letI := reduced (players ι)
    Models (Tables.theory (Guard D) (WinnerSet R) n) M →
      Transfers (players ι) (expand j M) n := by
  let _ := reduced (players ι)
  intro hm e he ok v
  let a : Identity (Guard D) := ⟨e.arity,hide j e.lhs,hide j e.rhs⟩
  have hv : a.Holds (WinnerSet R) := by
    intro u
    change (hide j e.lhs).realize u = (hide j e.rhs).realize u
    rw [← eval_hide (diagonal ι j), ← eval_hide (diagonal ι j)]
    exact ok _
  change (expand j M).eval v e.lhs = (expand j M).eval v e.rhs
  rw [hidden,hidden]
  exact (Tables.derive _ _ _ a he hv).sound M hm v

/-- Conversely a model of the bounded theory in the expansion reduces
to a model of every basis of the smaller language at that width. -/
theorem restrict {A : Ops D M} (three : Fin 3 ↪ R) (h : Transfers (players ι) A n)
    {T : Theory (Guard D)} :
    letI := reduced (players ι)
    letI := reduced A
    IsBasis (WinnerSet R) T → HasVariableBound T n → Models T M := by
  let _ := reduced (players ι)
  let _ := reduced A
  let _ : Nonempty (WinnerSet R) := ⟨WinnerSet.singleton (three 0)⟩
  intro basis bound e he
  apply e.holds_of_small_arity n (bound e he) (basis.models e he)
  intro a ha ok v
  let b : Identity (Symbol D) := ⟨a.arity,lift a.lhs,lift a.rhs⟩
  have hv : ∀ u, (players ι).eval u (lift a.lhs) = (players ι).eval u (lift a.rhs) := by
    intro u
    rw [eval_lift,eval_lift]
    exact ok _
  rw [← eval_lift A,← eval_lift A]
  exact h b ha hv v

variable [Fintype D] [Nonempty D] [Fintype R]

theorem upper (three : Fin 3 ↪ R) :
    letI := reduced (players ι)
    ∃ T : Theory (Guard D), T.Finite ∧ IsBasis (WinnerSet R) T ∧ HasVariableBound T (width ι) := by
  classical
  let _ := reduced (players ι)
  let _ := Finite.of_equiv D (labels D).symm
  let T := Tables.theory (Guard D) (WinnerSet R) (width ι)
  refine ⟨T,Tables.finite _ _ _,?_,Tables.bound _ _ _⟩
  intro e
  refine ⟨fun valid => ?_,fun h => h.sound _ (Tables.models _ _ _)⟩
  apply derives_of_valid_in_models
  intro M str _ hm v
  obtain ⟨j⟩ := ‹Nonempty D›
  have large : ¬TwoOutside ι → 2 * Fintype.card R + 2 ≤ width ι :=
    fun h => by simp [width,h]
  rw [← expanded j M,← expanded j M]
  apply (transfer ι j hm).complete (five_le ι three) large three j
  intro u
  rw [eval_lift,eval_lift]
  exact valid u

theorem lower (three : Fin 3 ↪ R) (T : Theory (Guard D)) (k : ℕ) :
    letI := reduced (players ι)
    IsBasis (WinnerSet R) T → HasVariableBound T k → width ι ≤ k := by
  let _ := reduced (players ι)
  let _ := (players ι).model
  intro basis bound
  let U := Tables.theory (Symbol D) (WinnerSet R) (max 2 k)
  have full : IsBasis (WinnerSet R) U := by
    intro e
    refine ⟨fun valid => ?_,fun h => h.sound _ (Tables.models _ _ _)⟩
    apply derives_of_valid_in_models
    intro M str _ hm v
    let A := ops D M
    let _ := reduced A
    obtain ⟨j⟩ := ‹Nonempty D›
    have h : Transfers (players ι) A (max 2 k) := by
      intro b hb valid w
      change (ops D M).eval w b.lhs = (ops D M).eval w b.rhs
      rw [eval_ops, eval_ops]
      exact (Tables.derive _ _ _ _ hb valid).sound M hm w
    have model := restrict ι three h basis (fun b hb => (bound b hb).trans (le_max_right 2 k))
    let a : Identity (Guard D) := ⟨e.arity,hide j e.lhs,hide j e.rhs⟩
    have ok : a.Holds (WinnerSet R) := by
      intro w
      change (hide j e.lhs).realize w = (hide j e.rhs).realize w
      rw [← eval_hide (diagonal ι j), ← eval_hide (diagonal ι j)]
      exact valid _
    have hd := diagonal_of_transfer h (le_max_left 2 k) j
    rw [← eval_ops,← eval_ops,eval_hide hd,eval_hide hd]
    exact ((basis a).mp ok).sound M model v
  have := Several.lower ι three U _ full (Tables.bound _ _ _)
  have := five_le ι three
  omega

theorem sharp (three : Fin 3 ↪ R) :
    letI := reduced (players ι)
    (∃ T : Theory (Guard D), T.Finite ∧ IsBasis (WinnerSet R) T ∧ HasVariableBound T (width ι)) ∧
      ∀ (T : Theory (Guard D)) n, IsBasis (WinnerSet R) T → HasVariableBound T n → width ι ≤ n :=
  ⟨upper ι three, lower ι three⟩

end KFOL.Owner.Several.Bare
