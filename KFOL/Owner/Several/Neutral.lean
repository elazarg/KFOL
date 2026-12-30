module

public import KFOL.Owner.Several.Picture

/-! # Neutral inputs and the last unguarded player

When all the owner tests pass but the ambiguity test fails, test the
same input successively at every owner. A local witness then assigns
it a singleton outside the signature, distinct from the observer.
-/

@[expose] public section

namespace KFOL.Owner.Several

open WinnerSet

variable {D M R : Type*} {ι : D ↪ R} {A : Ops D M} {n : ℕ} {r : M}
  {p : Cut A r} {S V : Finset M} {i : D} {a b t : M}

def Cut.Neutral (p : Cut A r) (t : M) : Prop :=
  ¬p.win t ∧ ¬p.Absorbs none t ∧ ∀ d, p.Absorbs (some d) t

namespace Neutral

def allTests (r t : M) (x : Owner.Term D M) : List D → Owner.Term D M
  | [] => x
  | d :: ds => Term.guarded d (.var r) (Term.step (allTests r t x ds) (.var r)) (.var t)

theorem keeps (hr : r ∈ S) (ht : t ∈ S) (q : p.Neutral t) (x : Owner.Term D M)
    (ds : List D) (hit : p.win (A.eval (restrict r S) x)) :
    p.win (A.eval (restrict r S) (allTests r t x ds)) := by
  induction ds with
  | nil => exact hit
  | cons d ds ih =>
    rw [allTests, Ops.guarded, Ops.step, Ops.var, Ops.var, restrict_mem hr, restrict_mem ht]
    exact (q.2.2 d _).mpr ih

theorem passes (w : Picture ι p S) (ht : t ∈ S) (q : p.Neutral t)
    (x : Owner.Term D M) (ds : List D)
    (win : w.k ∈ ((players ι).eval w.u (allTests r t x ds)).val) :
    w.k ∈ ((players ι).eval w.u x).val ∧ ∀ d ∈ ds, w.u t ≠ singleton (ι d) := by
  have nt : w.k ∉ (w.u t).val := fun h => q.1 (w.detects ht h)
  induction ds with
  | nil => exact ⟨win,by simp⟩
  | cons d ds ih =>
    simp only [allTests, Ops.guarded, Ops.step, Ops.var, players_guard, players_reset, mem_reset,
      w.miss, w.amb, source_win, nt, false_and, or_false, false_or, true_and] at win
    obtain ⟨hx,hds⟩ := ih win.1
    refine ⟨hx,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · intro eq
      exact win.2.elim (fun he => nt (by simp [eq,he])) (fun hn => hn eq)
    · exact hds _ h

theorem witness [Fintype D] [Fintype R] (h : Transfers (players ι) A n)
    (sat : p.Saturated V (A.h i r a b)) (ht : t ∈ V) (q : p.Neutral t)
    (S : Finset M) (bound : S.card ≤ n) (rr : r ∈ S) (aa : a ∈ S) (bb : b ∈ S) (tt : t ∈ S) :
    ∃ w : Picture ι p S, w.Sees i a b ∧ ∃ s, s ∉ Set.range ι ∧ w.k ≠ s := by
  classical
  let x := sideTerm i r a b
  let ds := (Finset.univ : Finset D).toList
  have hit : p.win (A.eval (restrict r S) x) := by
    simpa only [x, sideTerm, Ops.guarded, Ops.var, restrict_mem rr, restrict_mem aa, restrict_mem bb]
      using sat.hit
  obtain ⟨u,k,amb,miss,win,follow⟩ := h.restricted p S bound rr _ (keeps rr tt q x ds hit)
  let w : Picture ι p S := ⟨u,k,rr,amb,miss,follow⟩
  obtain ⟨hx,all⟩ := passes w tt q x ds win
  have no : ¬(w.u t).Ambiguous := by
    intro ht'
    apply q.2.1
    apply sat.record _ _ ht q.1
    have hw := w.follow (Term.step (Term.step x (.var t)) (.var r))
    have loss : w.k ∈ ((players ι).eval w.u (Term.step (Term.step x (.var t)) (.var r))).val :=
      (mem_reset _ _ _).mpr (.inr ⟨w.amb, (mem_reset _ _ _).mpr (.inr ⟨ht',hx⟩)⟩)
    simpa only [Ops.test_none, Ops.step, x, sideTerm, Ops.guarded, Ops.var, restrict_mem rr,
      restrict_mem aa, restrict_mem bb, restrict_mem tt] using hw loss
  unfold Ambiguous at no
  push Not at no
  obtain ⟨s,hs⟩ := no
  refine ⟨w,w.sees_iff.mp hx,s,?_,?_⟩
  · rintro ⟨d,rfl⟩
    exact all d (by simp [ds]) hs
  · intro eq
    apply q.1
    apply w.detects tt
    simp [Picture.Paid,hs,eq]

end Neutral
end KFOL.Owner.Several
