module

public import KFOL.Owner.Several.Actions

/-! # An expression tree for common-root values

Keep joins as binary nodes. Distributing every action through them
would produce the list of words used in the written proof.
-/

@[expose] public section

namespace KFOL.Owner.Several

open WinnerSet

variable {D R M V : Type*} {A : Ops D M}

inductive Tree (D V : Type*)
  | empty
  | join (p q : Tree D V)
  | act (i : D) (a b : V) (p : Tree D V)

namespace Tree

def value (A : Ops D M) (r : M) (v : V → M) : Tree D V → M
  | empty => r
  | join p q => A.f (value A r v p) (value A r v q)
  | act i a b p => A.action r i (v a) (v b) (value A r v p)

theorem fixed (L : Paths A) (j : D) (r : M) (v : V → M) (w : Tree D V) :
    A.f (w.value A r v) r = w.value A r v := by
  induction w with
  | empty => exact (L.laws j).R1 _
  | join p q _ hq =>
    rw [value]
    simpa only [hq] using (L.laws j).reset_laws.e8 (p.value A r v) (q.value A r v) r
  | act i _ _ _ _ => exact (L.laws i).h_root _ _ _

def live (ι : D ↪ R) (k : R) (u : V → WinnerSet R) : Tree D V → Prop
  | empty => False
  | join p q => live ι k u p ∨ live ι k u q
  | act i a b p => k ∈ (choice (ι i) (u a) (u b)).val ∨
      ((u a).Ambiguous ∧ u b ≠ singleton (ι i) ∧ live ι k u p)

theorem gate (k i : R) (a b x : WinnerSet R) :
    k ∈ (choice i (x.reset a) b).val ↔ k ∈ (choice i a b).val ∨
      (a.Ambiguous ∧ b ≠ singleton i ∧ k ∈ x.val) := by
  simp only [source_win, mem_reset, ne_eq, reset_eq_singleton]
  by_cases h : k = i
  · subst k
    by_cases hb : b = singleton i
    · simp [hb]
    · tauto
  · tauto

theorem live_iff (ι : D ↪ R) (k : R) (u : V → WinnerSet R) (r : WinnerSet R)
    (amb : r.Ambiguous) (miss : k ∉ r.val) (w : Tree D V) :
    w.live ι k u ↔ k ∈ (w.value (players ι) r u).val := by
  have am (t : Tree D V) : (t.value (players ι) r u).Ambiguous := by
    induction t with
    | empty => exact amb
    | join p q _ hq => simpa only [value,players_reset,ambiguous_reset] using hq
    | act i _ _ _ _ => exact (ambiguous_reset _ _).mpr amb
  induction w with
  | empty => simp [live,value,miss]
  | join p q hp hq =>
    simp only [live, value, players_reset, mem_reset, hp, hq, am q, true_and, or_comm]
  | act i a b p hp =>
    simp only [live, value, Ops.action, players_guard, players_reset, mem_reset, gate, hp, amb,
      miss,false_or,true_and]

def form (j : D) : Owner.Term D V → Tree D V
  | .var a => act j a a empty
  | .func .reset t => join (act j (Term.root (t 1)) (Term.root (t 1)) (form j (t 0))) (form j (t 1))
  | .func (.guarded i) t =>
    join (form j (t 0)) (act j (Term.root (t 0)) (Term.root (t 0))
      (join (act i (Term.root (t 1)) (Term.root (t 2)) (form j (t 1)))
        (act i (Term.root (t 2)) (Term.root (t 1)) (form j (t 2)))))

theorem term_fixed (L : Paths A) (j : D) (v : V → M) (x : Owner.Term D V) :
    A.f (A.eval v x) (v x.root) = A.eval v x := by
  induction x using Term.induction_owner with
  | var => exact (L.laws j).R1 _
  | step x y _ hy =>
    rw [Ops.step, Term.root_step]
    simpa only [hy] using (L.laws j).reset_laws.e8 (A.eval v x) (A.eval v y) (v y.root)
  | guarded i x y z hx _ _ =>
    let l := L.laws i
    have he := l.h_expand (v x.root) (A.eval v y) (A.eval v z) (A.eval v x)
    rw [hx] at he
    rw [Ops.guarded,Term.root_guarded,he]
    simpa only [l.h_root] using l.reset_laws.e8 (A.eval v x)
      (A.h i (v x.root) (A.eval v y) (A.eval v z)) (v x.root)

theorem form_value (L : Paths A) (j : D) (v : V → M) (r : M) (x : Owner.Term D V) :
    (form j x).value A r v = A.f (A.eval v x) r := by
  induction x using Term.induction_owner with
  | var a =>
    change A.action r j (v a) (v a) r = A.f (v a) r
    rw [← L.diagonal,Ops.test_none,(L.laws j).R2]
  | step x y hx hy =>
    change A.f (A.action r j (v y.root) (v y.root) ((form j x).value A r v))
      ((form j y).value A r v) = _
    rw [hx, hy, ← L.diagonal, Ops.step]
    exact ((L.laws j).project_reset _ _ _ _ (term_fixed L j v y)).symm
  | guarded i x y z hx hy hz =>
    change A.f ((form j x).value A r v) (A.action r j (v x.root) (v x.root)
      (A.f (A.action r i (v y.root) (v z.root) ((form j y).value A r v))
        (A.action r i (v z.root) (v y.root) ((form j z).value A r v)))) = _
    rw [hx, hy, hz, ← L.diagonal, Ops.guarded]
    exact ((L.laws i).project_guarded _ _ _ _ _ _ _ (term_fixed L j v x)
      (term_fixed L j v y) (term_fixed L j v z)).symm

theorem form_eval (L : Paths A) (j : D) (v : V → M) (x : Owner.Term D V) :
    (form j x).value A (v x.root) v = A.eval v x := by
  rw [form_value L, term_fixed L j]

end Tree
end KFOL.Owner.Several
