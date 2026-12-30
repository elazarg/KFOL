module

public import KFOL.Owner.Several.Maximal
public import KFOL.Owner.Several.Witness

/-! # What a local witness forces at the inputs

An observed source makes a losing pair determine the other input uniquely.
An observed pair forces all the tests of the observer's own label to pass.
-/

@[expose] public section

namespace KFOL.Owner.Several

open WinnerSet

variable {D M R : Type*} {ι : D ↪ R} {A : Ops D M} {n : ℕ} {r : M}
  {p : Cut A r} {S V : Finset M} {i : D} {a b t : M}

structure Picture (ι : D ↪ R) (p : Cut A r) (S : Finset M) where
  u : M → WinnerSet R
  k : R
  mem : r ∈ S
  amb : (u r).Ambiguous
  miss : k ∉ (u r).val
  follow : ∀ x : Owner.Term D M, k ∈ ((players ι).eval u x).val →
    p.win (A.eval (restrict r S) x)

namespace Picture

variable (w : Picture ι p S)

def Paid (w : Picture ι p S) (x : M) := w.k ∈ (w.u x).val

def Sees (w : Picture ι p S) (i : D) (a b : M) :=
  w.k ∈ (choice (ι i) (w.u a) (w.u b)).val

theorem sees_iff :
    w.k ∈ ((players ι).eval w.u (sideTerm i r a b)).val ↔ w.Sees i a b := by
  simp [sideTerm, w.miss, w.amb, Sees]

theorem detects (ha : a ∈ S) (h : w.Paid a) : p.win a := by
  have hw := w.follow (.var a) h
  rwa [Ops.var, restrict_mem ha] at hw

theorem detects_pair (ha : a ∈ S) (hb : b ∈ S) (h : w.Sees i a b) :
    p.win (A.h i r a b) := by
  have hw := w.follow _ ((w.sees_iff).mpr h)
  simpa only [sideTerm, Ops.guarded, Ops.var, restrict_mem w.mem, restrict_mem ha, restrict_mem hb]
    using hw

theorem source (h : w.Sees i a b) : w.Paid a ∨ w.Paid b := by
  rw [Sees,source_win] at h
  exact h.imp And.left And.left

theorem blocks (ha : a ∈ S) (hb : b ∈ S) (h : w.Paid a)
    (no : ¬p.win (A.h i r a b)) : ι i ≠ w.k ∧ w.u b = singleton (ι i) := by
  have hh : ¬(w.k = ι i ∨ w.u b ≠ singleton (ι i)) :=
    fun h' => no (w.detects_pair ha hb ((source_win _ _ _ _).mpr (.inl ⟨h,h'⟩)))
  exact ⟨Ne.symm (not_or.mp hh).1,not_not.mp (not_or.mp hh).2⟩

theorem passes (ha : a ∈ S) (hb : b ∈ S) (h : w.Sees i a b) (d : D)
    (ht : t ∈ S) (ok : w.k = ι d ∨ w.u t ≠ singleton (ι d)) :
    p.win (A.test r (some d) t (A.h i r a b)) := by
  let X := sideTerm i r a b
  have hw := w.follow (Term.guarded d (.var r) (Term.step X (.var r)) (.var t))
  have hh := w.sees_iff.mpr h
  have hw' : w.k ∈ ((players ι).eval w.u
      (Term.guarded d (.var r) (Term.step X (.var r)) (.var t))).val := by
    rw [Ops.guarded, players_guard, Ops.var, mem_reset, source_win]
    exact .inr ⟨w.amb,.inl ⟨(mem_reset _ _ _).mpr (.inr ⟨w.amb,hh⟩),ok⟩⟩
  simpa only [Ops.guarded, Ops.step, X, sideTerm, Ops.var, restrict_mem w.mem, restrict_mem ha,
    restrict_mem hb, restrict_mem ht, Ops.test_some] using hw hw'

end Picture

variable [Fintype R]

theorem Transfers.picture (h : Transfers (players ι) A n) (p : Cut A r) (S : Finset M)
    (small : S.card ≤ n) (hr : r ∈ S) (ha : a ∈ S) (hit : p.win a) :
    ∃ w : Picture ι p S, w.Paid a := by
  obtain ⟨u,k,amb,miss,win,follow⟩ := h.restricted p S small hr (.var a)
    (by rwa [Ops.var, restrict_mem ha])
  exact ⟨⟨u,k,hr,amb,miss,follow⟩,win⟩

theorem Transfers.pair_picture (h : Transfers (players ι) A n) (p : Cut A r) (S : Finset M)
    (small : S.card ≤ n) (hr : r ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hit : p.win (A.h i r a b)) :
    ∃ w : Picture ι p S, w.Sees i a b := by
  obtain ⟨u,k,amb,miss,win,follow⟩ := h.restricted p S small hr (sideTerm i r a b) (by
    simpa only [sideTerm, Ops.guarded, Ops.var, restrict_mem hr, restrict_mem ha, restrict_mem hb] using hit)
  let w : Picture ι p S := ⟨u,k,hr,amb,miss,follow⟩
  exact ⟨w,w.sees_iff.mp win⟩

theorem Transfers.unique_block (h : Transfers (players ι) A n) (n5 : 5 ≤ n) (p : Cut A r)
    (hit : p.win a) {d e : D} (hd : ¬p.win (A.h d r a b)) (he : ¬p.win (A.h e r a b)) :
    d = e := by
  classical
  let S : Finset M := {r,a,b}
  have small : S.card ≤ n := by
    apply (Finset.card_insert_le _ _).trans
    have := Finset.card_insert_le a ({b} : Finset M)
    simp only [Finset.card_singleton] at this
    omega
  obtain ⟨w,hw⟩ := h.picture p S small (by simp [S]) (by simp [S]) hit
  have one := (w.blocks (by simp [S]) (by simp [S]) hw hd).2
  have two := (w.blocks (by simp [S]) (by simp [S]) hw he).2
  exact ι.injective (singleton_inj.mp (one.symm.trans two))

theorem Cut.Saturated.unique_test (sat : p.Saturated V (A.h i r a b))
    (h : Transfers (players ι) A n) (n5 : 5 ≤ n) (mem : t ∈ V) (loss : ¬p.win t)
    {d e : D} (hd : ¬p.Absorbs (some d) t) (he : ¬p.Absorbs (some e) t) : d = e := by
  classical
  let S : Finset M := {r,a,b,t}
  have small : S.card ≤ n := by
    apply (Finset.card_insert_le _ _).trans
    have h1 := Finset.card_insert_le a ({b,t} : Finset M)
    have h2 := Finset.card_insert_le b ({t} : Finset M)
    simp only [Finset.card_singleton] at h2
    omega
  have ha : a ∈ S := by simp [S]
  have hb : b ∈ S := by simp [S]
  obtain ⟨w,hw⟩ := h.pair_picture p S small (by simp [S]) ha hb sat.hit
  have atom : ∀ j, ¬p.Absorbs (some j) t → w.u t = singleton (ι j) := by
    intro j hj
    by_contra hn
    exact hj (sat.record _ _ mem loss (w.passes ha hb hw j (by simp [S]) (.inr hn)))
  exact ι.injective (singleton_inj.mp ((atom d hd).symm.trans (atom e he)))

end KFOL.Owner.Several
