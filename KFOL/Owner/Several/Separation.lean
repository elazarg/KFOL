module

public import KFOL.Owner.Several.Labels
public import KFOL.Owner.Several.Tree

/-! # A separating winner-set valuation

A local witness chooses a source and an observer. The labels then define
a single assignment reflecting wins in *every* tree. Descending to the
first winning constant preserves the tests on the path back to the root.
-/

@[expose] public section

namespace KFOL.Owner.Several

open WinnerSet

variable {D R V M : Type*} {ι : D ↪ R} {A : Ops D M} {n : ℕ} {r : M}
  {p q : Cut A r} {S : Finset M} {v : V → M} {k : R} {u : M → WinnerSet R}

structure Reflects (ι : D ↪ R) (p : Cut A r) (v : V → M) (k : R) (u : M → WinnerSet R) : Prop where
  amb : (u r).Ambiguous
  miss : k ∉ (u r).val
  left : ∀ a, p.Absorbs none (v a) → (u (v a)).Ambiguous
  right : ∀ d a, p.Absorbs (some d) (v a) → u (v a) ≠ singleton (ι d)
  wins : ∀ w : Tree D V, w.live ι k (u ∘ v) → p.win (w.value A r v)

theorem Reflects.earlier (ok : Reflects ι q v k u) (ext : p.Extends q) :
    Reflects ι p v k u :=
  ⟨ok.amb,ok.miss,fun a ha => ok.left a (ext.keeps _ _ ha),
    fun d a ha => ok.right d a (ext.keeps _ _ ha),fun w hw => ext.below _ (ok.wins w hw)⟩

theorem labels_reflect (L : Paths A) (j : D) {i : D} {e : M}
    (labels : ∀ x ∈ S, Label ι p i e k x (u x)) (pay : p.win e) (ok : p.Clear ι S e k)
    (hr : r ∈ S) (hv : ∀ x, v x ∈ S) : Reflects ι p v k u := by
  refine ⟨(labels r hr).amb.mpr (p.root_pass L j), ?_, ?_, ?_, ?_⟩
  · intro h
    exact p.root (((labels r hr).mark.mp h).symm ▸ pay)
  · exact fun a ha => (labels _ (hv a)).amb.mpr ha
  · intro d a ha
    exact ((labels _ (hv a)).test (p.safe L j ha) d).mpr ha
  intro w hw
  induction w with
  | empty => exact False.elim hw
  | join x y hx hy =>
    apply (p.fixed_join (x.fixed L j r v) (y.fixed L j r v)).mpr
    exact Or.imp hx hy hw
  | act d a b x ih =>
    change p.win (A.action r d (v a) (v b) (x.value A r v))
    by_cases win : p.win (A.h d r (v a) (v b))
    · -- The value at the bottom is already visible.
      have hj := L.act_join d r (v a) (v b) r (x.value A r v)
      let l := L.laws d
      have f := x.fixed L j r v
      have left : A.f r (x.value A r v) = x.value A r v := by
        simpa only [f] using l.reset_laws.e11 r (x.value A r v)
      rw [l.R1, f, left] at hj
      have top : p.win (A.action r d (v a) (v b) r) := by
        rwa [Ops.action, ← l.h_insert]
      have h := (p.fixed_join (l.h_root _ _ _) (l.h_root _ _ _)).mpr
        (Or.inl top : p.win (A.action r d (v a) (v b) r) ∨
          p.win (A.action r d (v a) (v b) (x.value A r v)))
      exact hj.symm ▸ h
    rcases hw with pair | ⟨ha,hb,sub⟩
    · exact (win (seen_pair L labels ok pay (hv a) (hv b) d pair)).elim
    have ga := (labels _ (hv a)).amb.mp ha
    have ka := p.amb_pass L d ga
    have lose : ¬p.win (v b) := by
      rw [(L.laws d).h_sym, p.terminal L d _ _ ka] at win
      exact win
    have kb := ((labels _ (hv b)).test lose d).mp hb
    exact (p.capture L ga kb _).mpr (ih sub)

variable [Fintype R] [Fintype D]

theorem Cut.Saturated.reflect {i : D} {a b : M} (sat : p.Saturated S (A.h i r a b))
    (L : Paths A) (three : Fin 3 ↪ R) (h : Transfers (players ι) A n)
    (small : 5 ≤ n) (wide : ¬TwoOutside ι → 2 * Fintype.card R + 2 ≤ n)
    (hr : r ∈ S) (hv : ∀ x, v x ∈ S) (ha : a ∈ S) (hb : b ∈ S) :
    ∃ k u, Reflects ι p v k u ∧ k ∈ (choice (ι i) (u a) (u b)).val := by
  classical
  obtain ⟨e,k,src,pay,ok,nt⟩ := sat.choose L h small wide
  have point (x : M) : ∃ B, x ∈ S → Label ι p i e k x B := by
    by_cases hx : x ∈ S
    · obtain ⟨B,hB⟩ := sat.label h small L three pay ok nt hx
      exact ⟨B,fun _ => hB⟩
    · exact ⟨singleton k,fun hx' => (hx hx').elim⟩
  choose u hu using point
  refine ⟨k,u,labels_reflect L i hu pay ok hr hv,?_⟩
  rcases src with rfl | rfl
  · exact paid_pair sat L hu ha hb
  · rw [choice_comm]
    rw [(L.laws i).h_sym] at sat
    exact paid_pair sat L hu hb ha

theorem separation (h : Transfers (players ι) A n) (small : 5 ≤ n)
    (wide : ¬TwoOutside ι → 2 * Fintype.card R + 2 ≤ n)
    (three : Fin 3 ↪ R) (j : D) (L : Paths A)
    (hr : r ∈ S) (hv : ∀ x, v x ∈ S) (p : Cut A r) (w : Tree D V)
    (hit : p.win (w.value A r v)) :
    ∃ k u, Reflects ι p v k u ∧ w.live ι k (u ∘ v) := by
  induction w generalizing p with
  | empty => exact (p.root hit).elim
  | join x y hx hy =>
    rcases (p.fixed_join (x.fixed L j r v) (y.fixed L j r v)).mp hit with win | win
    · obtain ⟨k,u,ok,pay⟩ := hx p win
      exact ⟨k,u,ok,.inl pay⟩
    · obtain ⟨k,u,ok,pay⟩ := hy p win
      exact ⟨k,u,ok,.inr pay⟩
  | act d a b x ih =>
    by_cases win : p.win (A.h d r (v a) (v b))
    · obtain ⟨q,ext,sat⟩ := p.maximize L j S _ win
      obtain ⟨k,u,ok,pay⟩ := sat.reflect L three h small wide hr hv (hv a) (hv b)
      exact ⟨k,u,ok.earlier ext,.inl pay⟩
    · obtain ⟨k,u,ok,pay⟩ := ih (p.after L d (v a) (v b) win) hit
      exact ⟨k,u,ok.earlier (p.after_extends L d _ _ win),.inr
        ⟨ok.left a (p.absorbs_left L),ok.right d b (p.absorbs_right L),pay⟩⟩

theorem Transfers.complete (h : Transfers (players ι) A n) (small : 5 ≤ n)
    (wide : ¬TwoOutside ι → 2 * Fintype.card R + 2 ≤ n)
    (three : Fin 3 ↪ R) (j : D) [Fintype V] (x y : Owner.Term D V)
    (valid : ∀ w, (players ι).eval w x = (players ι).eval w y) (v : V → M) :
    A.eval v x = A.eval v y := by
  classical
  have L := h.paths small three
  have W : Paths (players ι) := Transfers.paths (n := 5) (fun _ _ he => he) le_rfl three
  have eq := root_eq ι three x y valid
  let r := v x.root
  let S := Finset.univ.image v
  have mem (a : V) : v a ∈ S := Finset.mem_image_of_mem v (Finset.mem_univ _)
  have fix : A.f (A.eval v y) r = A.eval v y := by
    unfold r
    rw [eq, Tree.term_fixed L j]
  apply Cut.enough L j (Tree.term_fixed L j v x) fix
  intro p
  have both (a b : Owner.Term D V) (ra : a.root = x.root) (rb : b.root = x.root)
      (law : ∀ w, (players ι).eval w a = (players ι).eval w b)
      (ha : p.win (A.eval v a)) : p.win (A.eval v b) := by
    have eval (t : Owner.Term D V) (rt : t.root = x.root) :
        (Tree.form j t).value A r v = A.eval v t := by
      unfold r
      rw [← rt, Tree.form_eval L]
    have hit : p.win ((Tree.form j a).value A r v) := by rwa [eval a ra]
    obtain ⟨k,u,ok,win⟩ := separation h small wide three j L (mem x.root) mem p _ hit
    have real := (Tree.live_iff ι k (u ∘ v) (u r) ok.amb ok.miss _).mp win
    have he (t : Owner.Term D V) (rt : t.root = x.root) :
        (Tree.form j t).value (players ι) (u r) (u ∘ v) = (players ι).eval (u ∘ v) t := by
      have root : u r = (u ∘ v) t.root := by simp [rt,r]
      rw [root, Tree.form_eval W]
    rw [he a ra,law,← he b rb] at real
    have ans := ok.wins _ ((Tree.live_iff ι k _ _ ok.amb ok.miss _).mpr real)
    rwa [eval b rb] at ans
  exact ⟨both x y rfl eq.symm valid,both y x eq.symm rfl (fun w => (valid w).symm)⟩

end KFOL.Owner.Several
