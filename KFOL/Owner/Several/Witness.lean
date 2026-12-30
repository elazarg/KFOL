module

public import KFOL.Owner.Several.Cut

/-! # Local witnesses for a cut

On at most n inputs a single winning term can be separated from *all*
losing terms at once. The winner-set algebra has only finitely many
valuations on these inputs. A failed separation would therefore give
a finite join covering the target and an identity that transfers back.
-/

@[expose] public section

namespace KFOL.Owner.Several

open WinnerSet

variable {D R M V : Type*} {ι : D ↪ R} {A : Ops D M} {n : ℕ}

theorem Transfers.witness [Fintype R] [Fintype V]
    (h : Transfers (players ι) A n) (bound : Fintype.card V ≤ n)
    (v : V → M) (r : V) (p : Cut A (v r))
    (x : Owner.Term D V) (hit : p.win (A.eval v x)) :
    ∃ (u : V → WinnerSet R) (k : R), (u r).Ambiguous ∧ k ∉ (u r).val ∧
      k ∈ ((players ι).eval u x).val ∧
      ∀ y : Owner.Term D V, k ∈ ((players ι).eval u y).val → p.win (A.eval v y) := by
  classical
  by_contra no
  let Covers := fun (y : Owner.Term D V) (u : V → WinnerSet R) (k : R) =>
    (u r).Ambiguous → k ∈ ((players ι).eval u x).val → k ∈ ((players ι).eval u y).val
  have one : ∀ (u : V → WinnerSet R) k, ∃ y, ¬p.win (A.eval v y) ∧ Covers y u k := by
    intro u k
    by_cases good : (u r).Ambiguous ∧ k ∉ (u r).val ∧ k ∈ ((players ι).eval u x).val
    · by_contra! none
      refine no ⟨u,k,good.1,good.2.1,good.2.2,?_⟩
      intro y hy
      by_contra lose
      exact none y lose (fun _ _ => hy)
    · refine ⟨.var r, p.root, ?_⟩
      intro a b
      by_contra hh
      exact good ⟨a,hh,b⟩
  have finite_join : ∀ S : Finset ((V → WinnerSet R) × R), ∃ y, ¬p.win (A.eval v y) ∧
      ∀ a ∈ S, Covers y a.1 a.2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨.var r,p.root,by simp⟩
    | @insert a S _ ih =>
      obtain ⟨y,hy,cy⟩ := ih
      obtain ⟨z,hz,cz⟩ := one a.1 a.2
      refine ⟨Term.step (Term.step z (.var r)) (Term.step y (.var r)), ?_, ?_⟩
      · simp only [Ops.step, Ops.var, p.join, hy, hz, or_self, not_false_eq_true]
      intro b hb amb win
      simp only [Ops.step, Ops.var, players_reset, mem_reset, ambiguous_reset, amb, true_and]
      rcases Finset.mem_insert.mp hb with rfl | old
      · exact .inr (.inr (cz amb win))
      · exact .inl (.inr (cy b old amb win))
  obtain ⟨y,lose,cover⟩ := finite_join Finset.univ
  have law : ∀ u, (players ι).eval u
      (Term.step (Term.step x (.var r)) (Term.step y (.var r))) =
      (players ι).eval u (Term.step y (.var r)) := by
    intro u
    apply Subtype.ext
    ext k
    have ch : (u r).Ambiguous → k ∈ ((players ι).eval u x).val →
        k ∈ ((players ι).eval u y).val := cover (u,k) (Finset.mem_univ _)
    simp only [Ops.step, Ops.var, players_reset, mem_reset, ambiguous_reset]
    tauto
  have eq := h.terms bound _ _ law v
  simp only [Ops.step, Ops.var] at eq
  have clash := (p.join _ _).mpr (Or.inl (b := p.win (A.eval v y)) hit)
  rw [eq] at clash
  exact lose ((p.proj _).mp clash)

open scoped Classical in
/-- Arbitrary names outside the designated finite set are sent to the root. -/
noncomputable def restrict (r : M) (S : Finset M) (x : M) := if x ∈ S then x else r

@[simp] theorem restrict_mem {r x : M} {S : Finset M} (h : x ∈ S) : restrict r S x = x := by
  simp [restrict,h]

abbrev sideTerm (i : D) (r a b : M) : Owner.Term D M :=
  Term.guarded i (.var r) (.var a) (.var b)

theorem Ops.relabel_eval {N : Type*} (f : M → V) (B : Ops D N) (v : V → N)
    (t : Owner.Term D M) :
    B.eval v (t.relabel f) = B.eval (v ∘ f) t := by
  let _ := B.model
  exact FirstOrder.Language.Term.realize_relabel

theorem Transfers.restricted [Fintype R]
    (h : Transfers (players ι) A n) {r : M} (p : Cut A r) (S : Finset M)
    (small : S.card ≤ n) (hr : r ∈ S) (x : Owner.Term D M)
    (hit : p.win (A.eval (restrict r S) x)) :
    ∃ (u : M → WinnerSet R) (k : R), (u r).Ambiguous ∧ k ∉ (u r).val ∧
      k ∈ ((players ι).eval u x).val ∧
      ∀ y : Owner.Term D M, k ∈ ((players ι).eval u y).val →
        p.win (A.eval (restrict r S) y) := by
  classical
  let f : M → S := fun a => if ha : a ∈ S then ⟨a,ha⟩ else ⟨r,hr⟩
  have eq : (Subtype.val ∘ f : M → M) = restrict r S := by
    funext a
    by_cases ha : a ∈ S <;> simp [f,restrict,ha]
  have hw : p.win (A.eval (Subtype.val : S → M) (x.relabel f)) := by
    rw [Ops.relabel_eval, eq]
    exact hit
  obtain ⟨w,k,ha,hk,hx,hy⟩ :=
    h.witness (by simpa using small) (Subtype.val : S → M) ⟨r,hr⟩ p _ hw
  have fr : f r = ⟨r,hr⟩ := by simp [f,hr]
  refine ⟨w ∘ f,k,by rw [Function.comp_apply,fr]; exact ha,
    by rw [Function.comp_apply,fr]; exact hk, ?_, ?_⟩
  · rwa [Ops.relabel_eval] at hx
  · intro y h'
    have ans := hy (y.relabel f) (by rwa [Ops.relabel_eval])
    rwa [Ops.relabel_eval,eq] at ans

end KFOL.Owner.Several
