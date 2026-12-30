module

public import KFOL.Owner.Several.Local
public import KFOL.Owner.Several.Transfer

/-! # The lower bound of two variables per player plus two

Use one identity whether or not s has a guard. The two sources and all
their neighbours use the token positions. The last two variables supply
the base root and the gate.
-/

@[expose] public section

namespace KFOL.Owner.Several.Paired

open WinnerSet State Level Equational

variable {R D : Type*}

abbrev Slots (R : Type*) := Token R ⊕ Bool

abbrev rootTerm : Owner.Term D (Slots R) := .var (.inr false)
abbrev gateTerm : Owner.Term D (Slots R) := .var (.inr true)
abbrev pos (b : Bool) (s : R) : Owner.Term D (Slots R) := .var (.inl (b,s))

def central (s : R) (j : D) : Owner.Term D (Slots R) :=
  Term.guarded j rootTerm (pos false s) (pos true s)

def product (s : R) (j : D) : List D → Owner.Term D (Slots R)
  | [] => central s j
  | d :: ds => Term.guarded d rootTerm (product s j ds) gateTerm

def cover (ι : D ↪ R) (s : R) (j : D) : List D → Owner.Term D (Slots R)
  | [] => Term.step (Term.step (central s j) gateTerm) rootTerm
  | d :: ds => Term.guarded d
      (Term.guarded d (cover ι s j ds) (pos false s) (pos false (ι d)))
      (pos true s) (pos true (ι d))

variable (ι : D ↪ R) (s : R) (j : D) (v : Slots R → WinnerSet R) (k : R)

theorem through_product (ds : List D) (hr : k ∉ (v (.inr false)).val)
    (ht : k ∉ (v (.inr true)).val)
    (win : k ∈ ((players ι).eval v (product s j ds)).val) :
    k ∈ ((players ι).eval v (central s j)).val ∧
      ∀ d ∈ ds, v (.inr true) ≠ singleton (ι d) := by
  induction ds with
  | nil => exact ⟨win, by simp⟩
  | cons d ds ih =>
    simp only [product, Ops.guarded, players_guard, rootTerm, gateTerm, Ops.var,
      mem_reset, source_win, hr, ht, false_and, or_false, false_or] at win
    obtain ⟨hx,ho⟩ := ih win.2.1
    refine ⟨hx, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · rintro eq
      exact win.2.2.elim (fun h => ht (by simp [eq, h])) (fun hn => hn eq)
    · exact ho e h

theorem cover_loss (ds : List D) (amb : ((players ι).eval v (cover ι s j ds)).Ambiguous)
    (loss : k ∉ ((players ι).eval v (cover ι s j ds)).val) :
    k ∉ (v (.inr false)).val ∧ k ∉ (v (.inr true)).val ∧
    ((v (.inr true)).Ambiguous → k ∉ ((players ι).eval v (central s j)).val) ∧
    ∀ d ∈ ds, k = ι d →
      k ∉ (v (.inl (false,s))).val ∧ k ∉ (v (.inl (true,s))).val := by
  induction ds with
  | nil =>
    simp only [cover, Ops.step, players_reset, rootTerm, gateTerm, Ops.var, ambiguous_reset] at amb
    simp only [cover, Ops.step, players_reset, rootTerm, gateTerm, Ops.var, mem_reset, amb,
      true_and, not_or, not_and] at loss
    exact ⟨loss.1, loss.2.1, loss.2.2, by simp⟩
  | cons d ds ih =>
    simp only [cover, Ops.guarded, players_guard, ambiguous_reset] at amb
    simp only [cover, Ops.guarded, players_guard, pos, Ops.var, mem_reset, ambiguous_reset, amb,
      true_and, not_or] at loss
    obtain ⟨hr,ht,hg,ho⟩ := ih amb loss.1.1
    refine ⟨hr,ht,hg,?_⟩
    intro e he hk
    rcases List.mem_cons.mp he with rfl | h
    · subst k
      simp only [mem_choice_owner, not_or] at loss
      exact ⟨loss.1.2.1, loss.2.1⟩
    · exact ho e h hk

theorem valid (ds : List D) (all : ∀ r, r ≠ s → ∃ d ∈ ds, ι d = r)
    (w : Slots R → WinnerSet R) :
    (players ι).eval w (Term.step (product s j ds) (cover ι s j ds)) =
      (players ι).eval w (cover ι s j ds) := by
  apply Subtype.ext
  ext r
  rw [Ops.step, players_reset, mem_reset]
  refine ⟨fun h => h.elim id ?_, Or.inl⟩
  rintro ⟨amb,win⟩
  by_contra loss
  obtain ⟨hr,ht,hg,hs⟩ := cover_loss ι s j w r ds amb loss
  obtain ⟨hx,ho⟩ := through_product ι s j w r ds hr ht win
  have rs : r = s := by
    by_contra ne
    obtain ⟨d,hd,hdr⟩ := all r ne
    obtain ⟨ha,hb⟩ := hs d hd hdr.symm
    simp [central, rootTerm, pos, hr, source_win, ha, hb] at hx
  apply hg _ hx
  intro a ha
  by_cases ar : a = s
  · exact ht (by simp [ha, ar, rs])
  · obtain ⟨d,hd,hda⟩ := all a ar
    exact ho d hd (by rw [ha, hda])

theorem central_gain :
    (algebra ι s (ι j)).eval input (central s j) = gain := by
  simp [central, rootTerm, pos, algebra, input, both, pair, Side, Centre, add]

theorem product_gain (ds : List D) (labels : ∀ d ∈ ds, ι d ≠ s) :
    (algebra ι s (ι j)).eval input (product s j ds) = gain := by
  induction ds with
  | nil => exact central_gain ι s j
  | cons d ds ih =>
    rw [product, Ops.guarded, ih (fun e h => labels e (List.mem_cons_of_mem d h))]
    have hd := labels d List.mem_cons_self
    simp [algebra, rootTerm, gateTerm, input, both, hd, add]

theorem cover_base (ds : List D) (labels : ∀ d ∈ ds, ι d ≠ s) :
    (algebra ι s (ι j)).eval input (cover ι s j ds) = base := by
  induction ds with
  | nil =>
    rw [cover, Ops.step, Ops.step, central_gain ι s j]
    rfl
  | cons d ds ih =>
    rw [cover, Ops.guarded, Ops.guarded, ih (fun e h => labels e (List.mem_cons_of_mem d h))]
    have hd := labels d List.mem_cons_self
    simp [algebra, pos, input, both, pair, Side, hd, add]

theorem failure [Fintype R] [Fintype D]
    (all : ∀ r, r ≠ s → r ∈ Set.range ι) :
    ¬Transfers (players ι) (algebra ι s (ι j)) (2 * Fintype.card R + 2) := by
  classical
  let ds := (Finset.univ.filter (fun d => ι d ≠ s)).toList
  have labels : ∀ d ∈ ds, ι d ≠ s := by simp [ds]
  have enough : ∀ r, r ≠ s → ∃ d ∈ ds, ι d = r := by
    intro r hr
    obtain ⟨d, rfl⟩ := all r hr
    exact ⟨d, by simp [ds, hr], rfl⟩
  intro h
  have bound : Fintype.card (Slots R) ≤ 2 * Fintype.card R + 2 := by simp [Slots, Token]
  have eq := h.terms bound _ _ (valid ι s j ds enough) input
  rw [Ops.step, product_gain ι s j ds labels, cover_base ι s j ds labels] at eq
  change (gain : State R) = base at eq
  contradiction

theorem lower [Fintype R] [Fintype D] (three : Fin 3 ↪ R)
    (all : ∀ r, r ≠ s → r ∈ Set.range ι) (T : Theory (Symbol D)) :
    letI := (players ι).model
    IsBasis (WinnerSet R) T → ¬HasVariableBound T (2 * Fintype.card R + 1) := by
  obtain ⟨r,hr,_⟩ := exists_role_outside_pair three s s
  obtain ⟨d,rfl⟩ := all r hr
  let _ := (players ι).model
  let _ := (algebra ι s (ι d)).model
  intro basis small
  apply failure ι s d all
  apply basis_transfer _ _ T _ basis
  intro e he
  exact local_holds three hr ι e (small e he) (basis.models e he)

end KFOL.Owner.Several.Paired
