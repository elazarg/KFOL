module

public import KFOL.Rounds.Filtering.Perfect

/-! # Tables whose equilibrium laws are vertices

Each such table with at most two active players contains a row on
which the row player wins for sure, contains a column on which the
column player wins for sure, or is constant.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering.Vertices
open GameTheory GameTheory.Math.Probability

universe u
variable {R : Type u} {s : R → ℕ} {i j : R} {p : Cell s → PMF R}

/-- A single action guarantees the player the entire prize. -/
def Wins (p : Cell s → PMF R) (i : R) : Prop :=
  ∃ a, ∀ c : Cell s, c i = a → p c = PMF.pure i

/-- The only nontrivial menus are among the designated two. -/
def Pair (s : R → ℕ) (i j : R) : Prop :=
  i ≠ j ∧ ∀ x, x ≠ i → x ≠ j → s x = 0

theorem Pair.symm (h : Pair s i j) : Pair s j i :=
  ⟨h.1.symm,fun x a b => h.2 x b a⟩

private theorem Pair.single (h : Pair s i j) {x : R} (a : x ≠ i) (b : x ≠ j) :
    Subsingleton (Fin (s x + 1)) := by
  rw [h.2 x a b]
  exact ⟨fun a b => Fin.ext (by omega)⟩

variable [Fintype R] [DecidableEq R] {μ : Plan s}

/-- The hypothesis on the actual mixed Nash equilibria of the table. -/
def Only (p : Cell s → PMF R) : Prop :=
  ∀ μ, Best p μ → ∃ w, play p μ = PMF.pure w

omit [DecidableEq R] in
private theorem supported_zero {x : R}
    (h : ∀ c ∈ (independentProduct μ).support, p c x = 0) : play p μ x = 0 := by
  by_contra bad
  obtain ⟨c,hc,hx⟩ := (PMF.mem_support_bind_iff (independentProduct μ) p x).mp bad
  exact hx (h c hc)

omit [DecidableEq R] in
theorem supported_pure {x : R}
    (h : ∀ c ∈ (independentProduct μ).support, p c = PMF.pure x) :
    play p μ = PMF.pure x := by
  apply pmf_eq_pure_of_support_subset_singleton
  intro w hw
  obtain ⟨c,hc,hwc⟩ := (PMF.mem_support_bind_iff (independentProduct μ) p w).mp hw
  simpa [h c hc] using hwc

omit [DecidableEq R] in
private theorem pure_cell {x : R} (h : play p μ = PMF.pure x)
    {c : Cell s} (hc : c ∈ (independentProduct μ).support) : p c = PMF.pure x := by
  apply pmf_eq_pure_of_support_subset_singleton
  intro w hw
  have mem : w ∈ (play p μ).support :=
    (PMF.mem_support_bind_iff _ _ _).mpr ⟨c,hc,hw⟩
  simpa [h] using mem

private theorem cannot_gain (best : Best p μ) (zero : play p μ i = 0)
    (c : Cell s) (opp : ∀ x, x ≠ i → c x ∈ (μ x).support) : p c i = 0 := by
  by_contra bad
  let ν := Function.update μ i (PMF.pure (c i))
  have supported : c ∈ (independentProduct ν).support := by
    apply (independentProduct_support_iff _ _).mpr
    intro x
    by_cases e : x = i
    · subst x
      simp [ν]
    simpa [ν,e] using opp x e
  have positive : i ∈ (play p ν).support :=
    (PMF.mem_support_bind_iff _ _ _).mpr ⟨c,supported,bad⟩
  have h : (play p ν i).toReal ≤ (play p μ i).toReal := best i _
  rw [zero,ENNReal.toReal_zero] at h
  exact (ENNReal.toReal_pos positive ((play p ν).apply_ne_top i)).not_ge h

theorem Wins.law (h : Wins p i) (best : Best p μ) : play p μ = PMF.pure i := by
  obtain ⟨a,ha⟩ := h
  have win : play p (Function.update μ i (PMF.pure a)) = PMF.pure i := by
    apply supported_pure
    intro c hc
    apply ha c
    simpa using (independentProduct_support_iff _ _).mp hc i
  have bound := best i (PMF.pure a)
  rw [win,PMF.pure_apply_self,ENNReal.toReal_one] at bound
  have one : play p μ i = 1 := (ENNReal.toReal_eq_toReal_iff'
    ((play p μ).apply_ne_top i) (by simp)).mp (by
      simpa using le_antisymm (pmf_toReal_apply_le_one _ _) bound)
  exact pmf_eq_pure_of_support_subset_singleton _ _ (((play p μ).apply_eq_one_iff i).mp one).subset

omit [Fintype R] in
private theorem passive {x : R} (single : Subsingleton (Fin (s x + 1)))
    (μ : Plan s) (ν : PMF (Fin (s x + 1))) : Function.update μ x ν = μ := by
  have : ν = μ x := (eq_pure_of_subsingleton ν 0).trans
    (eq_pure_of_subsingleton (μ x) 0).symm
  rw [this,Function.update_eq_self]

/-- If the other active player has zero payoff at a regular profile, one
supported action makes that player indifferent among all replies. -/
private theorem win_or_zero (pair : Pair s i j) (only : Only p)
    (reg : Regular p μ) (zero : play p μ j = 0) :
    Wins p i ∨ ∀ c, p c i = 0 := by
  obtain ⟨a,ha⟩ := (μ i).support_nonempty
  have indifferent (c : Cell s) (he : c i = a) : p c j = 0 := by
    apply cannot_gain reg.best zero
    intro x xj
    by_cases xi : x = i
    · subst x
      exact he.symm ▸ ha
    obtain ⟨b,hb⟩ := (μ x).support_nonempty
    exact (pair.single xi xj).elim b (c x) ▸ hb
  obtain ⟨σ,full,reply⟩ := reg.reply i a ha
  let τ := Function.update σ i (PMF.pure a)
  have opt : Best p τ := by
    intro x ν
    by_cases xi : x = i
    · subst x
      unfold τ
      rw [Function.update_idem]
      exact reply ν
    by_cases xj : x = j
    · subst x
      have no : play p (Function.update τ j ν) j = 0 := by
        apply supported_zero
        intro c hc
        apply indifferent c
        simpa [τ,pair.1] using (independentProduct_support_iff _ _).mp hc i
      rw [no,ENNReal.toReal_zero]
      exact ENNReal.toReal_nonneg
    rw [passive (pair.single xi xj) τ ν]
  obtain ⟨w,win⟩ := only τ opt
  by_cases wi : w = i
  · subst w
    refine .inl ⟨a,fun c hc => pure_cell win ?_⟩
    apply (independentProduct_support_iff _ _).mpr
    intro x
    by_cases xi : x = i
    · subst x
      simp [τ,hc]
    simpa [τ,xi] using full x (c x)
  · have loss : play p τ i = 0 := by simp [win,PMF.pure_apply,Ne.symm wi]
    refine .inr (fun c => cannot_gain opt loss c ?_)
    intro x xi
    simpa [τ,xi] using full x (c x)

/-- Dichotomy for every fixed table of laws, without a bound on either menu. -/
theorem classify (pair : Pair s i j) (only : Only p) :
    Wins p i ∨ Wins p j ∨ ∃ w, ∀ c, p c = PMF.pure w := by
  obtain ⟨μ,reg⟩ := regular_exists p
  obtain ⟨w,win⟩ := only μ reg.best
  have wins (a b : R) (ab : Pair s a b) (wb : w ≠ b) :
      Wins p a ∨ ∀ c, p c a = 0 :=
    win_or_zero ab only reg (by simp [win,PMF.pure_apply,wb.symm])
  have impossible (a : R) (wa : w = a) (zero : ∀ c, p c a = 0) : False := by
    have no : play p μ a = 0 := supported_zero (fun c _ => zero c)
    simp [win,wa] at no
  by_cases wi : w = i
  · exact .inl ((wins i j pair (wi ▸ pair.1)).resolve_right (impossible i wi))
  rcases wins j i pair.symm wi with h|zj
  · exact .inr (.inl h)
  rcases wins i j pair (fun wj => impossible j wj zj) with h|zi
  · exact .inl h
  obtain ⟨a,ha⟩ := (μ i).support_nonempty
  obtain ⟨σ,full,_⟩ := reg.reply i a ha
  have opt : Best p σ := by
    intro x ν
    by_cases xi : x = i
    · subst x
      rw [supported_zero (μ := Function.update σ i ν) (fun c _ => zi c),ENNReal.toReal_zero]
      exact ENNReal.toReal_nonneg
    by_cases xj : x = j
    · subst x
      rw [supported_zero (μ := Function.update σ j ν) (fun c _ => zj c),ENNReal.toReal_zero]
      exact ENNReal.toReal_nonneg
    rw [passive (pair.single xi xj) σ ν]
  obtain ⟨r,hr⟩ := only σ opt
  exact .inr (.inr ⟨r,fun c =>
    pure_cell hr ((independentProduct_support_iff _ _).mpr (fun x => full x (c x)))⟩)

end KFOL.Rounds.Game.Filtering.Vertices
