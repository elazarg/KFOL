module

public import KFOL.Rounds.Correspondence

/-! # Inclusion through contexts and rational separation of compact sets of laws -/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {Role : Type u} [Fintype Role]

section
variable [DecidableEq Role]

theorem roundOperator_mono (sizes : Role → ℕ)
    {P Q : ((i : Role) → Fin (sizes i + 1)) → Set (PMF Role)}
    (h : ∀ a, P a ⊆ Q a) : roundOperator sizes P ⊆ roundOperator sizes Q := by
  rintro law ⟨p, hp, μ, nash, hlaw⟩
  exact ⟨p, fun a => h a (hp a), μ, nash, hlaw⟩

/-- Holes may occur at multiple, independently played public histories. -/
theorem sequentialValues_context_mono (F : Context Role) {G H : Game Role}
    (order : ExplicitOrder Role) (h : G.sequentialValues order ⊆ H.sequentialValues order) :
    (F.fill G).sequentialValues order ⊆ (F.fill H).sequentialValues order := by
  induction F with
  | hole => exact h
  | leaf => exact Set.Subset.rfl
  | round sizes next ih =>
    simp only [Context.fill, sequentialValues_round]
    exact roundOperator_mono sizes ih

theorem possibleWinners_context_mono (F : Context Role) {G H : Game Role}
    (order : ExplicitOrder Role) (h : G.sequentialValues order ⊆ H.sequentialValues order) :
    possibleWinners ((F.fill G).sequentialValues order) ⊆
      possibleWinners ((F.fill H).sequentialValues order) := by
  rintro o ⟨law, hlaw, ho⟩
  exact ⟨law, sequentialValues_context_mono F order h hlaw, ho⟩

end

/-- A single rational lower bound separates a point from a nonempty compact
set in the probability simplex. Zero coordinates of the point are allowed. -/
theorem rational_threshold_lt {Y : Set (Role → ℝ)} {p : Role → ℝ}
    (compact : IsCompact Y) (ne : Y.Nonempty)
    (simplex : ∀ q ∈ Y, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1)
    (nonneg : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) (miss : p ∉ Y) :
    ∃ t : Role → ℚ, (∀ i, 0 ≤ t i ∧ (t i : ℝ) ≤ p i ∧ t i < 1) ∧
      (∃ k, 0 < t k) ∧ ∀ q ∈ Y, ∃ i, q i < (t i : ℝ) := by
  classical
  let T := {t : Role → ℚ // ∀ i, 0 ≤ t i ∧ (t i : ℝ) ≤ p i ∧ t i < 1}
  let : Nonempty T := ⟨⟨fun _ => 0, fun i => by simp [nonneg i]⟩⟩
  let U : T → Set (Role → ℝ) := fun t => ⋃ i, {q | q i < (t.val i : ℝ)}
  have op : ∀ t, IsOpen (U t) :=
    fun _ => isOpen_iUnion fun i => isOpen_lt (continuous_apply i) continuous_const
  have cover : Y ⊆ ⋃ t, U t := by
    intro q hq
    obtain ⟨hn, hs⟩ := simplex q hq
    have deficit : ∃ i, q i < p i := by
      by_contra! h
      have eq : p = q := by
        funext i
        apply le_antisymm (h i)
        by_contra! hi
        have bad := Finset.sum_lt_sum (s := Finset.univ) (f := p) (g := q)
          (fun j _ => h j) ⟨i, Finset.mem_univ i, hi⟩
        rw [mass, hs] at bad
        exact lt_irrefl _ bad
      exact miss (eq.symm ▸ hq)
    obtain ⟨i, hi⟩ := deficit
    obtain ⟨r, hr, rp⟩ := exists_rat_btwn hi
    have hr0 : 0 ≤ r := by exact_mod_cast (hn i).trans hr.le
    have hr1 : r < 1 := by
      have hi1 := Finset.single_le_sum (f := p) (fun j _ => nonneg j) (Finset.mem_univ i)
      rw [mass] at hi1
      exact_mod_cast rp.trans_le hi1
    let t : T := ⟨fun j => if j = i then r else 0, by
      intro j
      by_cases hj : j = i
      · subst j
        simp [hr0, rp.le, hr1]
      · simp [hj, nonneg j]⟩
    exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨i, by simpa [t] using hr⟩⟩
  have directed : Directed (· ⊆ ·) U := by
    intro a b
    let c : T := ⟨fun i => max (a.val i) (b.val i), fun i => by
      exact ⟨(a.property i).1.trans (le_max_left _ _), by
        rw [Rat.cast_max]
        exact max_le (a.property i).2.1 (b.property i).2.1,
        max_lt (a.property i).2.2 (b.property i).2.2⟩⟩
    have sub (t : T) (ht : ∀ i, t.val i ≤ c.val i) : U t ⊆ U c := by
      intro q hq
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
      have hcast : (t.val i : ℝ) ≤ (c.val i : ℝ) := by exact_mod_cast ht i
      exact Set.mem_iUnion.mpr ⟨i, lt_of_lt_of_le hi hcast⟩
    exact ⟨c, sub a (fun _ => le_max_left _ _), sub b (fun _ => le_max_right _ _)⟩
  obtain ⟨t, ht⟩ := compact.elim_directed_cover U op cover directed
  refine ⟨t.val, t.property, ?_, fun q hq => Set.mem_iUnion.mp (ht hq)⟩
  obtain ⟨q,hq⟩ := ne
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (ht hq)
  exact ⟨k, by exact_mod_cast lt_of_le_of_lt ((simplex q hq).1 k) hk⟩

theorem rational_threshold {Y : Set (Role → ℝ)} {p : Role → ℝ}
    (compact : IsCompact Y) (ne : Y.Nonempty)
    (simplex : ∀ q ∈ Y, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1)
    (nonneg : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) (miss : p ∉ Y) :
    ∃ t : Role → ℚ, (∀ i, 0 ≤ t i ∧ (t i : ℝ) ≤ p i) ∧
      (∃ k, 0 < t k) ∧ ∀ q ∈ Y, ∃ i, q i < (t i : ℝ) := by
  obtain ⟨t, ht, hk, hm⟩ := rational_threshold_lt compact ne simplex nonneg mass miss
  exact ⟨t, fun i => ⟨(ht i).1, (ht i).2.1⟩, hk, hm⟩

end KFOL.Rounds.Game
