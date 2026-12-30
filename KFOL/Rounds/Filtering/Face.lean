module

public import KFOL.Rounds.Filtering.Side

/-! # Any finite set of rational laws in the relative interior of one face

Distinct probability vectors differ at two or more coordinates. If the
support is fixed, these coordinates give the common positive shares
needed to combine the two sides of a split.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering
open GameTheory.Math.Probability PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

universe u v
variable {R : Type u} {I : Type v} [DecidableEq R] [Fintype R]
variable (order : ExplicitOrder R)

section Indexed
variable [Fintype I] [Nonempty I]

/-- Realization when a pair of common positive coordinates separates
each pair of indices. The coordinates may depend on the pair. -/
theorem rational_menu (q : I → R → ℚ) (nonneg : ∀ t x, 0 ≤ q t x)
    (total : ∀ t, ∑ x, q t x = 1)
    (sep : ∀ a b, a ≠ b → ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (∀ t, 0 < q t i ∧ 0 < q t j) ∧ q a i ≠ q b i) :
    ∃ G : Game R, small G ∧
      ∀ w, w ∈ G.sequentialValues order ↔ ∃ t, ∀ x, weights w x = (q t x : ℝ) := by
  let h (t : I) := (realize order (q t) (nonneg t) (total t)).some
  let p (t : I) := (h t).law
  have pays (t x) : weights (p t) x = (q t x : ℝ) := (h t).pays x
  have good : Separated p := by
    intro a b ab
    obtain ⟨i,j,k,ij,ik,jk,pos,diff⟩ := sep a b ab
    refine ⟨i,j,k,ij,ik,jk,fun t => ?_,?_⟩
    · rw [Positive,pays,pays]
      exact_mod_cast pos t
    · rw [pays,pays]
      exact_mod_cast diff
  obtain ⟨G,hG,law,_⟩ := side_game order good (fun t => (h t).game)
    (fun t => (h t).size) (fun t => (h t).unique) Finset.univ Finset.univ_nonempty
  refine ⟨G,hG,fun w => ?_⟩
  rw [law]
  constructor
  · rintro ⟨t,_,rfl⟩
    exact ⟨t,pays t⟩
  · rintro ⟨t,hw⟩
    exact ⟨t,Finset.mem_univ _,weights_injective (funext fun x => (pays t x).trans (hw x).symm)⟩

/-- The side game for monotone tests. No bound on the share ratio is needed. -/
theorem rational_side {i j k : R} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (q : I → R → ℚ) (nonneg : ∀ t x, 0 ≤ q t x)
    (total : ∀ t, ∑ x, q t x = 1) (pos : ∀ t, 0 < q t i ∧ 0 < q t j)
    (distinct : Function.Injective (fun t => q t i)) :
    ∃ G : Game R, small G ∧
      ∀ w, w ∈ G.sequentialValues order ↔ ∃ t, ∀ x, weights w x = (q t x : ℝ) :=
  rational_menu order q nonneg total fun _ _ ne =>
    ⟨i,j,k,ij,ik,jk,pos,fun eq => ne (distinct eq)⟩

end Indexed

private theorem third (K : 3 ≤ Fintype.card R) {i j : R} (ij : i ≠ j) :
    ∃ k, i ≠ k ∧ j ≠ k := by
  by_contra! two
  have sub : Finset.univ ⊆ ({i,j} : Finset R) := by
    intro x _
    by_cases e : x = i
    · exact Finset.mem_insert.mpr (.inl e)
    exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (two x (Ne.symm e)).symm))
  have card := Finset.card_le_card sub
  simp [ij] at card
  omega

private theorem second_change {a b : R → ℚ} {i : R}
    (ha : ∑ x, a x = 1) (hb : ∑ x, b x = 1) (diff : a i ≠ b i) :
    ∃ j, i ≠ j ∧ a j ≠ b j := by
  by_contra! one
  have total : ∑ x, (a x - b x) = 0 := by rw [Finset.sum_sub_distrib,ha,hb,sub_self]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun x _ ne => sub_eq_zero.mpr (one x ne.symm))] at total
  exact diff (sub_eq_zero.mp total)

/-- Any finite nonempty set of rational laws with a common support, including
a singleton vertex, is realized exactly with at most two binary decisions per round. -/
theorem in_face (K : 3 ≤ Fintype.card R) (S : Finset (R → ℚ)) (ne : S.Nonempty)
    (nonneg : ∀ q ∈ S, ∀ x, 0 ≤ q x) (total : ∀ q ∈ S, ∑ x, q x = 1)
    (common : ∀ p ∈ S, ∀ q ∈ S, ∀ x, 0 < p x → 0 < q x) :
    ∃ G : Game R, small G ∧
      ∀ w, w ∈ G.sequentialValues order ↔ ∃ q ∈ S, ∀ x, weights w x = (q x : ℝ) := by
  let _ : Nonempty S := ne.to_subtype
  let q (a : S) : R → ℚ := a.val
  have sep : ∀ a b : S, a ≠ b → ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (∀ t : S, 0 < q t i ∧ 0 < q t j) ∧ q a i ≠ q b i := by
    intro a b ab
    have diff : q a ≠ q b := fun e => ab (Subtype.ext e)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp diff
    obtain ⟨j,ij,hj⟩ := second_change (total _ a.property) (total _ b.property) hi
    obtain ⟨k,ik,jk⟩ := third K ij
    have pos (x) (d : q a x ≠ q b x) (t : S) : 0 < q t x := by
      rcases (nonneg _ a.property x).eq_or_lt with z|gt
      · have positive : 0 < q b x :=
          lt_of_le_of_ne (nonneg _ b.property x) (fun e => d (z.symm.trans e))
        exact common _ b.property _ t.property x positive
      exact common _ a.property _ t.property x gt
    exact ⟨i,j,k,ij,ik,jk,fun t => ⟨pos i hi t,pos j hj t⟩,hi⟩
  obtain ⟨G,hG,law⟩ := rational_menu order q (fun t => nonneg _ t.property)
    (fun t => total _ t.property) sep
  refine ⟨G,hG,fun w => ?_⟩
  rw [law]
  exact ⟨fun ⟨t,ht⟩ => ⟨t.val,t.property,ht⟩, fun ⟨t,ht,eq⟩ => ⟨⟨t,ht⟩,eq⟩⟩

end KFOL.Rounds.Game.Filtering
