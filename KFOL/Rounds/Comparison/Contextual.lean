module

public import KFOL.Rounds.Comparison.Realization
public import KFOL.Rounds.FullAbstraction

/-! # Projected inclusion and contextual comparison

The active row's positive share separates every successful reading from the
common exceptional law. The affine readout is injective on the visible
coordinates alone. These facts transfer both inclusion and equality.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Comparison
open GameTheory.Languages.Bridges.FOSGToEFG
open Seat Slot

universe u v
variable {V E F : Type u} {R : Type v} {owner : Seat ↪ R}

namespace Presentation

variable [Fintype V] (P : Presentation owner V E) (D : Presentation owner V F)
variable {z z' : V → ℝ} {q : PMF R}

theorem common_reading (h : P.project z = D.project z')
    (hq : Readout P.first P.second P.labels z q) :
    Readout D.first D.second D.labels z' q := by
  have hx := congrArg Prod.fst h
  have hy := congrArg (fun a => a.2.1) h
  have hp (r : Outside owner) := congrArg (fun a => a.2.2 r) h
  change z P.first = z' D.first at hx
  change z P.second = z' D.second at hy
  change ∀ r, z (P.labels r) = z' (D.labels r) at hp
  exact ⟨by rw [hq.1,hx], by rw [hq.2.1,hy], fun r => by rw [hq.2.2,hp]⟩

theorem common_projection (hp : Readout P.first P.second P.labels z q)
    (hd : Readout D.first D.second D.labels z' q) : P.project z = D.project z' := by
  let : Nonempty V := ⟨P.first⟩
  have hs := (scale_pos V).ne'
  apply Prod.ext
  · exact (div_left_inj₀ hs).mp (add_left_cancel
      ((div_left_inj₀ (by norm_num : (8 : ℝ) ≠ 0)).mp (hp.1.symm.trans hd.1)))
  apply Prod.ext
  · exact (div_left_inj₀ hs).mp (add_left_cancel
      ((div_left_inj₀ (by norm_num : (8 : ℝ) ≠ 0)).mp (hp.2.1.symm.trans hd.2.1)))
  funext r
  exact (div_left_inj₀ hs).mp ((div_left_inj₀ (by norm_num : (2 : ℝ) ≠ 0)).mp
    ((hp.2.2 r).symm.trans (hd.2.2 r)))

theorem image_mono (h : P.presented ⊆ D.presented) : P.image ⊆ D.image := by
  rintro q (hb | ⟨z,hz,hq⟩)
  · exact Or.inl hb
  obtain ⟨w,hw,he⟩ := h (show P.project z ∈ P.presented from ⟨z,hz,rfl⟩)
  exact Or.inr ⟨w,hw,P.common_reading D he hq⟩

variable [Fintype R] [DecidableEq R] [DecidableEq V] [Fintype E] [Fintype F]

omit [Fintype F] in
theorem image_subset_iff : P.image ⊆ D.image ↔ P.presented ⊆ D.presented := by
  refine ⟨?_, P.image_mono D⟩
  rintro h _ ⟨z,hz,rfl⟩
  obtain ⟨q,hq⟩ := P.readout hz
  rcases h (show q ∈ P.image from Or.inr ⟨z,hz,hq⟩) with hb | ⟨w,hw,hd⟩
  · exact ((P.positive hz hq).ne' hb.1).elim
  exact ⟨w,hw,P.common_projection D hq hd⟩

theorem subset_iff (order : ExplicitOrder R) :
    P.game.sequentialValues order ⊆ D.game.sequentialValues order ↔
      P.presented ⊆ D.presented := by
  rw [P.values,D.values,P.image_subset_iff D]

theorem eq_iff (order : ExplicitOrder R) :
    P.game.sequentialValues order = D.game.sequentialValues order ↔
      P.presented = D.presented := by
  rw [Set.Subset.antisymm_iff, P.subset_iff D order, D.subset_iff P order,
    Set.Subset.antisymm_iff]

end Presentation

theorem three_le [Fintype R] (owner : Seat ↪ R) : 3 ≤ Fintype.card R := by
  rw [← show Fintype.card Seat = 3 by decide]
  exact Fintype.card_le_of_embedding owner

namespace Presentation

variable [Fintype V] [Fintype E] [Fintype F] [Fintype R] [DecidableEq R] [DecidableEq V]
variable (P : Presentation owner V E) (D : Presentation owner V F)

/-- Even a single fixed observer in Boolean contexts sees inclusion. -/
theorem implication (order : ExplicitOrder R) (o : R) :
    (∀ C : Context R, C.BooleanMenus →
      o ∈ possibleWinners ((C.fill P.game).sequentialValues order) →
      o ∈ possibleWinners ((C.fill D.game).sequentialValues order)) ↔
        P.presented ⊆ D.presented :=
  (sequentialValues_subset_iff_boolean (three_le owner) order _ _ o).symm.trans
    (P.subset_iff D order)

/-- The same observer sees equality. -/
theorem equivalence (order : ExplicitOrder R) (o : R) :
    (∀ C : Context R, C.BooleanMenus →
      (o ∈ possibleWinners ((C.fill P.game).sequentialValues order) ↔
       o ∈ possibleWinners ((C.fill D.game).sequentialValues order))) ↔
        P.presented = D.presented :=
  (sequentialValues_eq_iff_boolean (three_le owner) order _ _ o).symm.trans
    (P.eq_iff D order)

end Presentation

end KFOL.Rounds.Game.Comparison
