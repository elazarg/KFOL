module

public import KFOL.Rounds.Predicates.Correctness

/-! # The exact projection characterization and a one-round normal form

The class of questions is characterized without quantifier elimination.
Every context gives a rational semialgebraic relation with an explicit
finite cube of witnesses. Every such projection is already realizable
by one simultaneous round followed by the holes or numerical lotteries.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R H : Type u} [Fintype R] [DecidableEq R]

namespace Template
variable (C : Template R H) (o : R)

def question (a : H × R → ℝ) : Prop :=
  ∃ y, Slot.InCube y ∧ C.relation (Sum.elim a y) ∧ 0 < y o

theorem projected_question : Projected (C.question o) := by
  have h : Projected (fun z : Boundary R H → ℝ => C.relation z ∧ 0 < z (.inr o)) :=
    C.projected.both (Projected.of_semi (Semialgebraic.strict (Polynomial.input _)))
  exact h.exists_cube

theorem fixed_iff (q : H → PMF R) :
    C.question o (coordinates q) ↔ o ∈ possibleWinners (C.selected q) := by
  constructor
  · rintro ⟨y,_,hy,hp⟩
    obtain ⟨p,he,rfl⟩ := (C.relation_iff q y).mp hy
    exact ⟨p,he,mem_of_weight_pos hp⟩
  · rintro ⟨p,he,hp⟩
    have hc : Slot.InCube (weights p) :=
      fun i => ⟨ENNReal.toReal_nonneg,ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using p.coe_le_one i)⟩
    exact ⟨weights p,hc,(C.relation_iff q _).mpr ⟨p,he,rfl⟩,
      ENNReal.toReal_pos hp (p.apply_ne_top _)⟩

theorem converse (hc : C.separated) (G : H → Game R) (order : ExplicitOrder R) :
    o ∈ possibleWinners ((C.fill G).sequentialValues order) ↔
      ∃ q : H → PMF R, (∀ h, q h ∈ (G h).sequentialValues order) ∧
        C.question o (coordinates q) := by
  constructor
  · rintro ⟨p,hp,hwin⟩
    obtain ⟨q,hq,he⟩ := (C.selected_iff G order hc p).mp hp
    exact ⟨q,hq,(C.fixed_iff o q).mpr ⟨p,he,hwin⟩⟩
  · rintro ⟨q,hq,h⟩
    obtain ⟨p,hp,hwin⟩ := (C.fixed_iff o q).mp h
    exact ⟨p,C.selected_subset G order hq hp,hwin⟩

variable [Fintype H] [Nonempty H]

/-- For a fixed observer, arbitrary depth above the holes can be replaced
by one round. The replacement has exactly one occurrence of each label. -/
theorem flatten (hc : C.separated) (K : 3 ≤ Fintype.card R) :
    ∃ D : OneRoundContext R H, ∀ (G : H → Game R) (order : ExplicitOrder R),
      o ∈ possibleWinners ((C.fill G).sequentialValues order) ↔
        o ∈ possibleWinners ((D.fill G).sequentialValues order) := by
  obtain ⟨D,hd⟩ := (C.projected_question o).realize K o
  exact ⟨D,fun G order => (C.converse o hc G order).trans (hd G order).symm⟩

end Template

/-- Exact characterization by existential projection on finite cubes.
The two directions use the same player names, observer and hole labels. -/
theorem expressible_iff [Fintype H] [Nonempty H] (K : 3 ≤ Fintype.card R)
    (o : R) (F : (H → Game R) → Prop) :
    (∃ C : Template R H, C.once ∧ ∀ (G : H → Game R) (order : ExplicitOrder R),
      F G ↔ o ∈ possibleWinners ((C.fill G).sequentialValues order)) ↔
    ∃ S : (H × R → ℝ) → Prop, Projected S ∧ ∀ (G : H → Game R) (order : ExplicitOrder R),
      F G ↔ ∃ q : H → PMF R, (∀ h, q h ∈ (G h).sequentialValues order) ∧ S (coordinates q) := by
  constructor
  · rintro ⟨C,hc,he⟩
    exact ⟨C.question o,C.projected_question o,
      fun G order => (he G order).trans (C.converse o hc.1 G order)⟩
  · rintro ⟨S,hs,he⟩
    obtain ⟨C,hc⟩ := hs.realize K o
    refine ⟨C.template,C.template_once,fun G order => ?_⟩
    rw [C.template_fill]
    exact (he G order).trans (hc G order).symm

end KFOL.Rounds.Game.Predicates
