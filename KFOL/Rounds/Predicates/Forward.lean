module

public import KFOL.Rounds.Predicates.Semialgebraic

/-! # One experiment for every rational semialgebraic question

The statement is uniform in the supplied games and in serialization order.
It allows empty truth sets, strict inequalities and independent selections
from repeated copies of a game. The context has one distinguished cell for
each occurrence, with deterministic lottery subgames elsewhere.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R H : Type u}

/-- One vector of coordinates for all selected laws. -/
def coordinates (q : H → PMF R) (k : H × R) : ℝ := weights (q k.1) k.2

theorem coordinates_cube (q : H → PMF R) : Slot.InCube (coordinates q) :=
  fun k => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using (q k.1).coe_le_one k.2)⟩

namespace Circuit

variable (C : Circuit (H × R))

def predicate : Predicate R H C.W C.E where
  equations e := (C.valid e).choose
  signal := C.output true
  coord h i := C.input (h,i)

theorem predicate_iff (q : H → PMF R) :
    (∃ s, 0 < s ∧ C.predicate.holds s q) ↔
      ∃ y, C.Emits (coordinates q) y ∧ 0 < y true := by
  constructor
  · rintro ⟨_,hs,x,⟨hx,he⟩,rfl,hc⟩
    refine ⟨x ∘ C.output,⟨x,hx,?_,?_,rfl⟩,hs⟩
    · intro e
      exact ((C.valid e).choose_spec x).symm.trans (he e)
    · funext k
      exact hc k.1 k.2
  · rintro ⟨_,⟨x,hx,he,hi,rfl⟩,hs⟩
    refine ⟨x (C.output true),hs,x,⟨hx,?_⟩,rfl,fun h i => congrFun hi (h,i)⟩
    intro e
    exact ((C.valid e).choose_spec x).trans (he e)

end Circuit

variable [Fintype R] [Fintype H] [DecidableEq R] [Nonempty H]
variable {S : (H × R → ℝ) → Prop}

/-- The entire forward direction. Every observer can ask every finite
Boolean combination of rational polynomial inequalities in the selected
probabilities, using each labelled input exactly once. -/
theorem Semialgebraic.realize (h : Semialgebraic S) (K : 3 ≤ Fintype.card R) (o : R) :
    ∃ C : OneRoundContext R H, ∀ (G : H → Game R) (order : ExplicitOrder R),
      o ∈ possibleWinners ((C.fill G).sequentialValues order) ↔
        ∃ q : H → PMF R, (∀ h, q h ∈ (G h).sequentialValues order) ∧ S (coordinates q) := by
  classical
  obtain ⟨D,hd⟩ := h.questions.1
  obtain ⟨C,hc⟩ := D.predicate.realize K o
  refine ⟨C,fun G order => ?_⟩
  rw [(hc G order).1]
  exact exists_congr fun q => and_congr_right fun _ =>
    (D.predicate_iff q).trans (hd _ (coordinates_cube q)).2.symm

end KFOL.Rounds.Game.Predicates
