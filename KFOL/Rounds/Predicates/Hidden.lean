module

public import KFOL.Rounds.Predicates.Projected

/-! # Hidden cube coordinates also admit one-occurrence experiments -/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R H W : Type u}

namespace Circuit

variable (C : Circuit ((H × R) ⊕ W))

def projectedPredicate : Predicate R H C.W C.E where
  equations e := (C.valid e).choose
  signal := C.output true
  coord h i := C.input (.inl (h,i))

theorem projectedPredicate_iff (q : H → PMF R) :
    (∃ s, 0 < s ∧ C.projectedPredicate.holds s q) ↔
      ∃ w, Slot.InCube w ∧ ∃ y, C.Emits (Sum.elim (coordinates q) w) y ∧ 0 < y true := by
  constructor
  · rintro ⟨_,hs,x,⟨hx,he⟩,rfl,hc⟩
    refine ⟨fun i => x (C.input (.inr i)),fun i => hx _,x ∘ C.output,
      ⟨x,hx,?_,?_,rfl⟩,hs⟩
    · intro e
      exact ((C.valid e).choose_spec x).symm.trans (he e)
    · funext k
      rcases k with ⟨h,i⟩ | w
      · exact hc h i
      · rfl
  · rintro ⟨_,_,_,⟨x,hx,he,hi,rfl⟩,hs⟩
    refine ⟨x (C.output true),hs,x,⟨hx,?_⟩,rfl,fun h i => congrFun hi (.inl (h,i))⟩
    intro e
    exact ((C.valid e).choose_spec x).trans (he e)

end Circuit

variable [Fintype R] [Fintype H] [DecidableEq R] [Nonempty H]

theorem Projected.realize {S : (H × R → ℝ) → Prop} (h : Projected S)
    (K : 3 ≤ Fintype.card R) (o : R) :
    ∃ C : OneRoundContext R H, ∀ (G : H → Game R) (order : ExplicitOrder R),
      o ∈ possibleWinners ((C.fill G).sequentialValues order) ↔
        ∃ q : H → PMF R, (∀ h, q h ∈ (G h).sequentialValues order) ∧ S (coordinates q) := by
  classical
  obtain ⟨W,hW,T,ht,hs⟩ := h
  obtain ⟨D,hd⟩ := ht.questions.1
  obtain ⟨C,hc⟩ := D.projectedPredicate.realize K o
  refine ⟨C,fun G order => ?_⟩
  rw [(hc G order).1]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  rw [D.projectedPredicate_iff,hs]
  refine exists_congr fun w => and_congr_right fun hw => ?_
  have hcube : Slot.InCube (Sum.elim (coordinates q) w) := by
    rintro (i | j)
    · exact coordinates_cube q i
    · exact hw j
  exact (hd _ hcube).2.symm

end KFOL.Rounds.Game.Predicates
