module

public import KFOL.Rounds.Filtering.RationalTable
public import KFOL.Rounds.Filtering.Segments

/-! # Rational witnesses for pair games

Unless a player is the certain winner in every equilibrium there
is a rational law with at least two positive shares. The selection
in each child uses a nonvertex whenever the child can offer one.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering.Vertices
open GameTheory GameTheory.Math.Probability GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R] {s : R → ℕ}
variable {i j : R} {A : Cell s → Set (PMF R)}

/-- A rational law, chosen to be a vertex only when it is the sole law. -/
def Witness (S : Set (PMF R)) : Prop :=
  ∃ p ∈ S, RationalLaw p ∧ ∀ w, p = PMF.pure w → S = {PMF.pure w}

omit [Fintype R] in
private theorem pure_rational (w : R) : RationalLaw (PMF.pure w) := by
  intro x
  by_cases e : x = w
  · exact ⟨1,by simp [weights,e]⟩
  exact ⟨0,by simp [weights,e]⟩

private theorem witness_round (pair : Pair s i j) (h : ∀ c, Witness (A c)) :
    Witness (roundOperator s A) := by
  classical
  choose p hp rat fixed using h
  by_cases all : Only p
  · obtain ⟨D,w,constant,stable⟩ := pinned pair all
    have eq : roundOperator s A = {PMF.pure w} := by
      apply Set.Subset.antisymm
      · rintro _ ⟨q,hq,ν,best,rfl⟩
        have agree (c) (hc : c ∈ D) : q c = p c := by
          have one := hq c
          rw [fixed c w (constant c hc),Set.mem_singleton_iff] at one
          exact one.trans (constant c hc).symm
        exact Set.mem_singleton_iff.mpr (stable q agree ν ((best_iff q ν).mp best))
      obtain ⟨μ,regular⟩ := regular_exists p
      exact Set.singleton_subset_iff.mpr ⟨p,hp,μ,(best_iff _ _).mpr regular.best,
        (stable p (fun _ _ => rfl) μ regular.best).symm⟩
    rw [eq]
    exact ⟨PMF.pure w,rfl,pure_rational w,fun _ e => by rw [e]⟩
  unfold Only at all
  push Not at all
  obtain ⟨μ,best,non⟩ := all
  obtain ⟨ν,opt,rational,supp⟩ := rational_table pair rat best
  refine ⟨play p ν,⟨p,hp,ν,(best_iff _ _).mpr opt,rfl⟩,rational,?_⟩
  intro w eq
  exfalso
  apply non w
  apply pmf_eq_pure_of_support_subset_singleton
  rw [← supp,eq,PMF.support_pure]

/-- The menus may be arbitrary finite sets, and the two movers
may be different at every round. -/
theorem rational_witness (order : ExplicitOrder R) (K : 2 ≤ Fintype.card R)
    {G : Game R} (two : TwoActive G) : Witness (G.sequentialValues order) := by
  obtain ⟨w,z,wz⟩ := Fintype.one_lt_card_iff.mp K
  induction G with
  | leaf v =>
    rw [sequentialValues_leaf]
    exact ⟨PMF.pure v,rfl,pure_rational v,fun _ e => by rw [e]⟩
  | round sizes next ih =>
    obtain ⟨⟨a,b,rest⟩,sub⟩ := two
    obtain ⟨i,j,pair⟩ := choose_pair wz rest
    rw [sequentialValues_round]
    exact witness_round pair (fun c => ih c (sub c))

end KFOL.Rounds.Game.Filtering.Vertices
