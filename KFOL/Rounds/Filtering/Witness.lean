module

public import KFOL.Rounds.Filtering.Identification
public import KFOL.Rounds.Observation

/-! # How many single deletions can change an answer?

In a context with repeated copies, each selected continuation law requires
at most one grid point per occurrence of the filtered game. This count
includes all the branches off the equilibrium path.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering.Grid

open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [DecidableEq R] [Fintype R] {n : ℕ}

/-- Number of independent occurrences of the unknown game. -/
def occurrences : Context R → ℕ
  | .hole => 1
  | .leaf _ => 0
  | .round _ next => ∑ a, occurrences (next a)

variable (order : ExplicitOrder R) {i j k : R}

/-- The exact yes-or-no answer, before reversal by noise. -/
def yes (i j k : R) (C : Context R) (o : R) (S : Finset (Sym R n)) : Prop :=
  o ∈ possibleWinners ((C.fill (family order i j k S)).sequentialValues order)

/-- Members whose deletion from S changes this answer from yes to no. -/
def critical (i j k : R) (C : Context R) (o : R) (S : Finset (Sym R n)) :
    Finset (Sym R n) := by
  classical
  exact S.filter fun t => yes order i j k C o S ∧ ¬ yes order i j k C o (S.erase t)

variable (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
variable {S T : Finset (Sym R n)}
include ij ik jk

/-- A witness preserves the entire contextual law, including all payoffs. -/
theorem law_witness (C : Context R) (w : PMF R)
    (hw : w ∈ (C.fill (family order i j k S)).sequentialValues order) :
    ∃ T ⊆ S, T.card ≤ occurrences C ∧
      w ∈ (C.fill (family order i j k T)).sequentialValues order := by
  induction C generalizing w with
  | hole =>
    simp only [Context.fill,occurrences,family_values order ij ik jk] at hw ⊢
    rcases hw with rfl | ⟨t,ht,rfl⟩
    · exact ⟨∅,Finset.empty_subset _,by simp,.inl rfl⟩
    · exact ⟨{t},Finset.singleton_subset_iff.mpr ht,by simp,
        .inr ⟨t,Finset.mem_singleton_self _,rfl⟩⟩
  | leaf winner =>
    exact ⟨∅,Finset.empty_subset _,by simp [occurrences],hw⟩
  | round sizes next ih =>
    simp only [Context.fill,sequentialValues_round] at hw ⊢
    obtain ⟨p,hp,μ,hn,eq⟩ := hw
    choose U sub card keep using fun a => ih a (p a) (hp a)
    let T := Finset.univ.biUnion U
    have sub' (a) : U a ⊆ T := fun _ hx =>
      Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hx⟩
    refine ⟨T,?_,?_,p,?_,μ,hn,eq⟩
    · intro t ht
      obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp ht
      exact sub a ha
    · rw [occurrences]
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => card a)
    · intro a
      exact sequentialValues_context_mono (next a) order
        ((family_subset_iff order ij ik jk).mpr (sub' a)) (keep a)

theorem yes_mono (C : Context R) (o : R) (sub : S ⊆ T) :
    yes order i j k C o S → yes order i j k C o T :=
  fun h => possibleWinners_context_mono C order
    ((family_subset_iff order ij ik jk).mpr sub) h

theorem yes_witness (C : Context R) (o : R) (h : yes order i j k C o S) :
    ∃ T ⊆ S, T.card ≤ occurrences C ∧ yes order i j k C o T := by
  obtain ⟨w,hw,ho⟩ := h
  obtain ⟨T,sub,card,keep⟩ := law_witness order ij ik jk C w hw
  exact ⟨T,sub,card,w,keep,ho⟩

/-- With one use each nonconstant question asks whether S meets a fixed pool. -/
theorem pool (C : Context R) (o : R) (one : occurrences C ≤ 1) (S : Finset (Sym R n)) :
    yes order i j k C o S ↔ yes order i j k C o (∅ : Finset (Sym R n)) ∨
      ∃ t ∈ S, yes order i j k C o {t} := by
  constructor
  · intro h
    obtain ⟨T,sub,card,ht⟩ := yes_witness order ij ik jk C o h
    rcases T.eq_empty_or_nonempty with rfl | ne
    · exact .inl ht
    have size : T.card = 1 := by have := ne.card_pos; omega
    obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp size
    exact .inr ⟨t,Finset.singleton_subset_iff.mp sub,ht⟩
  · rintro (h | ⟨t,ht,h⟩)
    · exact yes_mono order ij ik jk C o (Finset.empty_subset _) h
    · exact yes_mono order ij ik jk C o (Finset.singleton_subset_iff.mpr ht) h

/-- The deletion bound for arbitrary menus and repeated independent copies. -/
theorem critical_card_le (C : Context R) (o : R) (S : Finset (Sym R n)) :
    (critical order i j k C o S).card ≤ occurrences C := by
  classical
  by_cases h : yes order i j k C o S
  · obtain ⟨T,sub,card,ht⟩ := yes_witness order ij ik jk C o h
    refine le_trans (Finset.card_le_card ?_) card
    intro t mem
    have no := (Finset.mem_filter.mp mem).2.2
    by_contra absent
    have erased : T ⊆ S.erase t := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun e => absent (e ▸ hx),sub hx⟩
    exact no (yes_mono order ij ik jk C o erased ht)
  · simp [critical,h]

end KFOL.Rounds.Game.Filtering.Grid
