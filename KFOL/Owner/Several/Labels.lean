module

public import KFOL.Owner.Several.Observer

/-! # A single assignment for all the tests -/

@[expose] public section

namespace KFOL.Owner.Several

open WinnerSet

variable {D M R : Type*} {ι : D ↪ R} {A : Ops D M} {n : ℕ} {r : M}
  {p : Cut A r} {V : Finset M} {i : D} {a b x e : M} {k : R}

structure Label (ι : D ↪ R) (p : Cut A r) (i : D) (e : M) (k : R)
    (x : M) (B : WinnerSet R) : Prop where
  mark : k ∈ B.val ↔ x = e
  amb : B.Ambiguous ↔ p.Absorbs none x
  test : ¬p.win x → ∀ d, B ≠ singleton (ι d) ↔ p.Absorbs (some d) x
  block : p.win x → x ≠ e → ∀ d, ¬p.win (A.h d r e x) → B = singleton (ι d)
  other : p.win x → x ≠ e → p.win (A.h i r e x) → B ≠ singleton (ι i)

theorem Cut.Saturated.label [Fintype R] (sat : p.Saturated V (A.h i r a b))
    (h : Transfers (players ι) A n) (n5 : 5 ≤ n) (L : Paths A) (three : Fin 3 ↪ R)
    (pay : p.win e) (ok : p.Clear ι V e k)
    (outside : ∀ t ∈ V, p.Neutral t → ∃ s, s ∉ Set.range ι ∧ k ≠ s) (hx : x ∈ V) :
    ∃ B, Label ι p i e k x B := by
  classical
  have never (d : R) : ¬(singleton d).Ambiguous := fun h => h d rfl
  by_cases hit : p.win x
  · have atom : ¬p.Absorbs none x := fun h => p.safe L i h hit
    by_cases xe : x = e
    · exact ⟨singleton k,by simp [xe],iff_of_false (never _) atom,fun hn => (hn hit).elim,
        fun _ hn => (hn xe).elim,fun _ hn => (hn xe).elim⟩
    by_cases block : ∃ d, ¬p.win (A.h d r e x)
    · obtain ⟨d,hd⟩ := block
      have ne : k ≠ ι d := fun eq => hd ((ok d eq.symm).2 x hx)
      refine ⟨singleton (ι d),by simp [ne,xe],iff_of_false (never _) atom,
        fun hn => (hn hit).elim,?_,?_⟩
      · intro _ _ j hj
        rw [h.unique_block n5 p pay hd hj]
      · intro _ _ hi eq
        have he := ι.injective (singleton_inj.mp eq)
        exact hd (he.symm ▸ hi)
    · obtain ⟨z,hk,hi⟩ := exists_role_outside_pair three k (ι i)
      exact ⟨singleton z,by simp [Ne.symm hk,xe],iff_of_false (never _) atom,
        fun hn => (hn hit).elim,fun _ _ d hd => (block ⟨d,hd⟩).elim,
        fun _ _ _ eq => hi (singleton_inj.mp eq)⟩
  · have xe : x ≠ e := by rintro rfl; exact hit pay
    by_cases amb : p.Absorbs none x
    · exact ⟨marker three k False,by simp [xe],iff_of_true (marker_ambiguous _ _ _) amb,
        fun _ d => iff_of_true (marker_ambiguous _ _ _ _) (p.amb_pass L d amb),
        fun hw => (hit hw).elim,fun hw => (hit hw).elim⟩
    by_cases guard : ∀ d, p.Absorbs (some d) x
    · obtain ⟨s,hs,hk⟩ := outside x hx ⟨hit,amb,guard⟩
      exact ⟨singleton s,by simp [hk,xe],iff_of_false (never _) amb,
        fun _ d => iff_of_true (fun eq => hs ⟨d,(singleton_inj.mp eq).symm⟩) (guard d),
        fun hw => (hit hw).elim,fun hw => (hit hw).elim⟩
    push Not at guard
    obtain ⟨d,hd⟩ := guard
    have ne : k ≠ ι d := fun eq => hd ((ok d eq.symm).1 x hx hit)
    refine ⟨singleton (ι d),by simp [ne,xe], iff_of_false (never _) amb,
      ?_,fun hw => (hit hw).elim,fun hw => (hit hw).elim⟩
    intro _ j
    constructor
    · intro hn
      by_contra hj
      exact hn (congrArg (fun u => WinnerSet.singleton (ι u))
        (sat.unique_test h n5 hx hit hd hj))
    · intro hj eq
      have he := ι.injective (singleton_inj.mp eq)
      exact hd (he.symm ▸ hj)

/-- Mark exactly e. Its companion cannot block the required colour. -/
theorem paid_pair {u : M → WinnerSet R} (sat : p.Saturated V (A.h i r e b)) (L : Paths A)
    (labels : ∀ x ∈ V, Label ι p i e k x (u x)) (he : e ∈ V) (hb : b ∈ V) :
    k ∈ (choice (ι i) (u e) (u b)).val := by
  have pay := (labels e he).mark.mpr rfl
  by_cases eq : b = e
  · rwa [eq,choice_self]
  apply (source_win _ _ _ _).mpr
  refine .inl ⟨pay,.inr ?_⟩
  by_cases h : p.win b
  · exact (labels b hb).other h eq sat.hit
  · exact ((labels b hb).test h i).mpr (sat.source L hb h)

/-- All indices with an absorbed ambiguity test share all their owner tests.
An observed win from a pair cannot come from a losing pair in the model. -/
theorem seen_pair {u : M → WinnerSet R} (L : Paths A)
    (labels : ∀ x ∈ V, Label ι p i e k x (u x)) (ok : p.Clear ι V e k) (pay : p.win e)
    (ha : a ∈ V) (hb : b ∈ V) (d : D) (win : k ∈ (choice (ι d) (u a) (u b)).val) :
    p.win (A.h d r a b) := by
  have source (x : M) (hx : x ∈ V) (test : k = ι d ∨ u x ≠ singleton (ι d)) :
      p.win (A.h d r e x) := by
    rcases test with eq | pass
    · exact (ok d eq.symm).2 x hx
    by_cases hit : p.win x
    · by_cases xe : x = e
      · rw [xe, (L.laws d).h_minor,p.proj]; exact pay
      · by_contra h
        exact pass ((labels x hx).block hit xe d h)
    · have h := ((labels x hx).test hit d).mp pass
      exact (p.terminal L d _ _ h).mpr pay
  rcases (source_win _ _ _ _).mp win with ⟨hk,pass⟩ | ⟨hk,pass⟩
  · rw [(labels a ha).mark.mp hk]
    exact source _ hb pass
  · rw [(labels b hb).mark.mp hk, (L.laws d).h_sym]
    exact source _ ha pass

end KFOL.Owner.Several
