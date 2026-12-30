module

public import KFOL.Owner.Several.Cut

/-! # Maximal sets of absorbed tests -/

@[expose] public section

namespace KFOL.Owner.Several.Cut

variable {D M : Type*} {A : Ops D M} {r : M} {p q u : Cut A r}

structure Extends (p q : Cut A r) : Prop where
  below : ∀ x, q.win x → p.win x
  keeps : ∀ (d : Option D) t, p.Absorbs d t → q.Absorbs d t

theorem refl (p : Cut A r) : Extends p p := ⟨fun _ => id, fun _ _ => id⟩

theorem Extends.trans (hp : Extends p q) (hq : Extends q u) : Extends p u :=
  ⟨fun x h => hp.below x (hq.below x h), fun d t h => hq.keeps d t (hp.keeps d t h)⟩

theorem after_extends (p : Cut A r) (L : Paths A) (i : D) (a b : M)
    (lose : ¬p.win (A.h i r a b)) : Extends p (p.after L i a b lose) :=
  ⟨fun _ h => p.after_implies L h, fun _ _ h => p.persists L h⟩

theorem adjoin (p : Cut A r) (L : Paths A) (j : D) (d : Option D) (t : M)
    (safe : ¬p.win t) :
    ∃ q : Cut A r, Extends p q ∧ q.Absorbs d t ∧
      ∀ x, q.win x ↔ p.win (A.test r d t x) := by
  cases d with
  | none =>
    have hc : ¬p.win (A.h j r t t) := by rwa [(L.laws j).h_minor,p.proj]
    exact ⟨_, p.after_extends L j t t hc, p.absorbs_left L,
      fun x => iff_of_eq (congrArg p.win (L.diagonal j r t x).symm)⟩
  | some i =>
    have hc : ¬p.win (A.h i r r t) := by rwa [L.minor,p.proj]
    exact ⟨_, p.after_extends L i r t hc, p.absorbs_right L, fun _ => Iff.rfl⟩

/-- On safe inputs, a surviving observation records precisely the tests
that can be appended without changing the cut. -/
structure Saturated (p : Cut A r) (V : Finset M) (X : M) : Prop where
  hit : p.win X
  record : ∀ d t, t ∈ V → ¬p.win t → p.win (A.test r d t X) → p.Absorbs d t

theorem maximize [Fintype D] (p : Cut A r) (L : Paths A) (j : D) (V : Finset M)
    (X : M) (hit : p.win X) :
    ∃ q, Extends p q ∧ Saturated q V X := by
  classical
  let tests := fun q : Cut A r => {u : Option D × V | q.Absorbs u.1 u.2}
  let F := {s | ∃ q, Extends p q ∧ q.win X ∧ tests q = s}
  have hf : F.Nonempty := ⟨_,p,refl p,hit,rfl⟩
  obtain ⟨s,⟨q,ext,hq,rfl⟩,best⟩ := (Set.toFinite F).exists_maximalFor id F hf
  refine ⟨q,ext,hq,?_⟩
  intro d t ht safe keep
  obtain ⟨q',more,extra,ap⟩ := q.adjoin L j d t safe
  have hn : tests q' ∈ F := ⟨_, ext.trans more,(ap X).mpr keep,rfl⟩
  have sub : tests q ⊆ tests q' := fun _ h => more.keeps _ _ h
  exact (show tests q' ⊆ tests q from best hn sub) (a := (d,⟨t,ht⟩)) extra

theorem root_pass (p : Cut A r) (L : Paths A) (j : D) : p.Absorbs none r := by
  intro x
  rw [L.diagonal j, L.root, p.proj]

theorem terminal (p : Cut A r) (L : Paths A) (i : D) (a b : M)
    (h : p.Absorbs (some i) b) :
    p.win (A.h i r a b) ↔ p.win a := by
  have e := (L.laws i).terminal r a b
  rw [← h, ← h a, Ops.test_some, Ops.test_some, (L.laws i).h_root]
  rw [e]

theorem Saturated.source (L : Paths A) {i : D} {a b : M} {V : Finset M}
    (H : p.Saturated V (A.h i r a b)) (mem : b ∈ V) (loss : ¬p.win b) :
    p.Absorbs (some i) b := by
  let l := L.laws i
  have weak := l.terminal_weak r a b
  rw [l.h_root, l.h_root] at weak
  have h := (p.fixed_join (l.h_root r a b) (l.h_root r (A.f a r) b)).mpr (.inl H.hit)
  rw [weak] at h
  apply H.record _ _ mem loss
  rwa [Ops.test_some, l.h_root, l.terminal]

end KFOL.Owner.Several.Cut
