module

public import KFOL.Rounds.Predicates.Hidden

/-! # Arbitrary public contexts with labelled holes

In a context with disjoint occurrences, choosing one continuation law per
hole commutes with evaluation. This includes choices below unreached
tuples and independent choices from equal copies of the same game.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R H : Type u}

abbrev Actions (s : R → ℕ) (i : R) := Fin (s i + 1)
abbrev Moves (s : R → ℕ) := (i : R) → Actions s i

/-- Public context trees without a bound on depth or on menu sizes. -/
inductive Template (R H : Type u) where
  | leaf (r : R)
  | hole (h : H)
  | round (s : R → ℕ) (next : Moves s → Template R H)

namespace Template

def fill : Template R H → (H → Game R) → Game R
  | .leaf r, _ => .leaf r
  | .hole h, G => G h
  | .round s k, G => .round s fun x => (k x).fill G

def uses : Template R H → H → Prop
  | .leaf _, _ => False
  | .hole j, h => j = h
  | .round _ k, h => ∃ x, (k x).uses h

def separated : Template R H → Prop
  | .leaf _ | .hole _ => True
  | .round _ k =>
    (∀ x, (k x).separated) ∧ ∀ x y h, (k x).uses h → (k y).uses h → x = y

def once (C : Template R H) : Prop := C.separated ∧ ∀ h, C.uses h

def closed : Game R → Template R H
  | .leaf r => .leaf r
  | .round s k => .round s fun x => closed (k x)

theorem closed_fill (g : Game R) (G : H → Game R) : (closed g).fill G = g := by
  induction g with
  | leaf _ => rfl
  | round s k ih => simp only [closed,fill,ih]

theorem closed_uses (g : Game R) (h : H) : ¬ (closed g).uses h := by
  induction g with
  | leaf _ => exact id
  | round s k ih => exact fun ⟨x,hx⟩ => ih x hx

theorem closed_separated (g : Game R) : (closed (H := H) g).separated := by
  induction g with
  | leaf _ => exact True.intro
  | round s k ih => exact ⟨ih,fun x _ h hx => (closed_uses (k x) h hx).elim⟩

variable [Fintype R] [DecidableEq R]

def selected (q : H → PMF R) : Template R H → Set (PMF R)
  | .leaf r => {PMF.pure r}
  | .hole h => {q h}
  | .round s k => {p | ∃ f : Moves s → PMF R, (∀ x, f x ∈ (k x).selected q) ∧
      p ∈ laws (Function.Embedding.refl R) f}

theorem selected_eq (C : Template R H) (q z : H → PMF R)
    (h : ∀ i, C.uses i → q i = z i) : C.selected q = C.selected z := by
  induction C with
  | leaf _ => rfl
  | hole i => rw [selected,selected,h i rfl]
  | round s k ih =>
    have he (x : Moves s) := ih x fun i hi => h i ⟨x,hi⟩
    simp only [selected,he]

variable (G : H → Game R) (order : ExplicitOrder R)

theorem selected_subset (C : Template R H) {q : H → PMF R}
    (hq : ∀ h, q h ∈ (G h).sequentialValues order) :
    C.selected q ⊆ (C.fill G).sequentialValues order := by
  induction C with
  | leaf r => rw [fill,sequentialValues_leaf,selected]
  | hole h => exact Set.singleton_subset_iff.mpr (hq h)
  | round s k ih =>
    rintro _ ⟨f,hf,σ,hs,rfl⟩
    rw [fill,sequentialValues_round_iff]
    exact ⟨f,fun x => ih x (hf x),σ,(Observed.stage_nash_iff _ _ _).mpr hs,rfl⟩

theorem selected_iff (C : Template R H) (hc : C.separated) (p : PMF R) :
    p ∈ (C.fill G).sequentialValues order ↔
      ∃ q, (∀ h, q h ∈ (G h).sequentialValues order) ∧ p ∈ C.selected q := by
  classical
  choose q₀ h₀ using fun h => (G h).sequentialValues_nonempty order
  refine ⟨?_,fun ⟨q,hq,hp⟩ => C.selected_subset G order hq hp⟩
  induction C generalizing p with
  | leaf r =>
    rw [fill,sequentialValues_leaf]
    exact fun h => ⟨q₀,h₀,h⟩
  | hole h =>
    intro hp
    refine ⟨Function.update q₀ h p,?_,by simp [selected]⟩
    intro i
    by_cases hi : i = h
    · subst i
      rw [Function.update_self]
      exact hp
    rw [Function.update_of_ne hi]
    exact h₀ i
  | round s k ih =>
    rw [fill,sequentialValues_round_iff]
    rintro ⟨f,hf,σ,hs,rfl⟩
    choose w hw hv using fun x => ih x (hc.1 x) _ (hf x)
    let q (i : H) := if h : ∃ x, (k x).uses i then w h.choose i else q₀ i
    refine ⟨q,?_,f,?_,σ,(Observed.stage_nash_iff _ _ _).mp hs,rfl⟩
    · intro i
      unfold q
      split
      · exact hw _ _
      · exact h₀ i
    · intro x
      refine ((k x).selected_eq (w x) q ?_) ▸ hv x
      intro i hi
      have hex : ∃ y, (k y).uses i := ⟨x,hi⟩
      unfold q
      rw [dite_eq_left hex,hc.2 _ x i hex.choose_spec hi]

end Template

namespace OneRoundContext

variable (C : OneRoundContext R H)

def template : Template R H :=
  .round C.bounds fun x => Sum.elim Template.hole Template.closed (C.branch x)

theorem template_fill (G : H → Game R) : C.template.fill G = C.fill G := by
  rw [template,Template.fill,fill]
  apply congrArg (Game.round _)
  funext x
  cases C.branch x with
  | inl _ => rfl
  | inr g => exact Template.closed_fill g G

theorem template_once : C.template.once := by
  let k (x) := Sum.elim Template.hole Template.closed (C.branch x)
  have he (x) (h : H) : (k x).uses h ↔ C.branch x = .inl h := by
    unfold k
    cases C.branch x with
    | inl i => simp [Template.uses]
    | inr g => exact iff_of_false (Template.closed_uses g h) (by simp)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x
    change (k x).separated
    unfold k
    cases C.branch x with
    | inl h => exact True.intro
    | inr g => exact Template.closed_separated g
  · intro x y h hx hy
    exact (C.once h).unique ((he x h).mp hx) ((he y h).mp hy)
  · intro h
    obtain ⟨x,hx,_⟩ := C.once h
    exact ⟨x,(he x h).mpr hx⟩

end OneRoundContext

end KFOL.Rounds.Game.Predicates
