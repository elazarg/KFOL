module

public import KFOL.Rounds.CompactValues

/-! # An arbitrary active cast in one disclosed round

The active players can have arbitrary finite menu types. All other winners
get singleton menus. The assertions compare the actual sequential-equilibrium
winner laws, with no auxiliary coordinates in the observation.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Comparison
open GameTheory.Math.Probability
open GameTheory.Languages.Bridges.FOSGToEFG

universe u v w
variable {I : Type u} {R : Type v} {A : I → Type w}

/-- Independent strategies for the active players. -/
abbrev Mix (A : I → Type w) := (i : I) → PMF (A i)

/-- A mixed stage outcome, including any passive winners. -/
def outcome [Fintype I] (p : ((i : I) → A i) → PMF R) (σ : Mix A) : PMF R :=
  (independentProduct σ).bind p

/-- Each active player maximizes the chance of winning in her own name. -/
def Stable [Fintype I] [DecidableEq I] (owner : I ↪ R)
    (p : ((i : I) → A i) → PMF R) (σ : Mix A) : Prop :=
  ∀ i (τ : PMF (A i)), weights (outcome p (Function.update σ i τ)) (owner i) ≤
    weights (outcome p σ) (owner i)

def laws [Fintype I] [DecidableEq I] (owner : I ↪ R)
    (p : ((i : I) → A i) → PMF R) : Set (PMF R) :=
  {q | ∃ σ, Stable owner p σ ∧ q = outcome p σ}

/-- Stage menus at the designated roles, singleton menus elsewhere. -/
def sizes (owner : I ↪ R) (A : I → Type w) [∀ i, Fintype (A i)] : R → ℕ :=
  Function.extend owner (fun i => Fintype.card (A i) - 1) (fun _ => 0)

variable (owner : I ↪ R) (A : I → Type w) [∀ i, Fintype (A i)]

theorem sizes_passive (r : R) (hr : r ∉ Set.range owner) : sizes owner A r = 0 := by
  exact Function.extend_apply' (f := owner) (fun i => Fintype.card (A i) - 1) (fun _ => 0) r hr

variable [∀ i, Nonempty (A i)]

theorem sizes_active (i : I) : sizes owner A (owner i) + 1 = Fintype.card (A i) := by
  rw [sizes, owner.injective.extend_apply]
  exact Nat.sub_add_cancel Fintype.card_pos

/-- Decoding fixes each acting role's menu once and for all. -/
def decode (i : I) : Fin (sizes owner A (owner i) + 1) ≃ A i :=
  (Fintype.equivFinOfCardEq (sizes_active owner A i).symm).symm

variable {A}

def readMoves (x : (r : R) → Fin (sizes owner A r + 1)) : (i : I) → A i :=
  fun i => decode owner A i (x (owner i))

def readLaws (σ : (r : R) → PMF (Fin (sizes owner A r + 1))) : Mix A :=
  fun i => (σ (owner i)).map (decode owner A i)

theorem readLaws_onto (σ : Mix A) : ∃ τ, readLaws owner τ = σ := by
  classical
  let act (i : I) := (σ i).map (decode owner A i).symm
  let τ (r : R) : PMF (Fin (sizes owner A r + 1)) :=
    if h : r ∈ Set.range owner then h.choose_spec ▸ act h.choose else PMF.pure 0
  refine ⟨τ, ?_⟩
  funext i
  have h : owner i ∈ Set.range owner := ⟨i,rfl⟩
  have ha : τ (owner i) = act i := by
    unfold τ
    rw [dite_eq_left h]
    exact (show ∀ j (p : owner j = owner i), (p ▸ act j : PMF (Fin (sizes owner A (owner i)+1))) =
        act i from by intro j p; obtain rfl := owner.injective p; rfl) _ _
  simp only [readLaws, ha, act, PMF.map_comp,
    Equiv.self_comp_symm, PMF.map_id]

variable [Fintype I] [Fintype R]

theorem outcome_read (p : ((i : I) → A i) → PMF R)
    (σ : (r : R) → PMF (Fin (sizes owner A r + 1))) :
    outcome (p ∘ readMoves owner) σ = outcome p (readLaws owner σ) := by
  have h := independentProduct_map (fun i => σ (owner i)) (fun i => ⇑(decode owner A i))
  rw [← independentProduct_map_embedding owner σ, PMF.map_comp] at h
  unfold outcome readLaws
  rw [← PMF.bind_map]
  exact congrArg (fun q => PMF.bind q p) h

variable [DecidableEq I] [DecidableEq R]

omit [Fintype I] [Fintype R] in
theorem readLaws_update (σ : (r : R) → PMF (Fin (sizes owner A r + 1)))
    (i : I) (τ : PMF (Fin (sizes owner A (owner i) + 1))) :
    readLaws owner (Function.update σ (owner i) τ) =
      Function.update (readLaws owner σ) i (τ.map (decode owner A i)) := by
  funext j
  by_cases e : j = i
  · subst j
    simp only [readLaws, Function.update_self]
  simp only [readLaws, Function.update_of_ne (owner.injective.ne e), Function.update_of_ne e]

theorem stable_read (p : ((i : I) → A i) → PMF R)
    (σ : (r : R) → PMF (Fin (sizes owner A r + 1))) :
    Stable (Function.Embedding.refl R) (p ∘ readMoves owner) σ ↔
      Stable owner p (readLaws owner σ) := by
  unfold Stable
  simp only [outcome_read, Function.Embedding.refl_apply]
  constructor
  · intro h i τ
    have hi := h (owner i) (τ.map (decode owner A i).symm)
    rw [readLaws_update, PMF.map_comp, Equiv.self_comp_symm, PMF.map_id] at hi
    exact hi
  · intro h r τ
    by_cases hr : r ∈ Set.range owner
    · obtain ⟨i,rfl⟩ := hr
      rw [readLaws_update]
      exact h i _
    · have he : readLaws owner (Function.update σ r τ) = readLaws owner σ := by
        funext i
        exact congrArg _ (Function.update_of_ne (show owner i ≠ r from
          fun e => hr ⟨i,e⟩) τ σ)
      rw [he]

/-- The game is literally one finite round, followed only by winner leaves. -/
def oneRound (winner : ((i : I) → A i) → R) : Game R :=
  .round (sizes owner A) fun x => .leaf (winner (readMoves owner x))

theorem oneRound_values (winner : ((i : I) → A i) → R) (order : ExplicitOrder R) :
    (oneRound owner winner).sequentialValues order = laws owner (PMF.pure ∘ winner) := by
  let p := PMF.pure ∘ winner
  ext q
  rw [oneRound, sequentialValues_round_iff]
  constructor
  · rintro ⟨f,hf,σ,hs,hq⟩
    have he : f = p ∘ readMoves owner := funext fun x => by
      simpa only [sequentialValues_leaf, Set.mem_singleton_iff, p, Function.comp_apply] using hf x
    subst f
    refine ⟨readLaws owner σ, (stable_read owner p σ).mp
      ((Observed.stage_nash_iff _ _ _).mp hs), ?_⟩
    exact hq.trans (outcome_read owner p σ)
  · rintro ⟨σ,hs,hq⟩
    obtain ⟨τ,rfl⟩ := readLaws_onto owner σ
    refine ⟨p ∘ readMoves owner, ?_, τ, (Observed.stage_nash_iff _ _ _).mpr
      ((stable_read owner p τ).mpr hs), hq.trans (outcome_read owner p τ).symm⟩
    intro x
    rw [sequentialValues_leaf]
    rfl

end KFOL.Rounds.Game.Comparison
