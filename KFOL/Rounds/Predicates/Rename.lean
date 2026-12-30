module

public import KFOL.Rounds.Predicates.Round

/-! # Renaming the players of an arbitrary round game

A bijection transports every equilibrium law by pushforward. Both
serialization orders are arbitrary. The result lets a designated
observer and the two testing roles have any three distinct names.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison
open GameTheory.Languages.Bridges.FOSGToEFG

universe u v w
variable {R : Type u} {S : Type v} {M : R → Type w}
variable (e : R ≃ S)

theorem mapped_weight (p : PMF R) (i : R) :
    weights (p.map e) (e i) = weights p i :=
  congrArg ENNReal.toReal (pmf_map_apply_of_injective p e.injective i)

variable [Fintype R] [DecidableEq R]

theorem mapped_stable (p : ((i : R) → M i) → PMF R) (σ : Mix M) :
    Stable e.toEmbedding (fun x => (p x).map e) σ ↔ Stable (Function.Embedding.refl R) p σ := by
  have he (τ : Mix M) : outcome (fun x => (p x).map e) τ = (outcome p τ).map e :=
    (PMF.map_bind ..).symm
  simp only [Stable,he,Equiv.coe_toEmbedding,mapped_weight,Function.Embedding.refl_apply]

variable [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)]

def bijection (e : R ≃ S) (M : R → Type w) [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)] :
    ((j : S) → Fin (sizes e.toEmbedding M j + 1)) ≃ ((i : R) → M i) :=
  (Equiv.piCongrLeft (fun j => Fin (sizes e.toEmbedding M j + 1)) e).symm.trans
    (Equiv.piCongrRight (decode e.toEmbedding M))

def relay (g : ((i : R) → M i) → Game S) : Game S :=
  .round (sizes e.toEmbedding M) (g ∘ readMoves e.toEmbedding)

variable [Fintype S] [DecidableEq S]

theorem relay_iff (g : ((i : R) → M i) → Game S) (order : ExplicitOrder S) (q : PMF S) :
    q ∈ (relay e g).sequentialValues order ↔
      ∃ p, (∀ x, p x ∈ (g x).sequentialValues order) ∧ q ∈ laws e.toEmbedding p := by
  let u := bijection e M
  rw [relay,sequentialValues_round_iff]
  constructor
  · rintro ⟨f,hf,σ,hs,rfl⟩
    let p (x : (i : R) → M i) := f (u.symm x)
    have he : f = p ∘ readMoves e.toEmbedding :=
      funext fun y => congrArg f (u.symm_apply_apply y).symm
    refine ⟨p,?_,readLaws e.toEmbedding σ,?_,?_⟩
    · intro x
      have hx : p x ∈ (g (u (u.symm x))).sequentialValues order := hf (u.symm x)
      rw [Equiv.apply_symm_apply] at hx
      exact hx
    · have h := (Observed.stage_nash_iff _ _ _).mp hs
      rw [he] at h
      exact (stable_read _ p σ).mp h
    · rw [he]
      exact outcome_read _ p σ
  · rintro ⟨p,hp,σ,hs,rfl⟩
    obtain ⟨τ,rfl⟩ := readLaws_onto e.toEmbedding σ
    exact ⟨p ∘ readMoves e.toEmbedding,fun _ => hp _,τ,
      (Observed.stage_nash_iff _ _ _).mpr ((stable_read e.toEmbedding p τ).mpr hs),
      (outcome_read e.toEmbedding p τ).symm⟩

def rename (e : R ≃ S) : Game R → Game S
  | .leaf i => .leaf (e i)
  | .round _ next => relay e fun x => rename e (next x)

theorem rename_values (order : ExplicitOrder R) (order' : ExplicitOrder S) (g : Game R) :
    (rename e g).sequentialValues order' = PMF.map e '' g.sequentialValues order := by
  induction g with
  | leaf i => simp [rename,sequentialValues_leaf,PMF.pure_map]
  | round s next ih =>
    ext q
    rw [rename,relay_iff]
    constructor
    · rintro ⟨p,hp,σ,hs,rfl⟩
      simp only [ih,Set.mem_image] at hp
      choose f hf he using hp
      have h : p = fun x => (f x).map e := funext fun x => (he x).symm
      subst p
      refine ⟨outcome f σ,?_,PMF.map_bind ..⟩
      rw [sequentialValues_round_iff]
      exact ⟨f,hf,σ,(Observed.stage_nash_iff _ _ _).mpr ((mapped_stable e f σ).mp hs),rfl⟩
    · rintro ⟨p,hp,rfl⟩
      rw [sequentialValues_round_iff] at hp
      obtain ⟨f,hf,σ,hs,rfl⟩ := hp
      refine ⟨fun x => (f x).map e,?_,σ,
        (mapped_stable e f σ).mpr ((Observed.stage_nash_iff _ _ _).mp hs),PMF.map_bind ..⟩
      intro x
      rw [ih]
      exact ⟨_,hf x,rfl⟩

end KFOL.Rounds.Game.Predicates
