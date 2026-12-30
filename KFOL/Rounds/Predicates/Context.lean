module

public import KFOL.Rounds.Predicates.Request
public import KFOL.Rounds.Predicates.Rename

/-! # One occurrence per hole with arbitrary player names

The syntax distinguishes occurrences by their hole labels. A hole stands
for its supplied game literally, without renaming that game or inspecting it.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison
open GameTheory.Languages.Bridges.FOSGToEFG

universe u v w

structure OneRoundContext (R : Type u) (H : Type v) where
  bounds : R → ℕ
  branch : ((r : R) → Fin (bounds r + 1)) → H ⊕ Game R
  once (h : H) : ∃! x, branch x = .inl h

variable {R : Type u} {S : Type v} {H : Type w}

def OneRoundContext.fill (C : OneRoundContext R H) (G : H → Game R) : Game R :=
  .round C.bounds (fun x => Sum.elim G id (C.branch x))

variable (e : R ≃ S)
variable [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

theorem relay_values {M : R → Type w} [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)]
    (g : ((i : R) → M i) → Game R) (g' : ((i : R) → M i) → Game S)
    (order : ExplicitOrder R) (order' : ExplicitOrder S)
    (h : ∀ x, (g' x).sequentialValues order' = PMF.map e '' (g x).sequentialValues order) :
    (relay e g').sequentialValues order' = PMF.map e '' (roundOf g).sequentialValues order := by
  ext q
  rw [relay_iff]
  constructor
  · rintro ⟨p,hp,σ,hs,rfl⟩
    simp only [h,Set.mem_image] at hp
    choose f hf he using hp
    have hv : p = fun x => (f x).map e := funext fun x => (he x).symm
    subst p
    exact ⟨_,(roundOf_iff ..).mpr ⟨f,hf,σ,(mapped_stable e f σ).mp hs,rfl⟩,PMF.map_bind ..⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨f,hf,σ,hs,rfl⟩ := (roundOf_iff ..).mp hp
    refine ⟨fun x => (f x).map e,?_,σ,(mapped_stable e f σ).mpr hs,PMF.map_bind ..⟩
    intro x
    rw [h]
    exact ⟨_,hf x,rfl⟩

omit [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] in
theorem mapped_possible (V : Set (PMF R)) (i : R) :
    e i ∈ possibleWinners (PMF.map e '' V) ↔ i ∈ possibleWinners V := by
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,hm⟩
    rw [pmf_map_apply_of_injective q e.injective] at hm
    exact ⟨q,hq,hm⟩
  · rintro ⟨q,hq,hm⟩
    exact ⟨_,⟨q,hq,rfl⟩,by rw [pmf_map_apply_of_injective q e.injective]; exact hm⟩

namespace Request

variable {U J V E : Type u}
variable [Fintype U] [Fintype J] [Fintype V] [Fintype E]
variable [DecidableEq U] [DecidableEq J] [DecidableEq V]
variable (Q : Request U J V E) (o : U) (e : Actor U ≃ S)

omit [Fintype S] [DecidableEq S] in
theorem translated_once (h : J) :
    ∃! x, Sum.map id (rename e)
      (Q.system.cell o Q.distinct (readMoves e.toEmbedding x)) = .inl h := by
  have he (x : Report U J (Vars U J V) E) :
      Sum.map id (rename e) (Q.system.cell o Q.distinct x) = .inl h ↔ x = hole h := by
    rw [← Q.system.cell_hole_iff o Q.distinct x h]
    cases Q.system.cell o Q.distinct x <;> simp
  let d := bijection e (Menu U J (Vars U J V) (Query U J (Vars U J V) E))
  refine ⟨d.symm (hole h), (he _).mpr (d.apply_symm_apply _), ?_⟩
  intro y hy
  exact d.injective (((he _).mp hy).trans (d.apply_symm_apply _).symm)

def context : OneRoundContext S J where
  bounds := sizes e.toEmbedding (Menu U J (Vars U J V) (Query U J (Vars U J V) E))
  branch x := Sum.map id (rename e) (Q.system.cell o Q.distinct (readMoves e.toEmbedding x))
  once := Q.translated_once o e

theorem context_values (G : J → Game S) (order : ExplicitOrder (Actor U)) (order' : ExplicitOrder S) :
    ((Q.context o e).fill G).sequentialValues order' =
      PMF.map e '' (Q.experiment o (rename e.symm ∘ G)).sequentialValues order := by
  refine relay_values e _ (fun x => Sum.elim G id
    (Sum.map id (rename e) (Q.system.cell o Q.distinct x))) order order' ?_
  intro x
  unfold System.child
  cases Q.system.cell o Q.distinct x with
  | inl h =>
    change (G h).sequentialValues order' =
      PMF.map e '' (rename e.symm (G h)).sequentialValues order
    rw [rename_values e.symm order' order,Set.image_image]
    simp only [PMF.map_comp,Equiv.self_comp_symm,PMF.map_id,Set.image_id']
  | inr g => exact rename_values e order order' g

end Request

end KFOL.Rounds.Game.Predicates
