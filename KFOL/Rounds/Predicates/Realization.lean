module

public import KFOL.Rounds.Predicates.Context

/-! # Arbitrary observers and one strict quadratic request

This is the guard theorem. Every input is a finite system of integer
quadratic equations on a cube with a named positive coordinate. It may
refer to each coordinate of every hole law. The constructed context
contains a single labelled occurrence of each hole.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R H V E U : Type u}

structure Predicate (R H V E : Type u) where
  equations : E → Quadratic V
  signal : V
  coord : H → R → V

namespace Predicate
variable (Q : Predicate R H V E) [Fintype V]

def holds (s : ℝ) (q : H → PMF R) : Prop :=
  ∃ a, Solution Q.equations a ∧ a Q.signal = s ∧ ∀ h i, a (Q.coord h i) = weights (q h) i

def request (e : Actor U ≃ R) : Request U H V E :=
  ⟨Q.equations,Q.signal,fun h i => Q.coord h (e i)⟩

variable (e : Actor U ≃ R)

theorem holds_iff (s : ℝ) (q : H → PMF R) :
    (Q.request e).accepts s (fun h => (q h).map e.symm) ↔ Q.holds s q := by
  constructor
  · rintro ⟨a,ha,hs,hc⟩
    refine ⟨a,ha,hs,fun h i => ?_⟩
    simpa only [request,Equiv.apply_symm_apply,mapped_weight] using hc h (e.symm i)
  · rintro ⟨a,ha,hs,hc⟩
    refine ⟨a,ha,hs,fun h i => ?_⟩
    have he := mapped_weight e.symm (q h) (e i)
    rw [Equiv.symm_apply_apply] at he
    exact (hc h (e i)).trans he.symm

variable [Fintype R] [Fintype H] [Fintype E] [Fintype U]
variable [DecidableEq R] [DecidableEq U] [DecidableEq H] [DecidableEq V]

def rate (R H V : Type u) [Fintype R] [Fintype H] [Fintype V] : ℝ :=
  1 / (8 * ((Fintype.card V + Fintype.card H * (Fintype.card R - 1) : ℕ) : ℝ))

omit [DecidableEq R] [DecidableEq U] [DecidableEq H] [DecidableEq V] in
theorem rate_eq (e : Actor U ≃ R) (H V : Type u) [Fintype H] [Fintype V] :
    rate R H V = α (Request.Vars U H V) := by
  have hc := Fintype.card_congr e
  simp only [Actor,Fintype.card_option] at hc
  simp only [rate,α,Request.Vars,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,
    ← hc,Nat.add_sub_cancel]

def context (j : U) := (Q.request e).context j e

theorem positive (j : U) (G : H → Game R) (order : ExplicitOrder R)
    (v : ℝ) (hv : 0 < v) :
    (∃ p ∈ ((Q.context e j).fill G).sequentialValues order, weights p (e (P j)) = v) ↔
      ∃ q : H → PMF R, (∀ h, q h ∈ (G h).sequentialValues order) ∧
        ∃ s, 0 < s ∧ Q.holds s q ∧ Fintype.card H * rate R H V * s = v := by
  let ord : ExplicitOrder (Actor U) := ⟨_,(Fintype.equivFin _).symm⟩
  rw [context,(Q.request e).context_values j e G ord order,rate_eq e H V]
  have hw := (Q.request e).positive j (rename e.symm ∘ G) ord v hv
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,he⟩
    rw [mapped_weight] at he
    obtain ⟨q,hq,s,hs,ha,hm⟩ := hw.mp ⟨_,hp,he⟩
    simp only [Function.comp_apply,rename_values e.symm order ord,Set.mem_image] at hq
    choose z hz heq using hq
    obtain rfl : (fun h => (z h).map e.symm) = q := funext heq
    exact ⟨z,hz,s,hs,(Q.holds_iff e s z).mp ha,hm⟩
  · rintro ⟨q,hq,s,hs,ha,hm⟩
    have h (k : H) : (q k).map e.symm ∈ ((rename e.symm ∘ G) k).sequentialValues ord := by
      rw [Function.comp_apply,rename_values e.symm order ord]
      exact ⟨_,hq k,rfl⟩
    obtain ⟨p,hp,he⟩ := hw.mpr ⟨_,h,s,hs,(Q.holds_iff e s q).mpr ha,hm⟩
    exact ⟨_,⟨_,hp,rfl⟩,(mapped_weight e p _).trans he⟩

theorem possible [Nonempty H] (j : U) (G : H → Game R) (order : ExplicitOrder R) :
    e (P j) ∈ possibleWinners (((Q.context e j).fill G).sequentialValues order) ↔
      ∃ q : H → PMF R, (∀ h, q h ∈ (G h).sequentialValues order) ∧
        ∃ s, 0 < s ∧ Q.holds s q := by
  constructor
  · rintro ⟨p,hp,hw⟩
    have h : 0 < weights p (e (P j)) := ENNReal.toReal_pos hw (p.apply_ne_top _)
    obtain ⟨q,hq,s,hs,ha,_⟩ := (Q.positive e j G order _ h).mp ⟨p,hp,rfl⟩
    exact ⟨q,hq,s,hs,ha⟩
  · rintro ⟨q,hq,s,hs,ha⟩
    let : Nonempty V := ⟨Q.signal⟩
    have hr : 0 < rate R H V := by rw [rate_eq e H V]; exact α_pos _
    have hv := mul_pos (mul_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := H))) hr) hs
    obtain ⟨p,hp,hw⟩ := (Q.positive e j G order _ hv).mpr ⟨q,hq,s,hs,ha,rfl⟩
    exact ⟨p,hp,mem_of_weight_pos (hw.symm ▸ hv)⟩

/-- Every observer in every finite cast of at least three players. -/
theorem realize [Nonempty H] (K : 3 ≤ Fintype.card R) (o : R) :
    ∃ C : OneRoundContext R H, ∀ (G : H → Game R) (order : ExplicitOrder R),
      (o ∈ possibleWinners ((C.fill G).sequentialValues order) ↔
        ∃ q : H → PMF R, (∀ h, q h ∈ (G h).sequentialValues order) ∧
          ∃ s, 0 < s ∧ Q.holds s q) ∧
      ∀ v : ℝ, 0 < v →
        ((∃ p ∈ (C.fill G).sequentialValues order, weights p o = v) ↔
          ∃ q : H → PMF R, (∀ h, q h ∈ (G h).sequentialValues order) ∧
            ∃ s, 0 < s ∧ Q.holds s q ∧ Fintype.card H * rate R H V * s = v) := by
  have many : 1 < (Finset.univ.erase o).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    omega
  obtain ⟨a,b,ha,hb,hn⟩ := Finset.one_lt_card_iff.mp many
  let b' : {i // i ≠ a} := ⟨b,Ne.symm hn⟩
  let Y := {i : {i // i ≠ a} // i ≠ b'}
  let j : Y := ⟨⟨o,Ne.symm (Finset.mem_erase.mp ha).1⟩,
    fun h => (Finset.mem_erase.mp hb).1 (congrArg Subtype.val h).symm⟩
  let e : Actor Y ≃ R := (Equiv.optionCongr (Equiv.optionSubtypeNe b')).trans
    (Equiv.optionSubtypeNe a)
  have he : e (P j) = o := by simp [e,P,j]
  refine ⟨Q.context e j,fun G order => ?_⟩
  exact ⟨he ▸ Q.possible e j G order, fun v hv => he ▸ Q.positive e j G order v hv⟩

end Predicate

end KFOL.Rounds.Game.Predicates
