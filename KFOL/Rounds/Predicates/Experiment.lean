module

public import KFOL.Rounds.Predicates.Round

/-! # Realization by an actual experiment with one occurrence per hole

The top round sends each pure tuple to a named hole or to a fixed
deterministic lottery game. Which of these occurs is independent of the
games supplied for the holes. The full sequential-equilibrium law set
is determined by independent choices of one equilibrium law per hole.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {U H V E : Type u}

namespace System

variable [Fintype U] [Fintype H] [Fintype V] [Fintype E]
variable [DecidableEq U] [DecidableEq H] [DecidableEq V]
variable (D : System U H V E) (o : U) (hd : D.labels.Distinct)

def cell (x : Report U H V E) : H ⊕ Game (Actor U) := by
  classical
  exact if he : ∃ h, x = hole h then Sum.inl he.choose else
    Sum.inr (D.stage_number o hd (fun _ => PMF.pure A) (fun _ => numerical_pure A) x).lottery.choose

theorem cell_hole (h : H) : D.cell o hd (hole h) = .inl h := by
  have hh : ∃ k, (hole h : Report U H V E) = hole k := ⟨h,rfl⟩
  unfold cell
  rw [dite_eq_left hh,← hole_injective hh.choose_spec]

theorem cell_hole_iff (x : Report U H V E) (h : H) :
    D.cell o hd x = .inl h ↔ x = hole h := by
  refine ⟨?_,fun he => he.symm ▸ D.cell_hole o hd h⟩
  unfold cell
  split
  · rename_i he
    intro ha
    exact (Sum.inl.inj ha) ▸ he.choose_spec
  · simp

variable (G : H → Game (Actor U))

def child (x : Report U H V E) : Game (Actor U) :=
  Sum.elim G id (D.cell o hd x)

theorem child_hole (h : H) : D.child o hd G (hole h) = G h := by
  rw [child,cell_hole]
  rfl

theorem child_off (order : ExplicitOrder (Actor U)) (q : Laws U H)
    (x : Report U H V E) (hn : ∀ h, x ≠ hole h) :
    (D.child o hd G x).sequentialValues order = {D.stage o hd q x} := by
  have he : ¬∃ h, x = hole h := fun ⟨h,e⟩ => hn h e
  rw [child,cell,dite_eq_right he]
  rw [show D.stage o hd q x = D.stage o hd (fun _ => PMF.pure A) x from
    D.labels.table_off o q (fun _ => PMF.pure A) hd (D.safe o) x hn]
  exact (D.stage_number o hd (fun _ => PMF.pure A) (fun _ => numerical_pure A) x).lottery.choose_spec order

/-- The context with its single top round, filled by the games G. -/
def experiment : Game (Actor U) := roundOf (D.child o hd G)

/-- In the actual finite action menus there is precisely one occurrence
of each input game, even when some input games coincide. -/
theorem one_occurrence (h : H) :
    ∃! y, D.cell o hd (readMoves (players U) y) = .inl h := by
  refine ⟨restore (hole h),?_,?_⟩
  · exact (congrArg (D.cell o hd) (read_restore (hole h))).trans (D.cell_hole o hd h)
  · intro y hy
    exact (restore_read y).symm.trans (congrArg restore ((D.cell_hole_iff o hd _ _).mp hy))

theorem values (order : ExplicitOrder (Actor U)) (p : PMF (Actor U)) :
    p ∈ (D.experiment o hd G).sequentialValues order ↔
      ∃ q : Laws U H, (∀ h, q h ∈ (G h).sequentialValues order) ∧
        p ∈ laws (players U) (D.stage o hd q) := by
  rw [experiment,roundOf_iff]
  constructor
  · rintro ⟨w,hw,hp⟩
    let q : Laws U H := fun h => w (hole h)
    have he : w = D.stage o hd q := by
      funext x
      by_cases hh : ∃ h, x = hole h
      · obtain ⟨h,rfl⟩ := hh
        exact (D.labels.table_hole o q hd (D.safe o) h).symm
      · have hm := hw x
        rw [D.child_off o hd G order q x (not_exists.mp hh)] at hm
        exact hm
    refine ⟨q,fun h => ?_,he ▸ hp⟩
    simpa only [child_hole] using hw (hole h)
  · rintro ⟨q,hq,hp⟩
    refine ⟨D.stage o hd q,?_,hp⟩
    intro x
    by_cases hh : ∃ h, x = hole h
    · obtain ⟨h,rfl⟩ := hh
      rw [child_hole,stage,Labels.table_hole]
      exact hq h
    · rw [D.child_off o hd G order q x (not_exists.mp hh)]
      rfl

theorem positive (order : ExplicitOrder (Actor U)) (v : ℝ) (hv : 0 < v) :
    (∃ p ∈ (D.experiment o hd G).sequentialValues order, weights p (P o) = v) ↔
      ∃ q : Laws U H, (∀ h, q h ∈ (G h).sequentialValues order) ∧
        ∃ s, 0 < s ∧ D.admits o s q ∧ Fintype.card H * α V * s = v := by
  simp only [D.values o hd G order, ← D.positive_iff o hd _ v hv]
  constructor
  · rintro ⟨_,⟨q,hq,σ,hs,rfl⟩,hv'⟩
    exact ⟨q,hq,σ,hs,hv'⟩
  · rintro ⟨q,hq,σ,hs,hv'⟩
    exact ⟨_,⟨q,hq,σ,hs,rfl⟩,hv'⟩

theorem possible [Nonempty H] (order : ExplicitOrder (Actor U)) :
    P o ∈ possibleWinners ((D.experiment o hd G).sequentialValues order) ↔
      ∃ q : Laws U H, (∀ h, q h ∈ (G h).sequentialValues order) ∧
        ∃ s, 0 < s ∧ D.admits o s q := by
  constructor
  · rintro ⟨p,hp,hw⟩
    obtain ⟨q,hq,hs⟩ := (D.values o hd G order p).mp hp
    exact ⟨q,hq,(D.possible_iff o hd q).mp ⟨p,hs,hw⟩⟩
  · rintro ⟨q,hq,h⟩
    obtain ⟨p,hp,hw⟩ := (D.possible_iff o hd q).mpr h
    exact ⟨p,(D.values o hd G order p).mpr ⟨q,hq,hp⟩,hw⟩

end System

end KFOL.Rounds.Game.Predicates
