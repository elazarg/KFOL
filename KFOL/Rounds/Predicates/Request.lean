module

public import KFOL.Rounds.Predicates.Experiment
public import KFOL.Rounds.Comparison.Padding

/-! # A single strict inequality and an arbitrary quadratic system

A request names its signal and the variables to be equated to the
coordinates of the selected laws. Fresh coupon variables are added
automatically. One occurrence of each hole suffices, including for the
three-player case.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {U H V E : Type u}

structure Request (U H V E : Type u) where
  equations : E → Quadratic V
  signal : V
  coord : H → Actor U → V

namespace Request

abbrev Vars (U H V : Type u) := V ⊕ H × Option U

variable (Q : Request U H V E) [Fintype V]

/-- The actual arithmetic predicate before any payment variables are added. -/
def accepts (s : ℝ) (q : Laws U H) : Prop :=
  ∃ a, Solution Q.equations a ∧ a Q.signal = s ∧ ∀ h i, a (Q.coord h i) = weights (q h) i

variable [DecidableEq U] [DecidableEq H] [DecidableEq V]

def system : System U H (Vars U H V) E where
  equations e := (Q.equations e).rename Sum.inl
  signal := .inl Q.signal
  coord h i := .inl (Q.coord h i)
  share h i := .inr (h,some i)
  counter h := .inr (h,none)

theorem distinct : Q.system.labels.Distinct := by
  have hc (k : H × Option U) :
      Q.system.labels.coupon k = (slot (Sum.inr k) true : Move H (Vars U H V)) := by
    rcases k with ⟨h,_ | i⟩ <;> rfl
  intro a b h
  simpa only [hc,slot,Option.some.injEq,Sum.inr.injEq,Prod.mk.injEq,and_true] using h

variable [Fintype U] [Fintype H]

omit [Fintype U] [DecidableEq U] in
private theorem in_unit (p : PMF (Actor U)) (i : Actor U) :
    0 ≤ weights p i ∧ weights p i ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one i)⟩

theorem admits_iff (o : U) (s : ℝ) (q : Laws U H) :
    Q.system.admits o s q ↔ Q.accepts s q := by
  constructor
  · rintro ⟨x,hx,hs,hc,_⟩
    have h := (solution_rename Q.equations (Sum.inl : V → Vars U H V) x).mp hx
    exact ⟨x ∘ Sum.inl,⟨fun a => h.1 (.inl a),h.2⟩,hs,hc⟩
  · rintro ⟨a,ha,rfl,hc⟩
    let y : H × Option U → ℝ := fun k => a Q.signal *
      k.2.elim (1 - weights (q k.1) (P o)) (fun i => weights (q k.1) (P i))
    let x := Sum.elim a y
    refine ⟨x,?_,rfl,hc,fun _ _ => rfl,fun _ => rfl⟩
    apply (solution_rename Q.equations (Sum.inl : V → Vars U H V) x).mpr
    refine ⟨?_,ha.2⟩
    rintro (v | ⟨h,i⟩)
    · exact ha.1 v
    have hi : 0 ≤ i.elim (1 - weights (q h) (P o)) (fun j => weights (q h) (P j)) ∧
        i.elim (1 - weights (q h) (P o)) (fun j => weights (q h) (P j)) ≤ 1 := by
      cases i with
      | none =>
        obtain ⟨hl,hu⟩ := in_unit (q h) (P o)
        exact ⟨sub_nonneg.mpr hu,sub_le_self _ hl⟩
      | some j => exact in_unit (q h) (P j)
    obtain ⟨hl,hu⟩ := ha.1 Q.signal
    exact ⟨mul_nonneg hl hi.1, (mul_le_mul hu hi.2 hi.1 zero_le_one).trans_eq (one_mul _)⟩

variable [Fintype E]

def experiment (o : U) (G : H → Game (Actor U)) :=
  Q.system.experiment o Q.distinct G

theorem pointwise (o : U) (q : Laws U H) (v : ℝ) (hv : 0 < v) :
    (∃ σ, Stable (players U) (Q.system.stage o Q.distinct q) σ ∧
      weights (outcome (Q.system.stage o Q.distinct q) σ) (P o) = v) ↔
      ∃ s, 0 < s ∧ Q.accepts s q ∧ Fintype.card H * α (Vars U H V) * s = v := by
  rw [Q.system.positive_iff o Q.distinct q v hv]
  simp only [Q.admits_iff]

/-- This includes all positive payment levels, even if one input game has
several distinct equilibrium laws. -/
theorem positive (o : U) (G : H → Game (Actor U)) (order : ExplicitOrder (Actor U))
    (v : ℝ) (hv : 0 < v) :
    (∃ p ∈ (Q.experiment o G).sequentialValues order, weights p (P o) = v) ↔
      ∃ q : Laws U H, (∀ h, q h ∈ (G h).sequentialValues order) ∧
        ∃ s, 0 < s ∧ Q.accepts s q ∧ Fintype.card H * α (Vars U H V) * s = v := by
  rw [experiment,Q.system.positive o Q.distinct G order v hv]
  simp only [Q.admits_iff]

/-- The exact existential test on the independently selected hole laws. -/
theorem possible [Nonempty H] (o : U) (G : H → Game (Actor U)) (order : ExplicitOrder (Actor U)) :
    P o ∈ possibleWinners ((Q.experiment o G).sequentialValues order) ↔
      ∃ q : Laws U H, (∀ h, q h ∈ (G h).sequentialValues order) ∧
        ∃ s, 0 < s ∧ Q.accepts s q := by
  rw [experiment,Q.system.possible o Q.distinct G order]
  simp only [Q.admits_iff]

end Request

end KFOL.Rounds.Game.Predicates
