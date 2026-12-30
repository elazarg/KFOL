module

public import KFOL.Rounds.Size.Pairs
public import KFOL.Rounds.Size.Cycle

/-! # Keeping only strict cycles and their uniquely determined laws -/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory GameTheory.Math.Probability PairGate Scalar
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

/-- A reduced tree has no public choices and no pure stage equilibria.
Its law is independent of the serialization order. -/
inductive Reduced : Game R → PMF R → Prop where
  | leaf (x : R) : Reduced (.leaf x) (PMF.pure x)
  | node {i j : R} {G L T B : Game R} {q l r b : PMF R}
      (ij : i ≠ j) (hg : Reduced G q) (hl : Reduced L l)
      (ht : Reduced T r) (hb : Reduced B b)
      (cyc : Alternates i j q l r b) (μ : Profile2 i j)
      (hn : IsNash (stageForm (binarySizes i j) (table i j ij q l r b)).mixed
        (euPreference (fun winner a => winnerPayoff id a winner)) μ) :
      Reduced (gate i j G L T B) ((independentProduct μ).bind (table i j ij q l r b))

namespace Reduced
variable {G : Game R} {p : PMF R}

theorem compact (h : Reduced G p) : small G := by
  induction h with
  | leaf => trivial
  | node _ _ _ _ _ _ _ _ hg hl ht hb => exact small_gate _ _ hg hl ht hb

theorem size (h : Reduced G p) : nodes G = 4*pairs G + 1 := by
  induction h with
  | leaf => simp
  | node ij _ _ _ _ _ _ _ hg hl ht hb =>
    rw [nodes_gate ij,pairs_gate ij,hg,hl,ht,hb]
    omega

theorem unique (h : Reduced G p) (order : ExplicitOrder R) :
    G.sequentialValues order = {p} := by
  induction h with
  | leaf x => exact sequentialValues_leaf x order
  | @node i j G L T B q l r b ij _ _ _ _ cyc μ hn hg hl ht hb =>
    ext v
    rw [gate_values i j ij G L T B order l r b hl ht hb,hg]
    constructor
    · rintro ⟨_,rfl,ν,hν,rfl⟩
      exact cyc.unique hν hn
    · rintro rfl
      exact ⟨q,rfl,μ,hn,rfl⟩

end Reduced

/-- A law of the original game, realized exactly by a reduced tree
using at most the original number of simultaneous decisions. -/
def Prunable (order : ExplicitOrder R) (G : Game R) : Prop :=
  ∃ p ∈ G.sequentialValues order, ∃ H : Game R, Reduced H p ∧ pairs H ≤ pairs G

namespace Prunable
variable {order : ExplicitOrder R} {i j : R}
variable {G L T B : Game R} {q l r b : PMF R}

private theorem available (ij : i ≠ j) (hq : q ∈ G.sequentialValues order)
    (hl : l ∈ L.sequentialValues order) (hr : r ∈ T.sequentialValues order)
    (hb : b ∈ B.sequentialValues order) (μ : Profile2 i j)
    (hn : IsNash (stageForm (binarySizes i j) (table i j ij q l r b)).mixed
      (euPreference (fun winner a => winnerPayoff id a winner)) μ) :
    (independentProduct μ).bind (table i j ij q l r b) ∈
      (gate i j G L T B).sequentialValues order := by
  unfold gate
  rw [sequentialValues_round_iff]
  refine ⟨table i j ij q l r b,?_,μ,hn,rfl⟩
  intro x
  by_cases a : (x i).val = 0 <;> by_cases c : (x j).val = 0 <;>
    simp [table,cells,twoBits,twoRoles,zeroBit,a,c,hq,hl,hr,hb]

private theorem pure_cell (ij : i ≠ j) (hq : q ∈ G.sequentialValues order)
    (hl : l ∈ L.sequentialValues order) (hr : r ∈ T.sequentialValues order)
    (hb : b ∈ B.sequentialValues order) (x y : ℝ) {v : PMF R} {H : Game R}
    (h : Reduced H v)
    (size : pairs H ≤ 1 + pairs G + pairs L + pairs T + pairs B)
    (row : Best x (avg y (weights q i) (weights r i)) (avg y (weights l i) (weights b i)))
    (col : Best y (avg x (weights q j) (weights l j)) (avg x (weights r j) (weights b j)))
    (value : ∀ a, eval x y (weights q a) (weights l a) (weights r a) (weights b a) = weights v a) :
    Prunable order (gate i j G L T B) := by
  obtain ⟨μ,mi,mj,hn⟩ := Best.equilibrium ij q l r b row col
  have law := available ij hq hl hr hb μ hn
  have eq : (independentProduct μ).bind (table i j ij q l r b) = v := by
    apply weights_injective
    funext a
    rw [coordinate,mi,mj,value]
  exact ⟨v,eq ▸ law,H,h,by rw [pairs_gate ij]; exact size⟩

/-- Keep the selected child in the pure cases. Only a strict cycle
requires all four of the pruned children. -/
theorem pair (ij : i ≠ j) (g : Prunable order G) (e : Prunable order L)
    (t : Prunable order T) (d : Prunable order B) : Prunable order (gate i j G L T B) := by
  obtain ⟨q,hq,G',g',ng⟩ := g
  obtain ⟨l,hl,L',l',nl⟩ := e
  obtain ⟨r,hr,T',t',nt⟩ := t
  obtain ⟨b,hb,B',b',nb⟩ := d
  rcases pure_or_cycle i j q l r b with ⟨a,c⟩ | ⟨a,c⟩ | ⟨a,c⟩ | ⟨a,c⟩ | cyc
  · apply pure_cell ij hq hl hr hb 1 1 g' (by omega)
    · constructor <;> simp [avg,a]
    · constructor <;> simp [avg,c]
    · simp [eval,avg]
  · apply pure_cell ij hq hl hr hb 0 1 l' (by omega)
    · constructor <;> simp [avg,a]
    · constructor <;> simp [avg,c]
    · simp [eval,avg]
  · apply pure_cell ij hq hl hr hb 1 0 t' (by omega)
    · constructor <;> simp [avg,a]
    · constructor <;> simp [avg,c]
    · simp [eval,avg]
  · apply pure_cell ij hq hl hr hb 0 0 b' (by omega)
    · constructor <;> simp [avg,a]
    · constructor <;> simp [avg,c]
    · simp [eval,avg]
  · obtain ⟨μ,hn⟩ := Observed.stage_exists_nash (binarySizes i j) (table i j ij q l r b)
    refine ⟨_,available ij hq hl hr hb μ hn,_,.node ij g' l' t' b' cyc μ hn,?_⟩
    rw [pairs_gate ij,pairs_gate ij]
    omega

end Prunable
end KFOL.Rounds.Game.Size
