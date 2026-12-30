module

public import KFOL.Rounds.Size.Probe
public import KFOL.Rounds.Size.Squeeze

/-! # Testing a single high threshold with one simultaneous pair -/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]
variable {order : ExplicitOrder R} {i j w : R} {t : R → ℝ} {C h : ℕ}

namespace Probe

private theorem transform {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x/(1+x) ≤ y/(1+y) ↔ x ≤ y := by
  rw [div_le_div_iff₀ (by linarith : 0 < 1+x) (by linarith : 0 < 1+y)]
  constructor <;> intro e <;> linarith

/-- When only w has a positive threshold, a single compression towards i
makes the transformed threshold affordable and leaves j's share small. -/
theorem single (supply : Supply order C) (a : Threshold t w)
    (iw : i ≠ w) (jw : j ≠ w) (ij : i ≠ j)
    (high : 1-t w < 3/8) (only : ∀ x, x ≠ w → t x = 0) (g : Height h (t w)) :
    Nonempty (Probe order t (C*(2*h+2)+6)) := by
  let z := t w/(1+t w)
  have tw := a.positive
  have den : 0 < 1+t w := by linarith
  have bound : t w ≤ 1 := by linarith [a.bound w,a.leftover]
  have lo : 3/8 < z := (lt_div_iff₀ den).mpr (by linarith)
  have hi : z ≤ 1/2 := (div_le_iff₀ den).mpr (by linarith)
  have gz : Height (2*h+1) z :=
    (g.ratio (Height.one.add g) den (by linarith)).mono (by omega)
  have small := (Supply.range i).2
  obtain ⟨V,vw,vj,away⟩ := supply.pair jw.symm gz (by linarith) (by linarith)
  let E := fun G => publicChoice w (squeeze w i G) V.game
  have valid : Experiment E := .extend w (.start w i iw.symm (L := .leaf i) (R := .leaf i)
    (B := .leaf w) trivial trivial trivial) V.compact
  refine ⟨⟨E,valid,?_,j,i,ij.symm,3/8,by norm_num,by norm_num,?_,?_,?_⟩⟩
  · intro x
    unfold E squeeze
    rw [nodes_public,nodes_gate iw.symm,nodes_leaf,nodes_leaf,nodes_leaf]
    linarith [V.bound]
  · exact ⟨8,by norm_num,by norm_num,3,by norm_num⟩

  · rintro G ⟨p,hp,pass⟩
    obtain ⟨v,hv,rel⟩ := Squeezed.forward iw.symm hp
    have ok : weights V.law w ≤ weights v w := by
      rw [vw,rel.row]
      exact (transform tw.le (show 0 ≤ weights p w from ENNReal.toReal_nonneg)).mpr (pass w)
    refine ⟨v,keep order hv (by rw [V.unique]; rfl) ok,?_⟩
    exact (rel.off j jw ij.symm).trans (by linarith [Squeezed.sum_le jw p,pass w])
  · intro G miss p hp
    have bad (v : PMF R) (hv : v ∈ (squeeze w i G).sequentialValues order) :
        weights v w < weights V.law w := by
      obtain ⟨q,hq,rel⟩ := Squeezed.backward iw.symm hv
      rw [vw,rel.row]
      by_contra! e
      have pass := (transform tw.le (show 0 ≤ weights q w from ENNReal.toReal_nonneg)).mp e
      apply miss
      refine ⟨q,hq,fun x => ?_⟩
      by_cases xw : x = w
      · subst x; exact pass
      rw [only x xw]
      exact ENNReal.toReal_nonneg
    have eq := forced_right order V.unique bad
    change p ∈ (publicChoice w (squeeze w i G) V.game).sequentialValues order at hp
    rw [eq,Set.mem_singleton_iff] at hp
    subst p
    exact ⟨by linarith,away i iw ij⟩

end Probe
end KFOL.Rounds.Game.Size
