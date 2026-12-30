module

public import KFOL.Rounds.Size.Height
public import KFOL.Rounds.Size.Lottery

/-! # Numerical hypotheses shared by the three threshold constructions -/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R]

def slack (t : R → ℝ) := 1 - ∑ x, t x

structure Threshold (t : R → ℝ) (w : R) : Prop where
  nonneg : ∀ i, 0 ≤ t i
  total : ∑ i, t i ≤ 1
  largest : ∀ i, t i ≤ t w
  gap : 2 * slack t < t w

def Meets [DecidableEq R] (order : ExplicitOrder R) (t : R → ℝ) (G : Game R) :=
  ∃ p ∈ G.sequentialValues order, ∀ i, t i ≤ weights p i

namespace Threshold
variable {t : R → ℝ} {w i j : R}

theorem leftover (a : Threshold t w) : 0 ≤ slack t := sub_nonneg.mpr a.total

theorem positive (a : Threshold t w) : 0 < t w := by linarith [a.gap,a.leftover]

theorem bound (a : Threshold t w) (i : R) : t i + slack t ≤ 1 := by
  have le := Finset.single_le_sum (f := t) (fun x _ => a.nonneg x) (Finset.mem_univ i)
  unfold slack
  linarith

theorem third (a : Threshold t w) : slack t < 1/3 := by linarith [a.gap,a.bound w]

theorem large (a : Threshold t w) : 2/(3*(Fintype.card R:ℝ)) < t w := by
  have card : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨w⟩
  have kp : (0:ℝ) < Fintype.card R := by exact_mod_cast card
  have le := Finset.sum_le_sum (s := Finset.univ) (fun x _ => a.largest x)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at le
  apply (div_lt_iff₀ (by positivity : 0 < 3*(Fintype.card R:ℝ))).mpr
  have u := a.third
  unfold slack at u
  linarith

theorem ceiling {p : PMF R} (pass : ∀ i, t i ≤ weights p i) (i : R) :
    weights p i ≤ t i + slack t := by
  have le := Finset.single_le_sum (f := fun x => weights p x - t x)
    (fun x _ => sub_nonneg.mpr (pass x)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib,Lottery.total] at le
  unfold slack
  linarith

theorem grid {q : ℕ} (g : ∀ i, OnGrid q (t i)) : OnGrid q (slack t) := by
  apply OnGrid.flip
  suffices ∀ S : Finset R, OnGrid q (∑ i ∈ S, t i) from this _
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact OnGrid.zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (g i).add ih

variable [DecidableEq R]

theorem two (a : Threshold t w) (iw : i ≠ w) : t i + t w + slack t ≤ 1 := by
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (f := t)
    (Finset.subset_univ ({i,w} : Finset R)) (fun x _ _ => a.nonneg x)
  rw [Finset.sum_insert (by simp [iw]),Finset.sum_singleton] at sub
  unfold slack
  linarith

theorem three (a : Threshold t w) (iw : i ≠ w) (jw : j ≠ w) (ij : i ≠ j) :
    t i + t j + t w + slack t ≤ 1 := by
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (f := t)
    (Finset.subset_univ ({i,j,w} : Finset R)) (fun x _ _ => a.nonneg x)
  rw [Finset.sum_insert (by simp [ij,iw]),Finset.sum_insert (by simp [jw]),
    Finset.sum_singleton] at sub
  unfold slack
  linarith

theorem others (K : 3 ≤ Fintype.card R) (t : R → ℝ) (w : R) :
    ∃ i j, i ≠ w ∧ j ≠ w ∧ i ≠ j ∧ ∀ x, x ≠ w → t x ≤ t i := by
  let s := Finset.univ.erase w
  have two : 1 < s.card := by
    unfold s
    rw [Finset.card_erase_of_mem (Finset.mem_univ w),Finset.card_univ]
    omega
  obtain ⟨i,im,big⟩ := Finset.exists_max_image s t (Finset.card_pos.mp (by omega))
  have more : 0 < (s.erase i).card := by rw [Finset.card_erase_of_mem im]; omega
  obtain ⟨j,jm⟩ := Finset.card_pos.mp more
  obtain ⟨ji,js⟩ := Finset.mem_erase.mp jm
  exact ⟨i,j,(Finset.mem_erase.mp im).1,(Finset.mem_erase.mp js).1,ji.symm,
    fun x xw => big x (Finset.mem_erase.mpr ⟨xw,Finset.mem_univ _⟩)⟩

end Threshold
end KFOL.Rounds.Game.Size
