module

public import KFOL.Rounds.Predicates.Guard
public import KFOL.Rounds.Predicates.Payment

/-! # Identifying the laws in the holes

The deviation budget gives each player her reference share. On a positive
announcement every mark has positive probability. Its payoff must equal
that same reference, identifying the corresponding share of the actual
hole law. Conversely, exact identification makes all marks tie.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison

universe u
variable {U H V T : Type u} {o : U} {L : Labels U H V} {α s : ℝ}
variable {p : Stage U H V T} {b : Reference U H V} {f : Tests U H V T}
variable {σ : Strategy U H V T} {q z : Laws U H}
variable [Fintype U]

theorem laws_ext (hB : ∀ h, weights (q h) B = weights (z h) B)
    (hP : ∀ h i, weights (q h) (P i) = weights (z h) (P i)) : q = z := by
  funext h
  have he (a : Option U) : weights (q h) (some a) = weights (z h) (some a) := by
    cases a
    · exact hB h
    · exact hP h _
  apply weights_injective
  funext a
  cases a with
  | some a => exact he a
  | none =>
    have ht := (mass (q h)).trans (mass (z h)).symm
    rw [Fintype.sum_option,Fintype.sum_option (weights (z h))] at ht
    simp only [he,add_left_inj] at ht
    exact ht

/-- The relation realized by the arithmetic tests on the announcements.
This interface separates those tests from the hole payment argument. -/
structure Calibration (o : U) (L : Labels U H V) (α : ℝ) (f : Tests U H V T)
    (S : ℝ → Laws U H → Prop) : Prop where
  read (σ : Strategy U H V T) : Agree σ → Pass f σ → ∃ s z, S s z ∧ Recorded o L α σ s z
  write (s : ℝ) (z : Laws U H) : 0 < s → S s z → ∃ σ, Agree σ ∧ Pass f σ ∧ Recorded o L α σ s z

variable [Fintype H] [Fintype V] [Fintype T] [DecidableEq U] [DecidableEq H] [DecidableEq V]

namespace Payments

variable (C : Payments o L p b q)
include C

theorem identify (D : Recorded o L α σ s z) (hα : 0 < α) (hs : 0 < s)
    (hn : Agree σ) (he : Stable (players U) p σ)
    (hpay : ∀ i, weights (outcome p σ) i = benchmark b σ i) : q = z := by
  apply laws_ext
  · intro h
    have hm : some (mark h) ∈ (σ B).support :=
      mem_of_weight_pos ((D.markB h).symm ▸ mul_pos hα hs)
    have ht : value p σ B (some (mark h)) = benchmark b σ B :=
      (pure_eq σ he B _ hm).trans (hpay B)
    have hd := C.advantageB D hn h
    rw [ht,sub_self,eq_comm,mul_eq_zero_iff_left (by positivity),sub_eq_zero] at hd
    exact hd
  · intro h i
    have hm : mark h ∈ (σ (P i)).support :=
      mem_of_weight_pos ((D.markP h i).symm ▸ hα)
    have ht : value p σ (P i) (mark h) = benchmark b σ (P i) :=
      (pure_eq σ he (P i) _ hm).trans (hpay (P i))
    have hd := C.advantageP D hn h i
    rw [ht,sub_self,eq_comm,mul_eq_zero_iff_left (by positivity),sub_eq_zero] at hd
    exact hd

theorem implement (G : Rules o p b f) (D : Recorded o L α σ s q)
    (hn : Agree σ) (ha : Pass f σ) :
    Stable (players U) p σ ∧ weights (outcome p σ) (P o) = Fintype.card H * α * s := by
  have hb (m : Move H V) (hm : ∀ h, m ≠ mark h) :
      value p σ B (some m) = benchmark b σ B :=
    expect_congr_on_support fun x hx => C.otherB m hm x (hn x hx)
  have hp (i : U) (m : Move H V) (hm : ∀ h, m ≠ mark h) :
      value p σ (P i) m = benchmark b σ (P i) :=
    expect_congr_on_support fun x hx => C.otherP i m hm x (hn x hx)
  have hrest : ∀ i, i ≠ A → ∀ a, value p σ i a = benchmark b σ i := by
    rintro (_ | _ | i) hi a
    · exact (hi rfl).elim
    · rcases a with _ | m
      · exact expect_congr_on_support fun x hx => G.secure_normal x (hn x hx) B
      by_cases h : ∃ j, m = mark j
      · obtain ⟨j,rfl⟩ := h
        exact sub_eq_zero.mp (by simpa only [sub_self,mul_zero] using C.advantageB D hn j)
      exact hb m (fun j hj => h ⟨j,hj⟩)
    · by_cases h : ∃ j, a = mark j
      · obtain ⟨j,rfl⟩ := h
        exact sub_eq_zero.mp (by simpa only [sub_self,mul_zero] using C.advantageP D hn j i)
      exact hp i a (fun j hj => h ⟨j,hj⟩)
  obtain ⟨he,hvalue⟩ := G.complete hn ha hrest
  exact ⟨he,(hvalue _).trans (C.observer_value D hn)⟩

variable [Nonempty T] {S : ℝ → Laws U H → Prop}

/-- Equality of the positive observer shares, not only possible victory. -/
theorem positive_iff (G : Rules o p b f) (D : Calibration o L α f S) (hα : 0 < α)
    (v : ℝ) (hv : 0 < v) :
    (∃ σ, Stable (players U) p σ ∧ weights (outcome p σ) (P o) = v) ↔
      ∃ s, 0 < s ∧ S s q ∧ Fintype.card H * α * s = v := by
  constructor
  · rintro ⟨σ,he,hv'⟩
    obtain ⟨hn,ha,hpay⟩ := G.sound he (hv'.symm ▸ hv)
    obtain ⟨s,z,hz,hd⟩ := D.read σ hn ha
    have hw := ((C.observer_value hd hn).symm.trans (hpay (P o)).symm).trans hv'
    have hs : 0 < s := pos_of_mul_pos_right (hw.symm ▸ hv) (by positivity)
    obtain rfl := C.identify hd hα hs hn he hpay
    exact ⟨s,hs,hz,hw⟩
  · rintro ⟨s,hs,hq,hv'⟩
    obtain ⟨σ,hn,ha,hd⟩ := D.write s q hs hq
    obtain ⟨he,hv''⟩ := C.implement G hd hn ha
    exact ⟨σ,he,hv''.trans hv'⟩

theorem possible_iff [Nonempty H] (G : Rules o p b f) (D : Calibration o L α f S) (hα : 0 < α) :
    P o ∈ possibleWinners (laws (players U) p) ↔ ∃ s, 0 < s ∧ S s q := by
  constructor
  · rintro ⟨_,⟨σ,he,rfl⟩,hn⟩
    have hp : 0 < weights (outcome p σ) (P o) := ENNReal.toReal_pos hn (PMF.apply_ne_top _ _)
    obtain ⟨s,hs,hq,_⟩ := (C.positive_iff G D hα _ hp).mp ⟨σ,he,rfl⟩
    exact ⟨s,hs,hq⟩
  · rintro ⟨s,hs,hq⟩
    have hp := mul_pos (mul_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := H))) hα) hs
    obtain ⟨σ,he,hv⟩ := (C.positive_iff G D hα _ hp).mpr ⟨s,hs,hq,rfl⟩
    exact ⟨_,⟨σ,he,rfl⟩,mem_of_weight_pos (hv.symm ▸ hp)⟩

end Payments

end KFOL.Rounds.Game.Predicates
