module

public import KFOL.Rounds.Predicates.Arithmetic

/-! # Truth as a positive signal

An atomic question can always send zero. Its positive signals certify
the requested sign, and a true atom can send a positive signal. Products
combine conjunctions, averages combine disjunctions.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open Comparison.Slot Circuit

universe u
variable {I : Type u}

def Question (S : (I → ℝ) → Prop) : Prop :=
  ∃ C : Circuit I, ∀ a, InCube a →
    (∃ y, C.Emits a y ∧ y true = 0) ∧ (S a ↔ ∃ y, C.Emits a y ∧ 0 < y true)

namespace Question

variable [Fintype I]

private def sign (strict : Bool) (x : ℝ) : Prop := if strict then 0 < x else 0 ≤ x

private def slack (strict : Bool) (s t : ℝ) : ℝ :=
  s * t - if strict then s * s else 0

private theorem sign_iff (strict : Bool) (t : ℝ) (ht : t ≤ 1) :
    sign strict t ↔ ∃ y, InCube y ∧ 0 < y true ∧ slack strict (y true) t = y false := by
  cases strict
  · constructor
    · intro h
      exact ⟨outputs 1 t, outputs_cube ⟨zero_le_one,le_rfl⟩ ⟨h,ht⟩,
        zero_lt_one,by simp [slack,outputs]⟩
    · rintro ⟨y,hy,hp,he⟩
      have h := (hy false).1
      simp only [slack,Bool.false_eq_true,ite_false,sub_zero] at he
      exact nonneg_of_mul_nonneg_right (he.symm ▸ h) hp
  · constructor
    · intro h
      have hp : 0 < t := h
      exact ⟨outputs t 0,outputs_cube ⟨hp.le,ht⟩ ⟨le_rfl,zero_le_one⟩,hp,by simp [slack,outputs]⟩
    · rintro ⟨y,hy,hp,he⟩
      have h := (hy false).1
      simp only [slack,ite_true,← mul_sub] at he
      exact hp.trans_le (sub_nonneg.mp (nonneg_of_mul_nonneg_right (he.symm ▸ h) hp))

private def comparison (strict b : Bool) (x : Port → ℝ) : ℝ :=
  if b then (x (out true) * x (lhs true) - x (out true) * x (lhs false) -
    (if strict then x (out true) * x (out true) else 0)) - x (out false) else 0

private theorem comparison_gate (strict b : Bool) : Gate (comparison strict b) := by
  cases b
  · exact Gate.zero
  · have h : Gate (fun x : Port → ℝ => if strict then x (out true) * x (out true) else 0) := by
      cases strict
      · exact Gate.zero
      · exact Gate.product _ _
    exact (((Gate.product _ _).sub (Gate.product _ _)).sub h).sub (Gate.wire _)

private theorem comparison_iff (strict : Bool) (y l r : Outputs) :
    (∀ b, comparison strict b (packed y l r) = 0) ↔ slack strict (y true) (delta l) = y false := by
  simp [sub_eq_zero,comparison,packed,out,lhs,slack,delta,mul_sub]

variable {f : (I → ℝ) → ℝ}

private theorem atomic (hf : Arithmetic f) (strict : Bool) :
    Question (fun a => sign strict (f a)) := by
  obtain ⟨C,m,hm,hC⟩ := hf
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨C.join C (comparison strict) (comparison_gate strict),fun a ha => ?_⟩
  have h (l) (hl : C.Emits a l) : sign strict (f a) ↔ sign strict (delta l) := by
    rw [(hC a ha).2 _ hl]
    cases strict
    · exact mul_nonneg_iff_of_pos_left hm'
    · exact mul_pos_iff_of_pos_left hm'
  have hbound (l) (hl : C.Emits a l) : delta l ≤ 1 :=
    (sub_le_self _ (hl.cube false).1).trans (hl.cube true).2
  obtain ⟨l,hl⟩ := (hC a ha).1
  constructor
  · refine ⟨outputs 0 0,(C.join_iff C ..).mpr
      ⟨l,l,hl,hl,outputs_cube ⟨le_rfl,zero_le_one⟩ ⟨le_rfl,zero_le_one⟩,?_⟩,rfl⟩
    rw [comparison_iff]
    simp [slack,outputs]
  · constructor
    · intro hs
      obtain ⟨y,hy,hp,he⟩ := (sign_iff strict _ (hbound l hl)).mp ((h l hl).mp hs)
      exact ⟨y,(C.join_iff C ..).mpr ⟨l,l,hl,hl,hy,(comparison_iff ..).mpr he⟩,hp⟩
    · rintro ⟨y,hy,hp⟩
      obtain ⟨u,v,hu,_,hc,he⟩ := (C.join_iff C ..).mp hy
      exact (h u hu).mpr ((sign_iff strict _ (hbound u hu)).mpr
        ⟨y,hc,hp,(comparison_iff strict y u v).mp he⟩)

theorem weak (hf : Arithmetic f) : Question (fun a => 0 ≤ f a) := atomic hf false
theorem strict (hf : Arithmetic f) : Question (fun a => 0 < f a) := atomic hf true

end Question

end KFOL.Rounds.Game.Predicates
