module

public import KFOL.Rounds.Predicates.Signs

/-! # Combining truth signals -/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open Comparison.Slot Circuit

universe u
variable {I : Type u} [Fintype I]

namespace Question

variable {S T : (I → ℝ) → Prop}

theorem both (hs : Question S) (ht : Question T) : Question (fun a => S a ∧ T a) := by
  obtain ⟨C,hc⟩ := hs
  obtain ⟨D,hd⟩ := ht
  let f : Bool → (Port → ℝ) → ℝ := fun _ x => x (out true) - x (lhs true) * x (rhs true)
  have hf (b) : Gate (f b) := (Gate.wire _).sub (Gate.product _ _)
  refine ⟨C.join D f hf,fun a ha => ?_⟩
  have emit (l r : Outputs) (hl : C.Emits a l) (hr : D.Emits a r) :
      (C.join D f hf).Emits a (outputs (l true * r true) 0) := by
    obtain ⟨xl,xu⟩ := hl.cube true
    obtain ⟨yl,yu⟩ := hr.cube true
    exact (C.join_iff D ..).mpr ⟨l,r,hl,hr,
      outputs_cube ⟨mul_nonneg xl yl,(mul_le_of_le_one_right xl yu).trans xu⟩
        ⟨le_rfl,zero_le_one⟩,fun _ => sub_self _⟩
  constructor
  · obtain ⟨l,hl,h0⟩ := (hc a ha).1
    obtain ⟨r,hr,_⟩ := (hd a ha).1
    exact ⟨_,emit l r hl hr,by simp [outputs,h0]⟩
  · constructor
    · rintro ⟨h₁,h₂⟩
      obtain ⟨l,hl,hx⟩ := (hc a ha).2.mp h₁
      obtain ⟨r,hr,hy⟩ := (hd a ha).2.mp h₂
      exact ⟨_,emit l r hl hr,mul_pos hx hy⟩
    · rintro ⟨y,hy,hp⟩
      obtain ⟨l,r,hl,hr,_,he⟩ := (C.join_iff D ..).mp hy
      have hh : y true = l true * r true := sub_eq_zero.mp (he true)
      rw [hh] at hp
      exact ⟨(hc a ha).2.mpr ⟨_,hl,pos_of_mul_pos_left hp (hr.cube true).1⟩,
        (hd a ha).2.mpr ⟨_,hr,pos_of_mul_pos_right hp (hl.cube true).1⟩⟩

theorem either (hs : Question S) (ht : Question T) : Question (fun a => S a ∨ T a) := by
  obtain ⟨C,hc⟩ := hs
  obtain ⟨D,hd⟩ := ht
  let f : Bool → (Port → ℝ) → ℝ := fun _ x => 2 * x (out true) - (x (lhs true) + x (rhs true))
  have hf (b) : Gate (f b) := (Gate.wire _).twice.sub ((Gate.wire _).add (Gate.wire _))
  refine ⟨C.join D f hf,fun a ha => ?_⟩
  have emit (l r : Outputs) (hl : C.Emits a l) (hr : D.Emits a r) :
      (C.join D f hf).Emits a (outputs ((l true + r true) / 2) 0) := by
    have hx := hl.cube true
    have hy := hr.cube true
    refine (C.join_iff D ..).mpr ⟨l,r,hl,hr,outputs_cube ?_ ⟨le_rfl,zero_le_one⟩,?_⟩
    · constructor <;> linarith
    · exact fun _ => sub_eq_zero.mpr (mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0))
  obtain ⟨x,hx,hx0⟩ := (hc a ha).1
  obtain ⟨y,hy,hy0⟩ := (hd a ha).1
  constructor
  · exact ⟨_,emit x y hx hy,by simp [outputs,hx0,hy0]⟩
  · constructor
    · rintro (h | h)
      · obtain ⟨l,hl,hp⟩ := (hc a ha).2.mp h
        exact ⟨_,emit l y hl hy,by simp only [outputs,hy0,add_zero]; positivity⟩
      · obtain ⟨r,hr,hp⟩ := (hd a ha).2.mp h
        exact ⟨_,emit x r hx hr,by simp only [outputs,hx0,zero_add]; positivity⟩
    · rintro ⟨z,hz,hp⟩
      obtain ⟨l,r,hl,hr,_,he⟩ := (C.join_iff D ..).mp hz
      have hh : 2 * z true = l true + r true := sub_eq_zero.mp (he true)
      by_cases h : 0 < l true
      · exact Or.inl ((hc a ha).2.mpr ⟨_,hl,h⟩)
      · exact Or.inr ((hd a ha).2.mpr ⟨_,hr,by linarith⟩)

end Question

end KFOL.Rounds.Game.Predicates
