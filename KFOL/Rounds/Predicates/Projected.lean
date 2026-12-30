module

public import KFOL.Rounds.Predicates.Forward

/-! # Projections of rational semialgebraic predicates

We keep the witnesses explicitly in finite cubes. This language allows
a direct proof of the converse for arbitrary context trees without
appealing to real quantifier elimination.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates

universe u v
variable {I J : Type u}

namespace Polynomial

variable {f : (I → ℝ) → ℝ}

theorem subst (hf : Polynomial f) (g : (J → ℝ) → I → ℝ)
    (hg : ∀ i, Polynomial (fun y => g y i)) :
    Polynomial (fun y => f (g y)) := by
  induction hf with
  | constant r => exact constant r
  | input i => exact hg i
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh

theorem sum {K : Type v} [Fintype K] (f : K → (I → ℝ) → ℝ) (hf : ∀ k, Polynomial (f k)) :
    Polynomial (fun x => ∑ k, f k x) := by
  classical
  induction (Finset.univ : Finset K) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (I := I))
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (hf a).add ih

theorem prod {K : Type v} [Fintype K] (f : K → (I → ℝ) → ℝ) (hf : ∀ k, Polynomial (f k)) :
    Polynomial (fun x => ∏ k, f k x) := by
  classical
  induction (Finset.univ : Finset K) using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (one (I := I))
  | @insert a s ha ih => simpa only [Finset.prod_insert ha] using (hf a).mul ih

end Polynomial

namespace Semialgebraic

variable {S : (I → ℝ) → Prop}

theorem subst (h : Semialgebraic S) (g : (J → ℝ) → I → ℝ)
    (hg : ∀ i, Polynomial (fun y => g y i)) :
    Semialgebraic (fun y => S (g y)) := by
  induction h with
  | weak hf => exact weak (hf.subst g hg)
  | strict hf => exact strict (hf.subst g hg)
  | both _ _ ih jh => exact ih.both jh
  | either _ _ ih jh => exact ih.either jh
  | compl _ ih => exact ih.compl

theorem truth : Semialgebraic (I := I) (fun _ => True) := by
  simpa only [le_refl] using weak (Polynomial.zero (I := I))

end Semialgebraic

/-- A finite block of existentially quantified cube variables followed by
a quantifier-free rational semialgebraic predicate. -/
def Projected (S : (I → ℝ) → Prop) : Prop :=
  ∃ (W : Type u) (_ : Fintype W) (T : (I ⊕ W → ℝ) → Prop), Semialgebraic T ∧
    ∀ a, S a ↔ ∃ x, Comparison.Slot.InCube x ∧ T (Sum.elim a x)

namespace Projected
open Comparison.Slot

variable {S T : (I → ℝ) → Prop}

theorem of_semi (h : Semialgebraic S) : Projected S := by
  let g (y : I ⊕ PEmpty.{u+1} → ℝ) := y ∘ Sum.inl
  refine ⟨PEmpty.{u+1},inferInstance,fun y => S (g y),h.subst g (fun _ => Polynomial.input _),fun a => ?_⟩
  exact ⟨fun ha => ⟨fun _ => 0,fun _ => ⟨le_rfl,zero_le_one⟩,ha⟩,fun ⟨_,_,ha⟩ => ha⟩

theorem subst (h : Projected S) (g : (J → ℝ) → I → ℝ)
    (hg : ∀ i, Polynomial (fun y => g y i)) :
    Projected (fun y => S (g y)) := by
  obtain ⟨W,hW,U,hu,he⟩ := h
  let r (y : J ⊕ W → ℝ) := Sum.elim (g (y ∘ Sum.inl)) (y ∘ Sum.inr)
  refine ⟨W,hW,fun y => U (r y),hu.subst r ?_,fun a => he (g a)⟩
  rintro (i | w)
  · exact (hg i).subst (fun y => y ∘ Sum.inl) (fun _ => Polynomial.input _)
  · exact Polynomial.input _

theorem both (hs : Projected S) (ht : Projected T) : Projected (fun x => S x ∧ T x) := by
  obtain ⟨V,hV,S',hs',he⟩ := hs
  obtain ⟨W,hW,T',ht',hf⟩ := ht
  let l : (I ⊕ V ⊕ W → ℝ) → I ⊕ V → ℝ := fun x => x ∘ Sum.map id Sum.inl
  let r : (I ⊕ V ⊕ W → ℝ) → I ⊕ W → ℝ := fun x => x ∘ Sum.map id Sum.inr
  refine ⟨V ⊕ W, inferInstance, _, (hs'.subst l (fun _ => Polynomial.input _)).both
    (ht'.subst r (fun _ => Polynomial.input _)),fun a => ?_⟩
  simp only [he,hf]
  have hl (x : V ⊕ W → ℝ) : l (Sum.elim a x) = Sum.elim a (x ∘ Sum.inl) := by
    funext i
    cases i <;> rfl
  have hr (x : V ⊕ W → ℝ) : r (Sum.elim a x) = Sum.elim a (x ∘ Sum.inr) := by
    funext i
    cases i <;> rfl
  simp only [hl,hr]
  constructor
  · rintro ⟨⟨x,hx,ha⟩,⟨y,hy,hb⟩⟩
    refine ⟨Sum.elim x y,?_,ha,hb⟩
    rintro (i | j)
    · exact hx i
    · exact hy j
  · rintro ⟨x,hx,ha,hb⟩
    exact ⟨⟨x ∘ Sum.inl,fun i => hx _,ha⟩,⟨x ∘ Sum.inr,fun j => hx _,hb⟩⟩

theorem all {K : Type v} [Fintype K] (P : K → (I → ℝ) → Prop)
    (h : ∀ k, Projected (P k)) : Projected (fun a => ∀ k, P k a) := by
  classical
  have hs (s : Finset K) : Projected (fun a => ∀ k ∈ s, P k a) := by
    induction s using Finset.induction_on with
    | empty => simpa using (of_semi (Semialgebraic.truth (I := I)))
    | @insert i s hi ih =>
      simpa only [Finset.forall_mem_insert] using (h i).both ih
  simpa only [Finset.mem_univ,forall_const] using hs Finset.univ

theorem exists_cube [Fintype J] {P : (I ⊕ J → ℝ) → Prop} (h : Projected P) :
    Projected (fun a => ∃ x, InCube x ∧ P (Sum.elim a x)) := by
  obtain ⟨W,hW,U,hu,he⟩ := h
  let r (y : I ⊕ J ⊕ W → ℝ) := y ∘ (Equiv.sumAssoc I J W)
  refine ⟨J ⊕ W,inferInstance,_,hu.subst r (fun _ => Polynomial.input _),fun a => ?_⟩
  have hr (x : J ⊕ W → ℝ) :
      r (Sum.elim a x) = Sum.elim (Sum.elim a (x ∘ Sum.inl)) (x ∘ Sum.inr) := by
    funext i
    rcases i with (i | j) | k <;> rfl
  simp only [he,hr]
  constructor
  · rintro ⟨x,hx,y,hy,hp⟩
    refine ⟨Sum.elim x y,?_,hp⟩
    rintro (j | k)
    · exact hx j
    · exact hy k
  · rintro ⟨x,hx,hp⟩
    exact ⟨x ∘ Sum.inl,fun j => hx _,x ∘ Sum.inr,fun k => hx _,hp⟩

end Projected

end KFOL.Rounds.Game.Predicates
