module

public import KFOL.Rounds.Predicates.Numeric

/-! # Realizing numerical cells by deterministic subgames

The constant lottery stage needs just a singleton undecorated move at
each role. The modular compiler then supplies a literal game that has
the given law in every serialization order.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R] {p : PMF R}

namespace Numerical

omit [DecidableEq R] in
theorem denominator (hp : Numerical p) :
    ∃ m : ℕ, m ≠ 0 ∧ Ticket (Function.Embedding.refl R) m p := by
  unfold Numerical Number at hp
  choose r hr using hp
  let d := ∏ i, (r i).den
  have hd : 0 < d := Finset.prod_pos fun _ _ => Rat.den_pos _
  refine ⟨d,hd.ne',⟨?_,?_⟩⟩
  · intro i
    have h : (r i).den ∣ d :=
      Finset.dvd_prod_of_mem (fun j => (r j).den) (Finset.mem_univ i)
    obtain ⟨m,hm⟩ := h
    have he : ((r i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_ne_zero _)
    refine ⟨(r i).num * m,?_⟩
    rw [hr,Rat.cast_def,hm]
    push_cast
    field_simp
  · exact fun i h => (h ⟨i,rfl⟩).elim

theorem lottery [Nontrivial R] (hp : Numerical p) :
    ∃ G : Game R, ∀ order : ExplicitOrder R, G.sequentialValues order = {p} := by
  obtain ⟨m,hm,hp⟩ := hp.denominator
  let : NeZero m := ⟨hm⟩
  let c : (R → Unit) → PMF R := fun _ => p
  obtain ⟨f,hf⟩ := Comparison.realize (A := fun _ => Unit) c (fun _ => hp)
  refine ⟨_,fun order => (hf order).trans ?_⟩
  have he (σ : Mix (fun _ : R => Unit)) : outcome c σ = p := PMF.bind_const _ _
  ext q
  constructor
  · rintro ⟨σ,_,rfl⟩
    exact he σ
  · rintro (rfl : q = p)
    exact ⟨fun _ => PMF.pure (),fun _ _ => by rw [he,he],(he _).symm⟩

end Numerical

end KFOL.Rounds.Game.Predicates
