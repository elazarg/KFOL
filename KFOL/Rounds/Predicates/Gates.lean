module

public import KFOL.Rounds.Predicates.Realization

/-! # Integer quadratic gates

The circuit compiler below only needs linear combinations of constants,
variables and products of two variables. Gate arithmetic here is exact
on every real vector, including vectors outside the cube.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open Comparison

universe u v
variable {W : Type u} [Fintype W]

def Gate (f : (W → ℝ) → ℝ) : Prop := ∃ q : Quadratic W, ∀ x, q.eval x = f x

namespace Gate

theorem constant (a : ℤ) : Gate (W := W) (fun _ => a) :=
  ⟨⟨a,fun _ => 0,fun _ _ => 0⟩,by simp [Quadratic.eval]⟩

theorem nat (a : ℕ) : Gate (W := W) (fun _ => a) := by
  simpa only [Int.cast_natCast] using constant (W := W) a

theorem zero : Gate (W := W) (fun _ => 0) := by
  simpa only [Int.cast_zero] using constant (W := W) 0

theorem wire (i : W) : Gate (fun x => x i) := by
  classical
  exact ⟨⟨0,fun j => if i = j then 1 else 0,fun _ _ => 0⟩,by simp [Quadratic.eval]⟩

theorem product (i j : W) : Gate (fun x => x i * x j) := by
  classical
  refine ⟨⟨0,fun _ => 0,fun a b => if i = a then (if j = b then 1 else 0) else 0⟩,?_⟩
  intro x
  simp [Quadratic.eval,ite_mul]

variable {f g : (W → ℝ) → ℝ}

theorem add (hf : Gate f) (hg : Gate g) : Gate (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨⟨a.constant + b.constant,fun i => a.linear i + b.linear i,
    fun i j => a.product i j + b.product i j⟩,fun x => ?_⟩
  simp only [← ha,← hb]
  simp only [Quadratic.eval,Int.cast_add,add_mul,Finset.sum_add_distrib]
  ring

theorem sub (hf : Gate f) (hg : Gate g) : Gate (fun x => f x - g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨⟨a.constant - b.constant,fun i => a.linear i - b.linear i,
    fun i j => a.product i j - b.product i j⟩,fun x => ?_⟩
  simp only [← ha,← hb]
  simp only [Quadratic.eval,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  ring

theorem mul (n : ℕ) (hf : Gate f) : Gate (fun x => n * f x) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨⟨n * a.constant,fun i => n * a.linear i,fun i j => n * a.product i j⟩,fun x => ?_⟩
  simp only [← ha]
  simp only [Quadratic.eval,Int.cast_mul,Int.cast_natCast,mul_add,Finset.mul_sum,mul_assoc]

theorem twice (hf : Gate f) : Gate (fun x => 2 * f x) := by
  simpa only [Nat.cast_ofNat] using mul 2 hf

theorem pull {X : Type v} [Fintype X] (hf : Gate f) (i : W → X) :
    Gate (fun x => f (x ∘ i)) := by
  classical
  obtain ⟨a,ha⟩ := hf
  exact ⟨a.rename i,fun x => (a.eval_rename i x).trans (ha _)⟩

end Gate

end KFOL.Rounds.Game.Predicates
