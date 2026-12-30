module

public import KFOL.Rounds.Predicates.Gates

/-! # Combining finite systems of quadratic equations

A circuit has named inputs and two real outputs in the unit interval.
The two outputs encode a signed quantity in arithmetic circuits. In a
question circuit one output is the signal and the other can hold slack.
Composition uses disjoint sets of wires and equates corresponding inputs.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open Comparison Slot

universe u
variable {I : Type u}

abbrev Outputs := Bool → ℝ

def outputs (p n : ℝ) : Outputs
  | true => p
  | false => n

theorem outputs_cube {p n : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hn : 0 ≤ n ∧ n ≤ 1) :
    InCube (outputs p n) := fun b => by cases b; exact hn; exact hp

structure Circuit (I : Type u) where
  W : Type u
  E : Type u
  [wires : Fintype W]
  [checks : Fintype E]
  input : I → W
  output : Bool → W
  test : E → (W → ℝ) → ℝ
  valid (e : E) : Gate (test e)

attribute [instance] Circuit.wires Circuit.checks

namespace Circuit

def Emits (C : Circuit I) (a : I → ℝ) (y : Outputs) : Prop :=
  ∃ x, InCube x ∧ (∀ e, C.test e x = 0) ∧ x ∘ C.input = a ∧ x ∘ C.output = y

theorem Emits.cube {C : Circuit I} {a : I → ℝ} {y : Outputs} (hy : C.Emits a y) : InCube y := by
  obtain ⟨x,hx,_,_,rfl⟩ := hy
  exact fun b => hx (C.output b)

variable [Fintype I]

def initial (f : Bool → (I ⊕ Bool → ℝ) → ℝ) (h : ∀ b, Gate (f b)) : Circuit I where
  W := I ⊕ Bool
  E := I ⊕ Bool
  input := Sum.inl
  output := Sum.inr
  test := Sum.elim (fun _ _ => 0) f
  valid e := by
    rcases e with _ | b
    · exact Gate.zero
    · exact h b

theorem initial_iff {f : Bool → (I ⊕ Bool → ℝ) → ℝ} {h : ∀ b, Gate (f b)}
    {a : I → ℝ} (ha : InCube a) (y : Outputs) :
    (initial f h).Emits a y ↔ InCube y ∧ ∀ b, f b (Sum.elim a y) = 0 := by
  constructor
  · rintro ⟨x,hx,ht,rfl,rfl⟩
    have he : Sum.elim (x ∘ (initial f h).input) (x ∘ (initial f h).output) = x := by
      funext i
      rcases i with _ | _ <;> rfl
    rw [he]
    exact ⟨fun b => hx (.inr b),fun b => ht (.inr b)⟩
  · rintro ⟨hy,ht⟩
    refine ⟨Sum.elim a y,?_,?_,rfl,rfl⟩
    · rintro (i | b)
      · exact ha i
      · exact hy b
    · rintro (_ | b)
      · rfl
      · exact ht b

abbrev Port := Bool ⊕ Bool ⊕ Bool
abbrev out (b : Bool) : Port := .inl b
abbrev lhs (b : Bool) : Port := .inr (.inl b)
abbrev rhs (b : Bool) : Port := .inr (.inr b)

def packed (y l r : Outputs) : Port → ℝ := Sum.elim y (Sum.elim l r)

variable (C D : Circuit I)

abbrev Wires := Bool ⊕ C.W ⊕ D.W

def ports : Port → Wires C D
  | .inl b => .inl b
  | .inr (.inl b) => .inr (.inl (C.output b))
  | .inr (.inr b) => .inr (.inr (D.output b))

abbrev fromL (w : C.W) : Wires C D := .inr (.inl w)
abbrev fromR (w : D.W) : Wires C D := .inr (.inr w)

def join (f : Bool → (Port → ℝ) → ℝ) (h : ∀ b, Gate (f b)) : Circuit I where
  W := Wires C D
  E := C.E ⊕ D.E ⊕ I ⊕ Bool
  input i := fromL C D (C.input i)
  output := Sum.inl
  test
    | .inl e => fun x => C.test e (x ∘ fromL C D)
    | .inr (.inl e) => fun x => D.test e (x ∘ fromR C D)
    | .inr (.inr (.inl i)) => fun x => x (fromL C D (C.input i)) - x (fromR C D (D.input i))
    | .inr (.inr (.inr b)) => fun x => f b (x ∘ ports C D)
  valid e := by
    rcases e with e | e | i | b
    · exact (C.valid e).pull _
    · exact (D.valid e).pull _
    · exact (Gate.wire _).sub (Gate.wire _)
    · exact (h b).pull _

theorem join_iff {f : Bool → (Port → ℝ) → ℝ} {h : ∀ b, Gate (f b)}
    (a : I → ℝ) (y : Outputs) :
    (C.join D f h).Emits a y ↔
      ∃ l r, C.Emits a l ∧ D.Emits a r ∧ InCube y ∧ ∀ b, f b (packed y l r) = 0 := by
  constructor
  · rintro ⟨x,hx,ht,rfl,rfl⟩
    let l := x ∘ fromL C D
    let r := x ∘ fromR C D
    have hi : r ∘ D.input = l ∘ C.input := by
      funext i
      exact (sub_eq_zero.mp (ht (.inr (.inr (.inl i))))).symm
    refine ⟨l ∘ C.output,r ∘ D.output,
      ⟨l,fun w => hx _,fun e => ht (.inl e),rfl,rfl⟩,
      ⟨r,fun w => hx _,fun e => ht (.inr (.inl e)),hi,rfl⟩,
      fun b => hx (.inl b),?_⟩
    have he : packed (x ∘ (C.join D f h).output) (l ∘ C.output) (r ∘ D.output) =
        x ∘ ports C D := by
      funext k
      rcases k with _ | _ | _ <;> rfl
    rw [he]
    exact fun b => ht (.inr (.inr (.inr b)))
  · rintro ⟨l,r,⟨x,hx,hc,hci,hco⟩,⟨z,hz,hd,hdi,hdo⟩,hy,hf⟩
    let w : Wires C D → ℝ := Sum.elim y (Sum.elim x z)
    refine ⟨w,?_,?_,hci,rfl⟩
    · rintro (b | i | j)
      · exact hy b
      · exact hx i
      · exact hz j
    · rintro (e | e | i | b)
      · exact hc e
      · exact hd e
      · exact sub_eq_zero.mpr (congrFun (hci.trans hdi.symm) i)
      · have he : w ∘ ports C D = packed y l r := by
          rw [← hco,← hdo]
          funext k
          rcases k with _ | _ | _ <;> rfl
        exact (congrArg (f b) he).trans (hf b)

end Circuit

end KFOL.Rounds.Game.Predicates
