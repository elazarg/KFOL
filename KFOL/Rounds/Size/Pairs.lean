module

public import KFOL.Rounds.Size.Nodes

/-! # Counting simultaneous nodes, with public decisions free

The count is taken on the original explicit tree. It includes every
occurrence of each continuation, whether or not it is reached in play.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open PairGate Scalar

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

def pairs : Game R → ℕ
  | .leaf _ => 0
  | .round sizes next =>
    (if ∃ i j, i ≠ j ∧ 0 < sizes i ∧ 0 < sizes j then 1 else 0) + ∑ x, pairs (next x)

@[simp] theorem pairs_leaf (x : R) : pairs (.leaf x) = 0 := rfl

theorem pairs_child {sizes : R → ℕ} {next : ((x : R) → Fin (sizes x+1)) → Game R}
    (a : (x : R) → Fin (sizes x+1)) :
    pairs (next a) ≤ pairs (.round sizes next) := by
  rw [pairs]
  apply le_add_left
  exact Finset.single_le_sum (f := fun x => pairs (next x))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

namespace PairIndex

abbrev Actions (i j : R) := (x : R) → Fin (binarySizes i j x+1)

def bits {i j : R} (x : Actions i j) : Bool × Bool :=
  (decide ((x i).val = 0),decide ((x j).val = 0))

def action (i j : R) (b : Bool × Bool) : Actions i j :=
  fun x => if h : x = i ∨ x = j then
      if (if x = i then b.1 else b.2) then 0 else oneAction i j x h
    else 0

omit [Fintype R] in
theorem bits_action {i j : R} (ij : i ≠ j) (b : Bool × Bool) :
    bits (action i j b) = b := by
  rcases b with ⟨x,y⟩
  cases x <;> cases y <;> simp [bits,action,oneAction,ij.symm]

omit [Fintype R] in
private theorem bit_eq {n : ℕ} (hn : n ≤ 1) (a b : Fin (n+1))
    (e : decide (a.val = 0) = decide (b.val = 0)) : a.val = b.val := by
  have : a.val = 0 ↔ b.val = 0 := by simpa using e
  omega

omit [Fintype R] in
theorem injective (i j : R) : Function.Injective (@bits R _ i j) := by
  intro x y e
  funext k
  apply Fin.ext
  by_cases ki : k = i
  · subst k; exact bit_eq (by simp [binarySizes]) _ _ (congrArg Prod.fst e)
  by_cases kj : k = j
  · subst k; exact bit_eq (by simp [binarySizes]) _ _ (congrArg Prod.snd e)
  have hx := (x k).isLt
  have hy := (y k).isLt
  have eq : binarySizes i j k = 0 := by simp [binarySizes,ki,kj]
  omega

def index {i j : R} (ij : i ≠ j) : Actions i j ≃ Bool × Bool where
  toFun := bits
  invFun := action i j
  left_inv _ := injective i j (bits_action ij _)
  right_inv := bits_action ij

omit [Fintype R] in
theorem gate_eq {i j : R} (ij : i ≠ j) (next : Actions i j → Game R) :
    Game.round (binarySizes i j) next = gate i j
      (next (action i j (true,true))) (next (action i j (false,true)))
      (next (action i j (true,false))) (next (action i j (false,false))) := by
  unfold gate
  congr 1
  funext x
  have eq : action i j (bits x) = x := (index ij).left_inv _
  by_cases hi : (x i).val = 0 <;> by_cases hj : (x j).val = 0 <;>
    simpa [bits,hi,hj] using congrArg next eq.symm

end PairIndex

theorem pairs_gate {i j : R} (ij : i ≠ j) (G L T B : Game R) :
    pairs (gate i j G L T B) = 1 + pairs G + pairs L + pairs T + pairs B := by
  have both : ∃ a b, a ≠ b ∧ 0 < binarySizes i j a ∧ 0 < binarySizes i j b :=
    ⟨i,j,ij,by simp [binarySizes],by simp [binarySizes]⟩
  let f (b : Bool × Bool) := if b.1 then if b.2 then pairs G else pairs T
                             else if b.2 then pairs L else pairs B
  rw [gate,pairs,ite_eq_left both,
    Fintype.sum_equiv (PairIndex.index ij) _ f (by
      intro x
      change pairs _ = f (PairIndex.bits x)
      simp only [f,PairIndex.bits,decide_eq_true_eq]
      split <;> split <;> rfl)]
  simp [Fintype.sum_prod_type,f]
  omega

end KFOL.Rounds.Game.Size
