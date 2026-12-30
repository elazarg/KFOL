module

public import KFOL.Rounds.PairConstruction

/-! # Charging explicit trees for one-use tests

A leaf and each occurrence of a round cost one. In particular, every tuple
of a round incurs the full cost of its child, even for equal continuations.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open PairGate

universe u
variable {R : Type u} [DecidableEq R] [Fintype R]

def nodes : Game R → ℕ
  | .leaf _ => 1
  | .round _ next => 1 + ∑ a, nodes (next a)

@[simp] theorem nodes_leaf (x : R) : nodes (.leaf x) = 1 := rfl

omit [Fintype R] in
private theorem bit_eq {n : ℕ} (hn : n ≤ 1) (x y : Fin (n+1))
    (e : decide (x.val = 0) = decide (y.val = 0)) : x.val = y.val := by
  have : x.val = 0 ↔ y.val = 0 := by simpa using e
  omega

theorem nodes_gate {i j : R} (ij : i ≠ j) (G L T B : Game R) :
    nodes (gate i j G L T B) = 1 + nodes G + nodes L + nodes T + nodes B := by
  let f : ((a : R) → Fin (binarySizes i j a+1)) → Bool × Bool :=
    fun x => (decide ((x i).val = 0), decide ((x j).val = 0))
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro x y e
      funext a
      apply Fin.ext
      by_cases ai : a = i
      · subst a; exact bit_eq (by simp [binarySizes]) _ _ (congrArg Prod.fst e)
      by_cases aj : a = j
      · subst a; exact bit_eq (by simp [binarySizes]) _ _ (congrArg Prod.snd e)
      have bx := (x a).isLt
      have by' := (y a).isLt
      have hz : binarySizes i j a = 0 := by simp [binarySizes,ai,aj]
      omega
    · rw [Fintype.card_pi, Fintype.card_prod, Fintype.card_bool]
      simp_rw [Fintype.card_fin]
      have eq (x : R) : binarySizes i j x + 1 = if x ∈ ({i,j} : Finset R) then 2 else 1 := by
        simp only [binarySizes,Finset.mem_insert,Finset.mem_singleton]; split <;> rfl
      simp_rw [eq]
      rw [Fintype.prod_ite_mem]
      simp [ij]
  let cost (b : Bool × Bool) := if b.1 then if b.2 then nodes G else nodes T
                                else if b.2 then nodes L else nodes B
  rw [gate, nodes, Fintype.sum_equiv (Equiv.ofBijective f bij) _ cost (by
    intro x
    change nodes _ = cost (f x)
    simp only [cost,f,decide_eq_true_eq]
    split <;> split <;> rfl)]
  simp [Fintype.sum_prod_type,cost]
  omega

@[simp] theorem nodes_public (i : R) (G L : Game R) :
    nodes (publicChoice i G L) = 1 + nodes G + nodes L := by
  let sizes (x : R) : ℕ := if x = i then 1 else 0
  let f : ((a : R) → Fin (sizes a+1)) → Bool := fun x => decide ((x i).val = 0)
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro x y e
      funext a
      apply Fin.ext
      by_cases ai : a = i
      · subst a; exact bit_eq (by simp [sizes]) _ _ e
      have bx := (x a).isLt
      have by' := (y a).isLt
      have hz : sizes a = 0 := by simp [sizes,ai]
      omega
    · rw [Fintype.card_pi, Fintype.card_bool]
      simp_rw [Fintype.card_fin]
      have eq (x : R) : sizes x + 1 = if x = i then 2 else 1 := by
        unfold sizes; split <;> rfl
      simp [eq]
  let cost (b : Bool) := if b then nodes G else nodes L
  rw [publicChoice, nodes, Fintype.sum_equiv (Equiv.ofBijective f bij) _ cost (by
    intro x
    change nodes _ = cost (f x)
    simp only [cost,f,decide_eq_true_eq]
    split <;> rfl)]
  simp [cost,add_assoc]

/-- The size after filling the hole differs from the experiment's marker
cost by precisely the component size less one. -/
theorem experiment_cost {E : Game R → Game R} (h : Experiment E)
    (x : R) (G : Game R) : nodes (E G) + 1 = nodes (E (.leaf x)) + nodes G := by
  induction h with
  | start _ _ ij _ _ _ => rw [nodes_gate ij,nodes_gate ij,nodes_leaf]; omega
  | extend _ _ _ ih => rw [nodes_public,nodes_public]; omega

theorem nodes_chain {C : ℕ} {exit : R → Game R} (xs : List R)
    (he : ∀ x ∈ xs, nodes (exit x) ≤ C) (G : Game R) :
    nodes (chain exit xs G) ≤ nodes G + xs.length * (1+C) := by
  induction xs generalizing G with
  | nil => simp [chain]
  | cons x xs ih =>
    rw [chain,List.length_cons,Nat.add_mul,one_mul]
    apply (ih (fun y hy => he y (by simp [hy])) _).trans
    rw [nodes_public]
    have := he x (by simp)
    omega

end KFOL.Rounds.Game.Size
