module

public import KFOL.Equational.Rooted.Upper
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.Abel

/-! # A lower bound from additive weights along the root

Assign any abelian group element to each operation symbol. Equality of
the two sums for every basis equation forces every weight to vanish.
Over the two-element group this gives the lower bound by counting.
-/

@[expose] public section

namespace KFOL.Equational.Rooted

variable {σ : ℕ → Type*} {V : Type*} {G : Type*} [AddCommGroup G]
  {M : Type*} [(language σ).Structure M] {T : Theory σ}

def weight (port : Port σ) (c : Op σ → G) : Term σ V → G
  | .var _ => 0
  | @FirstOrder.Language.Term.func _ _ k f a =>
    weight port c (a (port f)) + c ⟨k,f⟩

@[instance_reducible] def shifted (port : Port σ) (c : Op σ → G) :
    (language σ).Structure G where
  funMap f a := a (port f) + c ⟨_,f⟩
  RelMap f := nomatch f

theorem eval_shifted (port : Port σ) (c : Op σ → G) (t : Term σ V) (v : V → G) :
    letI := shifted port c
    t.realize v = v (root port t) + weight port c t := by
  let _ := shifted port c
  induction t with
  | var => exact (add_zero _).symm
  | @func k f a ih =>
    change (a (port f)).realize v + c ⟨k,f⟩ = _
    rw [ih,add_assoc]
    rfl

theorem weights_vanish (port : Port σ) (idem : Idem σ M) (pres : Preserves port M)
    (basis : IsBasis M T) (c : Op σ → G)
    (balanced : ∀ e ∈ T, weight port c e.lhs = weight port c e.rhs) :
    ∀ f, c f = 0 := by
  let _ := shifted port c
  have hm : Models T G := by
    intro e he v
    rw [eval_shifted,eval_shifted,balanced e he,pres e (basis.models e he)]
  intro f
  have valid : (unit f).Holds M := (holds_unit _).mpr (idem f.2)
  have eq := (holds_unit f).mp ((basis.inVariety hm).2 _ valid) 0
  change 0 + c f = 0 at eq
  rwa [zero_add] at eq

theorem weight_sub (port : Port σ) (c d : Op σ → G) (t : Term σ V) :
    weight port (fun f => c f - d f) t = weight port c t - weight port d t := by
  induction t with
  | var => simp [weight]
  | func f a ih => rw [weight,weight,weight,ih]; abel

theorem lower [Finite (Op σ)] (port : Port σ) (idem : Idem σ M) (pres : Preserves port M)
    (fin : T.Finite) (basis : IsBasis M T) : Nat.card (Op σ) ≤ T.ncard := by
  classical
  let _ := Fintype.ofFinite (Op σ)
  let _ := fin.fintype
  let code := fun (c : Op σ → Fin 2) (e : T) =>
    weight port c e.val.lhs - weight port c e.val.rhs
  have inj : Function.Injective code := by
    intro c d eq
    have balanced : ∀ e ∈ T, weight port (fun f => c f - d f) e.lhs =
        weight port (fun f => c f - d f) e.rhs := by
      intro e he
      have pair := congrFun eq ⟨e,he⟩
      change weight port c e.lhs - weight port c e.rhs =
        weight port d e.lhs - weight port d e.rhs at pair
      rw [weight_sub,weight_sub]
      apply sub_eq_zero.mp
      rw [show weight port c e.lhs - weight port d e.lhs -
        (weight port c e.rhs - weight port d e.rhs) =
        weight port c e.lhs - weight port c e.rhs -
        (weight port d e.lhs - weight port d e.rhs) by abel, pair, sub_self]
    exact funext fun f => sub_eq_zero.mp (weights_vanish port idem pres basis _ balanced f)
  have card := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun, Fintype.card_fin] at card
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp card

end KFOL.Equational.Rooted
