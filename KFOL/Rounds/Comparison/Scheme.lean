module

public import KFOL.Rounds.Comparison.Budget

/-! # An explicit two-quit table

On ordinary cells the base pays a column-dependent share to the row
player and a row-dependent share to the column player. A signed test
perturbs the residual share of the judge. A designated passive winner
instead gets the whole prize at its assigned cells, independent of tests.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Comparison
open GameTheory.Math.Probability Seat

universe u v
variable {R : Type v} {X Y T : Type u} {m : ℕ}

/-- Arithmetic conditions sufficient for a valid table, including the grid. -/
structure Scheme (owner : Seat ↪ R) (m : ℕ) (A : Y → ℝ) (B : X → ℝ)
    (F : T → X → Y → ℝ) (gift : X → Y → Option R) : Prop where
  shareA (y) : 0 ≤ A y ∧ A y ≤ 1 / 4 ∧ Grid m (A y)
  shareB (x) : 0 ≤ B x ∧ B x ≤ 1 / 2 ∧ Grid m (B x)
  tests (t x y) : |F t x y| ≤ 1 / 4 ∧ |F t x y| ≤ A y + B x ∧ Grid m (F t x y)
  outside (x y r) : gift x y = some r →
    r ∉ Set.range owner ∧ A y = 0 ∧ B x = 0 ∧ ∀ t, F t x y = 0
  quarter : Grid m (1 / 4)

namespace Scheme

variable {owner : Seat ↪ R} {A : Y → ℝ} {B : X → ℝ}
variable {F : T → X → Y → ℝ} {gift : X → Y → Option R}
variable (S : Scheme owner m A B F gift)
include S

theorem base (x : X) (y : Y) : Budget m (A y) (B x) (1 - A y - B x) := by
  obtain ⟨ha,ha',ga⟩ := S.shareA y
  obtain ⟨hb,hb',gb⟩ := S.shareB x
  exact ⟨ha,hb,by linarith,by ring,ga,gb,((Grid.one _).sub ga).sub gb⟩

theorem question (t : T) (x : X) (y : Y) (s : Bool) :
    Budget m (1 - (1 - A y - B x + (if s then F t x y else -F t x y))) 0
      (1 - A y - B x + (if s then F t x y else -F t x y)) := by
  obtain ⟨_,ha,ga⟩ := S.shareA y
  obtain ⟨_,hb,gb⟩ := S.shareB x
  obtain ⟨hu,hv,gf⟩ := S.tests t x y
  have hq : Grid m (1 - A y - B x + (if s then F t x y else -F t x y)) := by
    apply (((Grid.one _).sub ga).sub gb).add
    split
    · exact gf
    · simpa only [zero_sub] using (Grid.zero m).sub gf
  refine ⟨?_,le_rfl,?_,by ring,(Grid.one m).sub hq,Grid.zero _,hq⟩
  · obtain ⟨u,v⟩ := abs_le.mp hv
    split <;> linarith
  · obtain ⟨u,v⟩ := abs_le.mp hu
    split <;> linarith

theorem tie (x : X) : Budget m (1 - B x) (B x) 0 := by
  obtain ⟨h,h',g⟩ := S.shareB x
  exact ⟨by linarith,h,le_rfl,by ring,(Grid.one m).sub g,g,Grid.zero m⟩

theorem claim : Budget m (1 - 1 / 4) (1 / 4) 0 :=
  ⟨by norm_num,by norm_num,le_rfl,by norm_num,(Grid.one m).sub S.quarter,S.quarter,Grid.zero m⟩

theorem fallback : Budget m 0 (1 / 2) (1 / 2) := by
  have h : Grid m (1 / 2) := by convert S.quarter.add S.quarter using 1; norm_num
  exact ⟨le_rfl,by norm_num,by norm_num,by norm_num,Grid.zero m,h,h⟩

variable [Fintype R] [DecidableEq R]
omit S

def table (S : Scheme owner m A B F gift) : Table X Y T R
  | x, .inl y, a =>
    match gift x y with
    | some r => PMF.pure r
    | none =>
      match a with
      | none => (S.base x y).pay owner
      | some (t,s) => (S.question t x y s).pay owner
  | x, .inr false, none => (S.tie x).pay owner
  | _, .inr true, none => S.claim.pay owner
  | _, .inr _, some _ => S.fallback.pay owner

include S

theorem ticket (x : X) (y : Column Y) (a : Audit T) : Ticket owner m (S.table x y a) := by
  rcases y with y | b
  · cases h : gift x y with
    | some r =>
      simp only [table,h]
      exact Ticket.pure ..
    | none =>
      rcases a with _ | ⟨t,s⟩ <;> simp only [table,h] <;> apply Budget.ticket
  · cases b <;> cases a <;> simp only [table] <;> apply Budget.ticket

theorem signed : Signed owner S.table A B F (1 / 4) (S.fallback.pay owner) := by
  have hz (r : R) (hr : r ∉ Set.range owner) (i : Seat) :
      weights (PMF.pure r) (owner i) = 0 := by
    have h : owner i ≠ r := fun e => hr ⟨i,e⟩
    simp [weights, PMF.pure_apply, h]
  constructor
  · intro x y
    cases h : gift x y with
    | none => simp only [table,h,Budget.pay_row]
    | some r =>
      obtain ⟨hr,ha,_⟩ := S.outside x y r h
      simp only [table,h,hz r hr,ha]
  · intro x y
    cases h : gift x y with
    | none => simp only [table,h,Budget.pay_col]
    | some r =>
      obtain ⟨hr,_,hb,_⟩ := S.outside x y r h
      simp only [table,h,hz r hr,hb]
  · intro x y t s
    cases h : gift x y with
    | none => simp only [table,h,Budget.pay_col]
    | some r => simp only [table,h,hz r (S.outside x y r h).1]
  · intro x y t
    cases h : gift x y with
    | none => simp only [table,h,Budget.pay_judge,ite_true]
    | some r => simp only [table,h,(S.outside x y r h).2.2.2 t,add_zero]
  · intro x y t
    cases h : gift x y with
    | none => simp [table,h,Budget.pay_judge,sub_eq_add_neg]
    | some r => simp only [table,h,(S.outside x y r h).2.2.2 t,sub_zero]
  · intro x
    simp only [table,Budget.pay_col]
  · intro x
    simp only [table,Budget.pay_col]
  · intro x b
    cases b <;> simp only [table,Budget.pay_judge]
  · intro x b t s
    cases b <;> rfl
  · rw [Budget.pay_col]
    norm_num
  · rw [Budget.pay_judge]
    norm_num

theorem passive (x : X) (y : Y) (r : R) (hr : r ∉ Set.range owner) :
    weights (S.table x (.inl y) none) r = if gift x y = some r then 1 else 0 := by
  cases h : gift x y with
  | none => simp [table,h,Budget.pay_outside _ _ r hr]
  | some s => by_cases e : r = s <;> simp [table,h,weights, PMF.pure_apply, eq_comm, e]

end Scheme

end KFOL.Rounds.Game.Comparison
