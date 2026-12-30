module

public import KFOL.Rounds.Predicates.Pointwise

/-! # Reference payments

A keeps the residual prize after B and the remaining roles have been paid.
A coupon is a positive slot paying a quarter to one designated role.
Distinct coupons have distinct slots.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison

universe u
variable {U H V : Type u}

structure Split [Fintype U] (y : ℝ) (c : U → ℝ) : Prop where
  nonneg : 0 ≤ y
  rest : ∀ i, 0 ≤ c i
  total : y + (∑ i, c i) ≤ 1

namespace Split

variable [Fintype U] {y : ℝ} {c : U → ℝ}

def amounts (y : ℝ) (c : U → ℝ) : Actor U → ℝ
  | none => 1 - (y + ∑ i, c i)
  | some none => y
  | some (some i) => c i

theorem simplex (h : Split y c) : amounts y c ∈ simplexWeights (Actor U) := by
  rw [mem_simplexWeights]
  constructor
  · rintro (_ | _ | i)
    · exact sub_nonneg.mpr h.total
    · exact h.nonneg
    · exact h.rest i
  · rw [Fintype.sum_option,Fintype.sum_option]
    simp only [amounts,sub_add_cancel]

def pay (h : Split y c) := PMF.ofSimplex h.simplex

theorem pay_weights (h : Split y c) (i : Actor U) :
    weights h.pay i = amounts y c i :=
  congrFun (PMF.ofSimplex_toReal h.simplex) i

theorem payA (h : Split y c) : weights h.pay A = 1 - (y + ∑ i, c i) := h.pay_weights _
theorem payB (h : Split y c) : weights h.pay B = y := h.pay_weights _
theorem payP (h : Split y c) (i : U) : weights h.pay (P i) = c i := h.pay_weights _

theorem duo (y : ℝ) (h : 0 ≤ y ∧ y ≤ 1) : Split y (fun _ : U => 0) :=
  ⟨h.1,fun _ => le_rfl,by simpa using h.2⟩

variable [DecidableEq U]

theorem single (y : ℝ) (o : U) (c : ℝ) (hy : 0 ≤ y) (hc : 0 ≤ c) (ht : y + c ≤ 1) :
    Split y (fun i => if i = o then c else 0) :=
  ⟨hy,fun _ => ite_nonneg hc le_rfl,by simpa using ht⟩

end Split

namespace Labels

variable (L : Labels U H V) (o : U)

def coupon (k : H × Option U) : Move H V :=
  slot (k.2.elim (L.counter k.1) (L.share k.1)) true

def Distinct : Prop := Function.Injective L.coupon

def recipient (m : Move H V) : Option U :=
  Function.extend L.coupon (fun k => some (k.2.getD o)) (fun _ => none) m

theorem gives_share (hd : L.Distinct) (h : H) (i : U) :
    L.recipient o (slot (L.share h i) true) = some i :=
  Function.Injective.extend_apply hd (fun k => some (k.2.getD o)) (fun _ => none) (h,some i)

theorem gives_counter (hd : L.Distinct) (h : H) :
    L.recipient o (slot (L.counter h) true) = some o :=
  Function.Injective.extend_apply hd (fun k => some (k.2.getD o)) (fun _ => none) (h,none)

theorem gives_mark (h : H) : L.recipient o (mark h) = none := by
  apply Function.extend_apply'
  rintro ⟨k,hk⟩
  simp [coupon,slot,mark] at hk

variable [Fintype U] [DecidableEq U]

def award (m : Move H V) (i : U) : ℝ := if L.recipient o m = some i then 1 / 4 else 0

omit [Fintype U] in
theorem award_nonneg (m : Move H V) (i : U) : 0 ≤ L.award o m i :=
  ite_nonneg (by norm_num) le_rfl

theorem award_total (m : Move H V) : ∑ i, L.award o m i ≤ 1 / 4 := by
  cases h : L.recipient o m <;> simp [award,h]

theorem fair (m : Move H V) : Split (1 / 4) (L.award o m) :=
  ⟨by norm_num,L.award_nonneg o m,by linarith [L.award_total o m]⟩

def base (m : Move H V) : PMF (Actor U) := (L.fair o m).pay

theorem baseA (m : Move H V) :
    1 / 2 ≤ weights (L.base o m) A ∧ weights (L.base o m) A ≤ 3 / 4 := by
  rw [base,Split.payA]
  have hl : 0 ≤ ∑ i, L.award o m i := Finset.sum_nonneg fun i _ => L.award_nonneg o m i
  constructor <;> linarith [L.award_total o m]

theorem baseB (m : Move H V) : weights (L.base o m) B = 1 / 4 := (L.fair o m).payB

theorem baseP (m : Move H V) (i : U) :
    weights (L.base o m) (P i) = L.award o m i := (L.fair o m).payP i

variable [Fintype H] [DecidableEq H] [DecidableEq V]

theorem observer (hd : L.Distinct) (m : Move H V) :
    weights (L.base o m) (P o) = ∑ h, 1 / 4 *
      (atom (some (slot (L.share h o) true)) (some m) +
       atom (some (slot (L.counter h) true)) (some m)) := by
  rw [baseP]
  have hi (j k : H × Option U) :
      atom (some (L.coupon j)) (some (L.coupon k)) = if k = j then 1 else 0 := by
    simp only [atom, Option.some.injEq, Function.Injective.eq_iff hd]
  change _ = ∑ h, 1 / 4 *
    (atom (some (L.coupon (h,some o))) (some m) + atom (some (L.coupon (h,none))) (some m))
  by_cases h : m ∈ Set.range L.coupon
  · obtain ⟨⟨h,i⟩,rfl⟩ := h
    have hr : L.recipient o (L.coupon (h,i)) = some (i.getD o) :=
      Function.Injective.extend_apply hd (fun k => some (k.2.getD o)) (fun _ => none) (h,i)
    rw [Finset.sum_eq_single h]
    · cases i <;> simp [award,hr,hi]
    · intro j _ hj
      simp [hi,Ne.symm hj]
    · simp
  · have hr : L.recipient o m = none := Function.extend_apply' _ _ _ h
    have hm (k : H × Option U) : m ≠ L.coupon k := fun e => h ⟨k,e.symm⟩
    simp [award,hr,atom,hm]

end Labels

end KFOL.Rounds.Game.Predicates
