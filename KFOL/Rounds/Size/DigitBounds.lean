module

public import KFOL.Rounds.Size.Denominators

/-! # Bit lengths of forced winner laws

The same reduced selection supplies all denominators. The base-two
logarithm of a common denominator is at most 2(2ⁿ−1), or n when
there are at most two players.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

namespace Denominator

def bits (n : ℕ) := 2*(2^n-1)

theorem add (m n : ℕ) : bits m + bits n ≤ bits (m+n) := by
  have a : 1 ≤ 2^m := Nat.succ_le_of_lt (by positivity)
  have b : 1 ≤ 2^n := Nat.succ_le_of_lt (by positivity)
  have le : 2^m + 2^n ≤ 2^m * 2^n + 1 := by nlinarith
  unfold bits
  rw [pow_add]
  omega

theorem increasing {n m : ℕ} (h : n ≤ m) : bits n ≤ bits m := by
  have le := Nat.pow_le_pow_right (by norm_num : 0 < 2) h
  unfold bits
  omega

private theorem combine {A B C D a b c d : ℕ}
    (u : A ≤ 2^(bits a)) (v : B ≤ 2^(bits b)) (w : C ≤ 2^(bits c)) (z : D ≤ 2^(bits d)) :
    4*(A*B*C*D)^2 ≤ 2^(bits (1+a+b+c+d)) := by
  have prod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul u v) w) z
  rw [← pow_add,← pow_add,← pow_add] at prod
  apply (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left prod 2)).trans
  rw [← pow_mul,show 4 = (2:ℕ)^2 by norm_num,← pow_add]
  apply Nat.pow_le_pow_right (by norm_num)
  have le : bits a+bits b+bits c+bits d ≤ bits (a+b+c+d) := by
    linarith [add a b,add (a+b) c,add (a+b+c) d]
  have e : bits (1+a+b+c+d) = 2+2*bits (a+b+c+d) := by
    have p : 1 ≤ 2^(a+b+c+d) := Nat.succ_le_of_lt (by positivity)
    rw [show 1+a+b+c+d = a+b+c+d+1 by omega]
    unfold bits
    rw [pow_succ]
    omega
  omega

private theorem binary_combine {A B C D a b c d : ℕ}
    (u : A ≤ 2^a) (v : B ≤ 2^b) (w : C ≤ 2^c) (z : D ≤ 2^d) :
    2*(A*B*C*D) ≤ 2^(1+a+b+c+d) := by
  have prod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul u v) w) z
  rw [← pow_add,← pow_add,← pow_add] at prod
  rw [show 1+a+b+c+d = a+b+c+d+1 by omega,pow_succ,mul_comm 2]
  exact Nat.mul_le_mul_right _ prod

end Denominator

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

def digitBound (R : Type u) [Fintype R] (n : ℕ) :=
  if Fintype.card R ≤ 2 then n else Denominator.bits n

theorem Reduced.denominator {G : Game R} {p : PMF R} (h : Reduced G p) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^(digitBound R (pairs G)) ∧ ∀ i, OnGrid d (weights p i) := by
  induction h with
  | leaf x =>
    refine ⟨1,by norm_num,Nat.succ_le_of_lt (by positivity),fun i => ?_⟩
    by_cases ix : i = x
    · rw [show weights (PMF.pure x) i = 1 by simp [ix,weights]]
      exact OnGrid.one _
    rw [show weights (PMF.pure x) i = 0 by simp [ix,weights]]
    exact OnGrid.zero _
  | node ij _ _ _ _ cyc _ hn h₁ h₂ h₃ h₄ =>
    obtain ⟨A,ap,u,ag⟩ := h₁
    obtain ⟨B,bp,v,bg⟩ := h₂
    obtain ⟨C,cp,w,cg⟩ := h₃
    obtain ⟨D,dp,z,dg⟩ := h₄
    rw [pairs_gate ij]
    unfold digitBound at u v w z ⊢
    by_cases two : Fintype.card R ≤ 2
    · simp only [ite_eq_left two] at u v w z ⊢
      obtain ⟨d,pos,le,grid⟩ :=
        Denominator.binary_stage two ap bp cp dp ag bg cg dg cyc hn
      exact ⟨d,pos,le.trans (Denominator.binary_combine u v w z),grid⟩
    · simp only [ite_eq_right two] at u v w z ⊢
      obtain ⟨d,pos,le,grid⟩ := Denominator.stage ap bp cp dp ag bg cg dg cyc hn
      exact ⟨d,pos,le.trans (Denominator.combine u v w z),grid⟩

/-- A common grid bound for a selected equilibrium, with an improved
exponent in the two-player case. -/
theorem selected_denominator (order : ExplicitOrder R) {G : Game R} (hg : small G) :
    ∃ p ∈ G.sequentialValues order, ∃ d : ℕ,
      0 < d ∧ d ≤ 2^(digitBound R (pairs G)) ∧ ∀ i, OnGrid d (weights p i) := by
  obtain ⟨p,hp,H,r,le⟩ := prune order hg
  obtain ⟨d,pos,ub,g⟩ := r.denominator
  have h : digitBound R (pairs H) ≤ digitBound R (pairs G) := by
    unfold digitBound
    split
    · exact le
    · exact Denominator.increasing le
  exact ⟨p,hp,d,pos,ub.trans (Nat.pow_le_pow_right (by norm_num) h),g⟩

/-- In particular the bound applies to any forced law. -/
theorem forced_denominator (order : ExplicitOrder R) {G : Game R} {p : PMF R} (hg : small G)
    (unique : G.sequentialValues order = {p}) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^(digitBound R (pairs G)) ∧ ∀ i, OnGrid d (weights p i) := by
  obtain ⟨q,hq,h⟩ := selected_denominator order hg
  rw [unique,Set.mem_singleton_iff] at hq
  exact hq ▸ h

end KFOL.Rounds.Game.Size
