module

public import KFOL.Rounds.Size.FibonacciArithmetic
public import KFOL.Rounds.Size.Reduced

/-! # One additional pair implements the Fibonacci update

In payoff order i,j use the old game once in cell 00, pay j in the
two off-diagonal cells and i in cell 11. A third player is passive.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size.Fibonacci
open GameTheory GameTheory.Math.Probability PairGate Scalar

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]
variable {i j : R} {G : Game R} {p : PMF R} {a b : ℝ}

theorem active (ij : i ≠ j) (hg : Reduced G p)
    (hi : weights p i = a) (hj : weights p j = b) (ap : 0 < a) (bu : b < 1) :
    ∃ H v, Reduced H v ∧ pairs H = pairs G + 1 ∧
      weights v i = x a ∧ weights v j = y b ∧
      ∀ k, k ≠ i → k ≠ j → weights p k = 0 → weights v k = 0 := by
  have uu : weights (PMF.pure i) i = 1 := by simp [weights]
  have uv : weights (PMF.pure i) j = 0 := by simp [weights,ij.symm]
  have vv : weights (PMF.pure j) j = 1 := by simp [weights]
  have vu : weights (PMF.pure j) i = 0 := by simp [weights,ij]
  have cyc : Alternates i j p (PMF.pure j) (PMF.pure j) (PMF.pure i) := by
    left
    unfold Cycle
    rw [hi,hj,vu,uu,vv,uv]
    exact ⟨ap,zero_lt_one,bu,zero_lt_one⟩
  obtain ⟨μ,hn⟩ := Observed.stage_exists_nash (binarySizes i j)
    (table i j ij p (PMF.pure j) (PMF.pure j) (PMF.pure i))
  change Profile2 i j at μ
  obtain ⟨r,s⟩ := cyc.rates hn
  rw [hj,uv,vv,show (0:ℝ)-1 = -1 by ring,
    show b+0-1-1 = -(2-b) by ring,neg_div_neg_eq] at r
  rw [hi,vu,uu,sub_zero,sub_zero,sub_zero,add_comm] at s
  refine ⟨_,_,.node ij hg (.leaf j) (.leaf j) (.leaf i) cyc μ hn,?_,?_,?_,?_⟩
  · rw [pairs_gate ij,pairs_leaf,pairs_leaf]
    omega
  · rw [coordinate,r,s,hi,vu,uu]
    have t : 0 < 2-b := by linarith
    unfold x eval avg
    field_simp
    ring
  · rw [coordinate,r,s,hj,vv,uv]
    have t : 0 < 2-b := by linarith
    unfold y eval avg
    field_simp
    ring
  · intro k ki kj pk
    rw [coordinate,pk,show weights (PMF.pure i) k = 0 by simp [weights,ki],
      show weights (PMF.pure j) k = 0 by simp [weights,kj]]
    simp [eval,avg]

/-- Reversing the two labels after each update gives the ratios
of consecutive Fibonacci numbers. -/
theorem binary (ij : i ≠ j) (n : ℕ) :
    ∃ G p, Reduced G p ∧ pairs G = n ∧
      (Nat.fib (n+2):ℝ)*weights p i = Nat.fib (n+1) ∧ weights p j = 1 - weights p i := by
  induction n generalizing i j with
  | zero =>
    refine ⟨_,_,.leaf i,rfl,?_,?_⟩ <;> simp [weights,ij.symm]
  | succ n ih =>
    obtain ⟨G,p,hg,pc,old,rest⟩ := ih ij.symm
    have l : (0:ℝ) < Nat.fib (n+1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
    have u : (0:ℝ) < Nat.fib (n+2) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
    have jp : 0 < weights p j := pos_of_mul_pos_right (old.symm ▸ l) u.le
    obtain ⟨H,v,hh,count,hj,hi,_⟩ := active ij.symm hg rfl rest jp (by linarith)
    rw [y,show 2-(1-weights p j) = 1+weights p j by ring] at hi
    refine ⟨H,v,hh,by omega,?_,?_⟩
    · rw [hi,← mul_div_assoc,div_eq_iff (by positivity),Nat.fib_add_two (n:=n+1),Nat.cast_add]
      linarith
    · rw [hi,hj,x]
      field_simp
      ring

end KFOL.Rounds.Game.Size.Fibonacci
