module

public import KFOL.Rounds.Size.FibonacciGate
public import KFOL.Rounds.Size.Lottery

/-! # Fibonacci lower bounds for the digits of a forced lottery

The same one-pair update behaves differently under a cyclic permutation
of three labels and under a transposition of two. In the former case
the reduced denominator grows at least as 2^Fₙ. In the latter it is
Fₙ₊₂. Both constructions have exactly 4n+1 tree nodes.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]
variable {i j w : R}

namespace Fibonacci

theorem ternary (ij : i ≠ j) (iw : i ≠ w) (jw : j ≠ w) (n : ℕ) :
    ∃ G p P Q, Reduced G p ∧ pairs G = n+1 ∧
      (∀ k, k ≠ i → k ≠ j → k ≠ w → weights p k = 0) ∧
      State (weights p i) (weights p j) P Q ∧
      2^Nat.fib (n+1) ≤ P ∧ 2^Nat.fib n ≤ Q ∧
      1/8 ≤ weights p i ∧ (0 < n → 1/9 ≤ weights p j) ∧ 1/2 ≤ weights p w := by
  induction n generalizing i j w with
  | zero =>
    have a : weights (PMF.pure i) i = 1 := by simp [weights]
    have b : weights (PMF.pure i) w = 0 := by simp [weights,iw.symm]
    obtain ⟨G,p,h,c,hi,hw,f⟩ := active iw (.leaf i) a b zero_lt_one zero_lt_one
    have hj := f j ij.symm jw (by simp [weights,ij.symm])
    have hi' : weights p i = 1/2 := by rw [hi]; norm_num [x]
    have hw' : weights p w = 1/2 := by rw [hw]; norm_num [y]
    refine ⟨G,p,2,1,h,c,fun k ki _ kw => f k ki kw (by simp [weights,ki]),?_,?_,?_,?_,?_,?_⟩
    · rw [hi',hj]; exact seed
    all_goals norm_num [hi',hw']
  | succ n ih =>
    obtain ⟨G,p,P,Q,hg,ng,f,st,L,M,a,_,c⟩ := ih jw ij.symm iw.symm
    have tot := Lottery.triple_sum p jw ij.symm iw.symm f
    have b := st.lowest.2.nonneg
    obtain ⟨az,bx,cy⟩ := interior a b (by linarith)
    obtain ⟨P',Q',st',pl,ql⟩ := st.step (by linarith) (by linarith)
    obtain ⟨H,v,hh,nh,hj,hw,u⟩ := active jw hg rfl rfl (by linarith) (by linarith)
    have off (k : R) (ki : k ≠ i) (kj : k ≠ j) (kw : k ≠ w) :=
      u k kj kw (f k kj kw ki)
    have hi : weights v i = z (weights p j) (weights p w) := by
      unfold z
      linarith [Lottery.triple_sum v ij iw jw off]
    refine ⟨H,v,P',Q',hh,by omega,off,?_,?_,L.trans ql,?_,?_,?_⟩
    · rw [hi,hj]; exact st'
    · apply le_trans _ pl
      rw [Nat.fib_add_two (n:=n),pow_add,mul_comm P]
      exact Nat.mul_le_mul M L
    · rwa [hi]
    · intro _; rwa [hj]
    · rwa [hw]

private theorem doubling (n : ℕ) : 2^n ≤ Nat.fib (2*n+2) := by
  induction n with
  | zero => norm_num
  | succ n h =>
    rw [show 2*(n+1)+2 = (2*n+2)+2 by omega,Nat.fib_add_two (n:=2*n+2),pow_succ]
    have le := Nat.fib_le_fib_succ (n:=2*n+2)
    omega

theorem linear (n : ℕ) : 2^(n/2) ≤ Nat.fib (n+2) :=
  (doubling _).trans (Nat.fib_mono (by omega))

end Fibonacci

/-- With three labels, the bit length of a reduced denominator can
itself be Fibonacci in the number of pairs. All three winning chances
are bounded below uniformly from the second pair onwards. -/
theorem three_digit_lower (ij : i ≠ j) (iw : i ≠ w) (jw : j ≠ w) (n : ℕ) (np : 0 < n) :
    ∃ G : Game R, ∃ p D, small G ∧ pairs G = n ∧ nodes G = 4*n+1 ∧
      (∀ order : ExplicitOrder R, G.sequentialValues order = {p}) ∧
      Lowest (weights p i) D ∧ 2^Nat.fib n ≤ D ∧
      (2 ≤ n → 1/9 ≤ weights p i ∧ 1/9 ≤ weights p j ∧ 1/9 ≤ weights p w) ∧
      ∀ k, k ≠ i → k ≠ j → k ≠ w → weights p k = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero np.ne'
  obtain ⟨G,p,P,_,hg,ng,f,st,L,_,a,b,c⟩ := Fibonacci.ternary ij iw jw m
  exact ⟨G,p,P,hg.compact,ng,by rw [hg.size,ng],hg.unique,st.lowest.1,L,
    fun h => ⟨by linarith,b (by omega),by linarith⟩,f⟩

/-- Two labels suffice for a denominator of linear bit length. -/
theorem two_digit_lower (ij : i ≠ j) (n : ℕ) :
    ∃ G : Game R, ∃ p, small G ∧ pairs G = n ∧ nodes G = 4*n+1 ∧
      (∀ order : ExplicitOrder R, G.sequentialValues order = {p}) ∧
      Lowest (weights p i) (Nat.fib (n+2)) ∧ 2^(n/2) ≤ Nat.fib (n+2) := by
  obtain ⟨G,p,hg,ng,eq,_⟩ := Fibonacci.binary ij n
  exact ⟨G,p,hg.compact,ng,by rw [hg.size,ng],hg.unique,
    ⟨Nat.fib_pos.mpr (by omega),_,Nat.fib_coprime_fib_succ (n+1),eq⟩,Fibonacci.linear n⟩

end KFOL.Rounds.Game.Size
