module

public import KFOL.Rounds.Size.Selection
public import KFOL.Rounds.Size.Loss
public import KFOL.Rounds.Size.Squeeze
public import KFOL.Rounds.Scalar.Reciprocal

/-! # The exact cost of forcing a near-certain win

Some equilibrium either gives the designated player the whole prize or
makes her lose with probability at least 1/(n+1). Here n is the number
of simultaneous nodes in the full tree. Public decisions cost nothing.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability PairGate Scalar
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

private theorem below_one {p q : PMF R} {a w : R} (wa : w ≠ a)
    (h : weights q a < weights p a) : weights p w < 1 := by
  have pos : 0 ≤ weights q a := ENNReal.toReal_nonneg
  linarith [Squeezed.sum_le wa p]

theorem Reduced.separated {G : Game R} {p : PMF R} (h : Reduced G p) (w : R) :
    Separated (pairs G) (weights p w) := by
  induction h with
  | leaf x =>
    by_cases e : w = x
    · left; simp [weights,e]
    · right; simp [weights,e]
  | @node i j G L T B q l r b ij _ _ _ _ cyc μ hn g' l' t' b' =>
    rw [pairs_gate ij,coordinate]
    obtain ⟨row,col⟩ := best_responses hn
    obtain ⟨e,f⟩ := cyc.indifferent row col
    have up (p : PMF R) (a : R) : weights p a ≤ 1 := pmf_toReal_apply_le_one _ _
    by_cases wi : w = i
    · subst w
      apply Separated.active g' t' l' b' (up _ _) (up _ _) (up _ _) (up _ _)
        _ col.lo col.hi e (by omega)
      rcases cyc with ⟨a,c,_,_⟩ | ⟨a,c,_,_⟩
      · exact .inr ⟨a.trans_le (up _ _),c.trans_le (up _ _)⟩
      · exact .inl ⟨c.trans_le (up _ _),a.trans_le (up _ _)⟩
    by_cases wj : w = j
    · subst w
      rw [eval_swap]
      apply Separated.active g' l' t' b' (up _ _) (up _ _) (up _ _) (up _ _)
        _ row.lo row.hi f le_rfl
      rcases cyc with ⟨_,_,a,c⟩ | ⟨_,_,a,c⟩
      · exact .inl ⟨a.trans_le (up _ _),c.trans_le (up _ _)⟩
      · exact .inr ⟨a.trans_le (up _ _),c.trans_le (up _ _)⟩
    rcases cyc with ⟨a,c,d,e⟩ | ⟨a,c,d,e⟩
    · exact Separated.passive g' l' t' b' (below_one wi a) (below_one wj e) (below_one wj d)
        (below_one wi c) row.lo row.hi col.lo col.hi le_rfl
    · exact Separated.passive g' l' t' b' (below_one wj d) (below_one wi c) (below_one wi a)
        (below_one wj e) row.lo row.hi col.lo col.hi le_rfl

/-- One selected law satisfies the gap for every player at once. -/
theorem select (order : ExplicitOrder R) {G : Game R} (hg : small G) :
    ∃ p ∈ G.sequentialValues order, ∀ w,
      weights p w = 1 ∨ 1/((pairs G:ℝ)+1) ≤ 1-weights p w := by
  obtain ⟨p,hp,H,h,cost⟩ := prune order hg
  refine ⟨p,hp,fun w => ?_⟩
  rcases (h.separated w).mono cost with e | e
  · exact .inl e
  · right
    rw [div_le_iff₀ (by positivity : 0 < (pairs G:ℝ)+1),mul_comm]
    exact e

theorem pairs_reciprocal {i w : R} (iw : i ≠ w) (n : ℕ) :
    pairs (reciprocal i w n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pairs (gate i w (reciprocal i w n) (.leaf w) (.leaf w) (.leaf i)) = _
    rw [pairs_gate iw,ih,pairs_leaf,pairs_leaf]
    omega

/-- Public choices are free, extra active roles are allowed across
different pairs, and only the designated player's share must be unique. -/
theorem vertex_cost (order : ExplicitOrder R) {i w : R} (iw : i ≠ w) (n : ℕ) :
    IsLeast {m : ℕ | ∃ G : Game R, small G ∧ pairs G = m ∧
      ∀ p ∈ G.sequentialValues order, weights p w = 1-1/((n:ℝ)+1)} n := by
  constructor
  · refine ⟨reciprocal i w n,small_of_pair (usesOnly_reciprocal i w n)
      (booleanMenus_reciprocal i w n),pairs_reciprocal iw n,?_⟩
    intro p hp
    rw [sequentialValues_reciprocal i w iw,Set.mem_singleton_iff] at hp
    subst p
    rw [weights,reciprocalDistribution,distribution_b i w iw]
  · rintro _ ⟨G,hg,rfl,force⟩
    obtain ⟨p,hp,all⟩ := select order hg
    have h := all w
    rw [force p hp] at h
    rcases h with e | e
    · have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
      linarith
    rw [sub_sub_cancel,div_le_div_iff₀ (by positivity : 0 < (pairs G:ℝ)+1)
      (by positivity : 0 < (n:ℝ)+1)] at e
    exact_mod_cast (show (n:ℝ) ≤ pairs G by linarith)

/-- A forced law survives pruning unchanged. The reduced witness has at
most four nodes per original simultaneous decision plus one leaf. -/
theorem prune_forced (order : ExplicitOrder R) {G : Game R} {p : PMF R} (hg : small G)
    (unique : G.sequentialValues order = {p}) :
    ∃ H : Game R, small H ∧ nodes H ≤ 4*pairs G+1 ∧
      ∀ ord : ExplicitOrder R, H.sequentialValues ord = {p} := by
  obtain ⟨q,hq,H,h,le⟩ := prune order hg
  rw [unique,Set.mem_singleton_iff] at hq
  subst q
  exact ⟨H,h.compact,by rw [h.size]; omega,h.unique⟩

end KFOL.Rounds.Game.Size
