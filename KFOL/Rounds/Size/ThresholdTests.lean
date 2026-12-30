module

public import KFOL.Rounds.Size.Near
public import KFOL.Rounds.Size.Away
public import KFOL.Rounds.Size.High

/-! # Exact short threshold and membership experiments

The tree is a single occurrence of the unknown game under one simultaneous
pair and public binary decisions. The cost counts all closed branches in
full, including the game offering the interval of high shares.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

private def allowance (K C : ℕ) := 20000+2500*K+64*C+2*K*C

private theorem near_cost (K C h : ℕ) :
    Near.budget K C h + 13*C+2 ≤ allowance K C * (h+1) := by
  unfold Near.budget allowance
  ring_nf
  omega

private theorem away_cost (K C h : ℕ) :
    (3+3*(C*(2*h+2))+K*(1+C*(2*h+2))+C*(h+1)) + 13*C+2 ≤ allowance K C * (h+1) := by
  unfold allowance
  ring_nf
  omega

private theorem single_cost (K C h : ℕ) :
    C*(2*h+2)+6 + 13*C+2 ≤ allowance K C * (h+1) := by
  unfold allowance
  ring_nf
  omega

/-- With slack below half a largest threshold, the exact domination
question has size linear in the base-four length of a common denominator.
The same coefficient works for every observer. -/
theorem short_threshold (order : ExplicitOrder R) (K : 3 ≤ Fintype.card R) :
    ∃ C : ℕ, ∀ (q h : ℕ) (t : R → ℝ) (o : R), 0 < q → q ≤ 4^h →
      (∀ x, OnGrid q (t x)) → (∀ x, 0 ≤ t x) → ∑ x, t x ≤ 1 →
      (∃ x, 2*(1-∑ y, t y) < t x) → Tests order o t (C*(h+1)) := by
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card R)
  obtain ⟨C,supply⟩ := Supply.existence order r
  refine ⟨allowance (Fintype.card R) C,fun q h t o qp bound g nonneg total gap => ?_⟩
  obtain ⟨w,_,max⟩ := Finset.exists_max_image Finset.univ t
    (show (Finset.univ : Finset R).Nonempty from ⟨r,Finset.mem_univ _⟩)
  obtain ⟨z,large⟩ := gap
  have a : Threshold t w := ⟨nonneg,total,fun x => max x (Finset.mem_univ _),
    large.trans_le (max z (Finset.mem_univ _))⟩
  obtain ⟨i,j,iw,jw,ij,second⟩ := Threshold.others K t w
  by_cases high : 1-t w < 3/8
  · by_cases pos : 0 < t i
    · obtain ⟨P⟩ := Near.probe supply a iw jw ij high pos qp bound g
      exact (P.observer supply K o).mono (near_cost _ _ _)
    · have none (x : R) (xw : x ≠ w) : t x = 0 :=
        le_antisymm ((second x xw).trans (le_of_not_gt pos)) (nonneg x)
      obtain ⟨P⟩ := Probe.single supply a iw jw ij high none
        (show Height h (t w) from ⟨q,qp,bound,g w⟩)
      exact (P.observer supply K o).mono (single_cost _ _ _)
  obtain ⟨P⟩ := Away.probe supply a jw iw ij.symm (second j jw) (le_of_not_gt high) qp bound g
  exact (P.observer supply K o).mono (away_cost _ _ _)

/-- Every grid point admits an exact membership test of logarithmic
size, even when forcing that same law would be much more expensive. -/
theorem short_membership (order : ExplicitOrder R) (K : 3 ≤ Fintype.card R) :
    ∃ C : ℕ, ∀ (q h : ℕ) (p : PMF R) (o : R), 0 < q → q ≤ 4^h →
      (∀ x, OnGrid q (weights p x)) →
      ∃ E : Game R → Game R, Experiment E ∧ (∀ x, nodes (E (.leaf x)) ≤ C*(h+1)) ∧
        ∀ G, o ∈ possibleWinners ((E G).sequentialValues order) ↔ p ∈ G.sequentialValues order := by
  obtain ⟨C,build⟩ := short_threshold order K
  refine ⟨C,fun q h p o qp bound g => ?_⟩
  have gap : ∃ x, 2*(1-∑ y, weights p y) < weights p x := by
    rw [Lottery.total]
    by_contra! le
    have zero (x : R) : weights p x = 0 :=
      le_antisymm (by linarith [le x]) ENNReal.toReal_nonneg
    have sum := Lottery.total p
    simp [zero] at sum
  obtain ⟨E,valid,cost,ask⟩ := build q h (weights p) o qp bound g
    (fun _ => ENNReal.toReal_nonneg) (Lottery.total p).le gap
  refine ⟨E,valid,cost,fun G => ?_⟩
  rw [ask]
  constructor
  · rintro ⟨v,hv,pass⟩
    have eq : v = p := by
      apply weights_injective
      funext i
      have upper := Threshold.ceiling pass i
      rw [slack,Lottery.total,sub_self,add_zero] at upper
      exact le_antisymm upper (pass i)
    exact eq ▸ hv
  · exact fun hp => ⟨p,hp,fun _ => le_rfl⟩

end KFOL.Rounds.Game.Size
