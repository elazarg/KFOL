module

public import KFOL.Rounds.Size.Mixing

/-! # The loss bound under indifference

Against a mixed opponent, charge the two losing cells in opposite
corners. The two lower bounds add because the probabilities of the
opponent's actions sum to one.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open PairGate

def Separated (n : ℕ) (x : ℝ) : Prop := x = 1 ∨ 1 ≤ (n+1:ℝ)*(1-x)

namespace Separated
variable {n m k : ℕ} {a b c d x y : ℝ}

theorem mono (h : Separated n x) (le : n ≤ m) : Separated m x := by
  rcases h with e | h
  · exact .inl e
  have s : 0 ≤ 1-x := by
    by_contra! bad
    have := mul_neg_of_pos_of_neg (by positivity : 0 < (n:ℝ)+1) bad
    linarith
  exact .inr (h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right le 1) s))

private theorem part (ha : Separated m a) (al : a < 1) (bu : b ≤ 1)
    (xl : 0 ≤ x) (xu : x ≤ 1) : x ≤ ((m:ℝ)+1)*(1-avg x a b) := by
  have h := ha.resolve_left al.ne
  have le : x*(1-a) ≤ 1-avg x a b := by
    unfold avg
    linarith [mul_le_mul_of_nonneg_left bu (sub_nonneg.mpr xu)]
  have h1 := mul_le_mul_of_nonneg_left h xl
  have h2 := mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ m+1)
  linarith

private theorem opposite (ha : Separated m a) (hd : Separated n d)
    (al : a < 1) (dl : d < 1) (bu : b ≤ 1) (cu : c ≤ 1)
    (xl : 0 ≤ x) (xu : x ≤ 1) (tie : avg x a b = avg x c d) :
    Separated (m+n+1) (avg x a b) := by
  have first := part ha al bu xl xu
  have last := part hd dl cu (sub_nonneg.mpr xu) (sub_le_self _ xl)
  rw [show avg (1-x) d c = avg x c d by unfold avg; ring,← tie] at last
  right
  push_cast
  linarith

/-- Either diagonal supplies one losing cell for each opponent action. -/
theorem active {s t : ℕ} (ha : Separated m a) (hb : Separated n b)
    (hc : Separated s c) (hd : Separated t d)
    (au : a ≤ 1) (bu : b ≤ 1) (cu : c ≤ 1) (du : d ≤ 1)
    (loss : (a < 1 ∧ d < 1) ∨ (c < 1 ∧ b < 1))
    (xl : 0 ≤ x) (xu : x ≤ 1) (tie : avg x a b = avg x c d)
    (total : 1+m+n+s+t ≤ k) :
    Separated k (eval y x a c b d) := by
  unfold eval
  rw [← tie,show avg y (avg x a b) (avg x a b) = avg x a b by unfold avg; ring]
  rcases loss with ⟨al,dl⟩ | ⟨cl,bl⟩
  · exact (opposite ha hd al dl bu cu xl xu tie).mono (by omega)
  · rw [tie]
    exact (opposite hc hb cl bl du au xl xu tie.symm).mono (by omega)

private theorem average {K : ℝ} (ha : 1 ≤ K*(1-a)) (hb : 1 ≤ K*(1-b))
    (xl : 0 ≤ x) (xu : x ≤ 1) : 1 ≤ K*(1-avg x a b) := by
  unfold avg
  linarith [mul_le_mul_of_nonneg_left ha xl,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr xu)]

theorem passive {s t : ℕ} (ha : Separated m a) (hb : Separated n b)
    (hc : Separated s c) (hd : Separated t d)
    (al : a < 1) (bl : b < 1) (cl : c < 1) (dl : d < 1)
    (xl : 0 ≤ x) (xu : x ≤ 1) (yl : 0 ≤ y) (yu : y ≤ 1)
    (total : 1+m+n+s+t ≤ k) :
    Separated k (eval x y a b c d) := by
  have u := (ha.mono (m := k) (by omega)).resolve_left al.ne
  have v := (hb.mono (m := k) (by omega)).resolve_left bl.ne
  have w := (hc.mono (m := k) (by omega)).resolve_left cl.ne
  have z := (hd.mono (m := k) (by omega)).resolve_left dl.ne
  exact .inr (average (average u w yl yu) (average v z yl yu) xl xu)

end Separated
end KFOL.Rounds.Game.Size
