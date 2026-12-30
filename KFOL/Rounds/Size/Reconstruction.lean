module

public import KFOL.Rounds.Size.ThresholdTests
public import KFOL.Rounds.Size.Radius

/-! # Nonadaptive reconstruction by a fixed list of short questions

Rounding supplies a cell floor with denominator D. The exact threshold
tests require no additional reserved unit. Use the equal-slack center
of each affirmative cell.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

namespace Allocation
universe u
variable {R : Type u} [Fintype R] [DecidableEq R] {n D : ℕ}

def floor (s : Sym R n) (D : ℕ) (i : R) := (Precision.units s i : ℝ)/D

def error (K D : ℕ) := ((K:ℝ)-1)^2 / ((K:ℝ)*D)

omit [Fintype R] in
theorem grid (s : Sym R n) (pos : 0 < D) (i : R) : OnGrid D (floor s D i) := by
  refine ⟨(Precision.units s i : ℤ),?_⟩
  rw [floor,mul_div_cancel₀ _ (by positivity),Int.cast_natCast]

theorem total (s : Sym R n) (pos : 0 < D) (hd : n + Fintype.card R = D+1) :
    slack (floor s D) = ((Fintype.card R:ℝ)-1)/D := by
  have eq : (n:ℝ) + Fintype.card R = (D:ℝ)+1 := by exact_mod_cast hd
  unfold slack floor
  rw [← Finset.sum_div,← Nat.cast_sum,Precision.total]
  field_simp
  linarith

theorem gap (s : Sym R n) (K : 3 ≤ Fintype.card R) (hd : n + Fintype.card R = D+1)
    (big : 2*(Fintype.card R-1)*Fintype.card R < n) :
    ∃ i, 2*slack (floor s D) < floor s D i := by
  have pos : 0 < D := by omega
  have many : ∃ i, 2*(Fintype.card R-1) < Precision.units s i := by
    by_contra! le
    have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i)
    rw [Precision.total,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm] at b
    exact big.not_ge b
  obtain ⟨i,hi⟩ := many
  refine ⟨i,?_⟩
  rw [total s pos hd,floor,← mul_div_assoc]
  apply (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < D)).mpr
  have e : (2:ℝ)*((Fintype.card R-1:ℕ):ℝ) < Precision.units s i := by exact_mod_cast hi
  rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card R),Nat.cast_one] at e
  exact e

theorem exact_radius (s : Sym R n) (K : 3 ≤ Fintype.card R)
    (hd : n + Fintype.card R = D+1) :
    radius (floor s D) = error (Fintype.card R) D := by
  have kp : 0 < Fintype.card R := by omega
  have pos : 0 < D := by omega
  rw [radius,total s pos hd,error]
  field_simp

end Allocation

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

/-- One nonadaptive experiment for each multiset of n players. The total
variation Hausdorff error is (K−1)²/(KD), where n = D+1−K and K ≥ 3. -/
theorem reconstruct (order : ExplicitOrder R) (K : 3 ≤ Fintype.card R) :
    ∃ C : ℕ, ∀ (n D h : ℕ) (o : R), n + Fintype.card R = D+1 →
      2*(Fintype.card R-1)*Fintype.card R < n → D ≤ 4^h →
      ∃ (E : Sym R n → Game R → Game R) (q : Sym R n → PMF R),
        (∀ s, Experiment (E s)) ∧
        (∀ s x, nodes (E s (.leaf x)) ≤ C*(h+1)) ∧
        (∀ s i, weights (q s) i =
          Allocation.floor s D i + slack (Allocation.floor s D) / Fintype.card R) ∧
        ∀ G : Game R, Precision.Tracks (Allocation.error (Fintype.card R) D)
          (G.sequentialValues order) (q '' {s | Precision.yes order o (E s) G}) := by
  obtain ⟨C,build⟩ := short_threshold order K
  refine ⟨C,fun n D h o hd big bound => ?_⟩
  let _ : Nonempty R := ⟨o⟩
  have pos : 0 < D := by omega
  have nonneg (s : Sym R n) (i : R) : 0 ≤ Allocation.floor s D i := by
    unfold Allocation.floor; positivity
  have total (s : Sym R n) : ∑ i, Allocation.floor s D i ≤ 1 := by
    have kp : (1:ℝ) ≤ Fintype.card R := by exact_mod_cast (show 1 ≤ Fintype.card R by omega)
    apply sub_nonneg.mp
    change 0 ≤ slack (Allocation.floor s D)
    rw [Allocation.total s pos hd]
    exact div_nonneg (sub_nonneg.mpr kp) (Nat.cast_nonneg _)
  have ask (s : Sym R n) : Tests order o (Allocation.floor s D) (C*(h+1)) :=
    build D h _ o pos bound (Allocation.grid s pos) (nonneg s) (total s) (Allocation.gap s K hd big)
  unfold Tests at ask
  choose E he cost test using ask
  choose q hq close using fun s => center (nonneg s) (total s)
  refine ⟨E,q,he,cost,hq,fun G => ⟨?_,?_⟩⟩
  · intro p hp
    obtain ⟨s,pass⟩ := Precision.round_down p n D hd pos ⟨o⟩
    refine ⟨_,⟨s,(test s G).mpr ⟨p,hp,pass⟩,rfl⟩,?_⟩
    rw [← Allocation.exact_radius s K hd]
    exact close s p pass
  · rintro _ ⟨s,yes,rfl⟩
    obtain ⟨p,hp,pass⟩ := (test s G).mp yes
    rw [← Allocation.exact_radius s K hd]
    exact ⟨p,hp,close s p pass⟩

end KFOL.Rounds.Game.Size
