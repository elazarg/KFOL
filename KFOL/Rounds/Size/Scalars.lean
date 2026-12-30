module

public import KFOL.Rounds.Size.Digits

/-! # Exact rational shares at logarithmic cost on interior intervals

A final table interpolates between two points on a base-four grid.
The number of preliminary parallel-sum gates depends only on the
distance from the two endpoints.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size.Offers
open Scalar
open GameTheory.Languages.Bridges.FOSGToEFG

private theorem transfer {q D : ℕ} (hq : 0 < q) (bound : 8*q ≤ D) :
    ∃ r : ℝ, (1 < r ∧ r ≤ 9/8) ∧ ∀ x, OnGrid q x → OnGrid D (r*x) := by
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  have le : 8*(q:ℝ) ≤ D := by exact_mod_cast bound
  have dp : (0:ℝ) < D := by linarith
  let m := ⌊(D:ℝ)/q⌋₊ + 1
  let r := (m:ℝ)*q/D
  have lo : (D:ℝ)/q < m := by
    unfold m
    rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hi : (m:ℝ)-1 ≤ D/q := by
    unfold m
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    exact Nat.floor_le (div_nonneg dp.le qp.le)
  have l : 1 < r := (lt_div_iff₀ dp).mpr (by linarith [(div_lt_iff₀ qp).mp lo])
  have u : r ≤ 9/8 := (div_le_iff₀ dp).mpr (by linarith [(le_div_iff₀ qp).mp hi])
  refine ⟨r,⟨l,u⟩,fun x hx => ?_⟩
  obtain ⟨a,ha⟩ := hx.times m
  refine ⟨a,?_⟩
  rw [← ha]
  unfold r
  field_simp

universe u
variable {R : Type u} [Fintype R] [DecidableEq R] {q : ℕ} {x : ℝ}

/-- A rational between 3/8 and 5/8 is the exact value of one more
constant-sum table over the digit games. -/
theorem interpolate (order : ExplicitOrder R) (h : ℕ)
    (hq : 0 < q) (bound : 8*q ≤ 4^h) (grid : OnGrid q x)
    (hx : 3/8 ≤ x ∧ x ≤ 5/8) :
    Offers order (37+248*h) x := by
  obtain ⟨r,⟨lo,hi⟩,send⟩ := transfer hq bound
  let b := 2/3 - r*(2/3-x)
  let d := 1/3 + r*(x-1/3)
  have i : 0 < 2/3-x := by linarith [hx.2]
  have j : 0 < x-1/3 := by linarith [hx.1]
  have rp : 0 < r := by linarith
  have bu : b < 2/3 := sub_lt_self _ (mul_pos rp i)
  have dl : 1/3 < d := lt_add_of_pos_right _ (mul_pos rp j)
  have bl : 1/3 ≤ b := by
    unfold b
    linarith [hx.1,mul_le_mul_of_nonneg_right hi i.le]
  have du : d ≤ 2/3 := by
    unfold d
    linarith [hx.2,mul_le_mul_of_nonneg_right hi j.le]
  have bd : b < d := by unfold b d; linarith
  have x3 : OnGrid q (3*x) := by simpa using grid.times 3
  have two (n : ℕ) : OnGrid n 2 := by simpa using OnGrid.natural n 2
  have bg : OnGrid (4^h) (3*b) := by
    rw [show 3*b = 2 - r*(2-3*x) by unfold b; ring]
    exact (two _).sub (send _ ((two _).sub x3))
  have dg : OnGrid (4^h) (3*d) := by
    rw [show 3*d = 1 + r*(3*x-1) by unfold d; ring]
    exact (OnGrid.one _).add (send _ (x3.sub (OnGrid.one _)))
  have B := digits order h ⟨bl,bu.le⟩ bg
  have D := digits order h ⟨dl.le,du⟩ dg
  exact (matrix (two_thirds order) B (third order) D (by norm_num) bd bu dl
    (by constructor <;> linarith [hx.1,hx.2]) (by unfold b d; ring)).mono (by omega)

private theorem inner {n : ℕ} (hq : 0 < q) (grid : OnGrid q x)
    (hx : 1/((n:ℝ)+1+8/3) ≤ x) (small : x < 3/8) :
    ∃ (r : ℕ) (z : ℝ), 0 < r ∧ r ≤ q ∧ OnGrid r z ∧
      (1/((n:ℝ)+8/3) ≤ z ∧ z ≤ 1 - 1/((n:ℝ)+8/3)) ∧ parallel z 1 = x := by
  have d : 0 < 1-x := by linarith
  have p : 0 < x := lt_of_lt_of_le (by positivity) hx
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨r,hr⟩ := grid.flip.nat d.le
  have rp : (0:ℝ) < r := hr ▸ mul_pos qp d
  have rq : (r:ℝ) ≤ q := by linarith [mul_pos qp p]
  let z := x/(1-x)
  refine ⟨r,z,by exact_mod_cast rp,by exact_mod_cast rq,grid.ratio d hr,⟨?_,?_⟩,?_⟩
  · have hn : 0 < (n:ℝ)+1+8/3 := by positivity
    apply (div_le_div_iff₀ (by positivity : 0 < (n:ℝ)+8/3) d).mpr
    linarith [(div_le_iff₀ hn).mp hx]
  · have l : 1/((n:ℝ)+8/3) ≤ 3/8 := by
      rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)+8/3)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have u : z ≤ 3/5 := (div_le_iff₀ d).mpr (by linarith)
    linarith
  · have zp : 0 < z := div_pos p d
    apply (div_eq_iff (by linarith : z+1 ≠ 0)).mpr
    have e : z*(1-x) = x := div_mul_cancel₀ _ d.ne'
    linarith

/-- Exact synthesis on the grid of denominator q. The parameter h bounds
the base-four length of q and n controls the distance from the endpoints. -/
theorem rational (order : ExplicitOrder R) (h n : ℕ)
    (hq : 0 < q) (bound : q ≤ 4^h) (grid : OnGrid q x)
    (hx : 1/((n:ℝ)+8/3) ≤ x ∧ x ≤ 1 - 1/((n:ℝ)+8/3)) :
    Offers order (533+248*h+4*n) x := by
  have center {r : ℕ} {y : ℝ} (hr : 0 < r) (le : r ≤ 4^h)
      (g : OnGrid r y) (hy : 3/8 ≤ y ∧ y ≤ 5/8) :
      Offers order (533+248*h) y := by
    have e : 8*r ≤ 4^(h+2) := by rw [pow_add]; norm_num; omega
    exact (interpolate order (h+2) hr e g hy).mono (by omega)
  induction n generalizing q x with
  | zero =>
    exact center hq bound grid (by norm_num at hx; exact hx)
  | succ n ih =>
    rw [Nat.cast_succ] at hx
    have left {t : ℝ} (g : OnGrid q t) (lo : 1/((n:ℝ)+1+8/3) ≤ t) (hi : t < 3/8) :
        Offers order (533+248*h+4*(n+1)) t := by
      obtain ⟨r,z,rp,rq,gz,hz,eq⟩ := inner hq g lo hi
      rw [← eq]
      exact (ih rp (rq.trans bound) gz hz).step.mono (by omega)
    by_cases low : x < 3/8
    · exact left grid hx.1 low
    by_cases high : 5/8 < x
    · simpa using (left grid.flip (by linarith [hx.2]) (by linarith)).flip
    exact (center hq bound grid ⟨le_of_not_gt low,le_of_not_gt high⟩).mono (by omega)

end KFOL.Rounds.Game.Size.Offers
