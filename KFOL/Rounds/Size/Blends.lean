module

public import KFOL.Rounds.Size.Tiny

/-! # Exact lotteries with a uniform budget per base-four digit -/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

/-- A singleton sequential winner law with prescribed real coordinates. -/
def Forces (order : ExplicitOrder R) (cost : ℕ) (p : R → ℝ) : Prop :=
  ∃ L : Lottery order cost, ∀ i, weights L.law i = p i

/-- Exact realization with cost linear in the base-four length of any
common denominator. The constant is independent of the denominator. -/
def Short (order : ExplicitOrder R) (C : ℕ) (p : R → ℝ) : Prop :=
  ∀ q h : ℕ, 0 < q → q ≤ 4^h → (∀ i, OnGrid q (p i)) → Forces order (C*(h+1)) p

variable {order : ExplicitOrder R} {C D : ℕ} {p q : R → ℝ}

theorem Forces.mono (s : Forces order C p) (le : C ≤ D) : Forces order D p := by
  obtain ⟨L,e⟩ := s
  exact ⟨L.grow le,e⟩

theorem Short.mono (s : Short order C p) (le : C ≤ D) : Short order D p :=
  fun q h qp bound g => (s q h qp bound g).mono (Nat.mul_le_mul_right _ le)

theorem Forces.mean (s : Forces order C p) (t : Forces order D q) :
    Forces order (1+2*C+2*D) (fun i => (p i + q i)/2) := by
  obtain ⟨L,el⟩ := s
  obtain ⟨M,em⟩ := t
  obtain ⟨N,e⟩ := Lottery.mean L M
  exact ⟨N,fun i => by rw [e,el,em]⟩

namespace Short

def budget (C D : ℕ) : ℕ → ℕ
  | 0 => C
  | n+1 => 1+2*budget C D n+2*D

def blend (p q : R → ℝ) (n : ℕ) (i : R) :=
  (1/2:ℝ)^n * p i + (1-(1/2:ℝ)^n) * q i

theorem dyadic {h : ℕ} (s : Forces order (C*(h+1)) p) (t : Forces order (D*(h+1)) q)
    (n : ℕ) : Forces order (budget C D n * (h+1)) (blend p q n) := by
  induction n with
  | zero =>
    have eq : blend p q 0 = p := by funext i; simp [blend]
    rw [eq,budget]
    exact s
  | succ n ih =>
    have eq : blend p q (n+1) = fun i => (blend p q n i + q i)/2 := by
      funext i
      unfold blend
      rw [pow_succ]
      ring
    rw [eq,budget]
    exact (ih.mean t).mono (by rw [add_mul,add_mul,one_mul,mul_assoc,mul_assoc]; omega)

variable {a b z : R}

theorem binary (order : ExplicitOrder R) (n : ℕ) (ab : a ≠ b)
    (lo : 1/((n:ℝ)+8/3) ≤ p a) (hi : 1/((n:ℝ)+8/3) ≤ p b)
    (sum : p a + p b = 1) (other : ∀ i, i ≠ a → i ≠ b → p i = 0) :
    Short order (533+4*n) p := by
  intro r h rp bound g
  have t := Offers.rational order h n rp bound (g a) ⟨lo,by linarith⟩
  obtain ⟨L,pa,pb,away⟩ := Lottery.binary t ab
  refine ⟨L.grow (by rw [add_mul]; nlinarith),fun i => ?_⟩
  change weights L.law i = p i
  by_cases ia : i = a
  · subst i; exact pa
  by_cases ib : i = b
  · subst i; linarith
  rw [other i ia ib,away i ia ib]

def piece (a b z : R) (u : ℝ) (i : R) : ℝ :=
  if i = a then 1/2 else if i = b then 1/2-u else if i = z then u else 0

omit [Fintype R] in
private theorem piece_grid {r : ℕ} {u : ℝ} (g : OnGrid r u) (i : R) :
    OnGrid (2*r) (piece a b z u i) := by
  have half : OnGrid (2*r) (1/2) := by
    simpa using (OnGrid.one r).divide 2 (by norm_num)
  unfold piece
  split
  · exact half
  split
  · exact half.sub (g.scale 2)
  split
  · exact g.scale 2
  · exact OnGrid.zero _

private theorem realize_piece (order : ExplicitOrder R) (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z)
    {r h : ℕ} (rp : 0 < r) (bound : r ≤ 4^h) {u : ℝ} (g : OnGrid r u)
    (hu : 0 ≤ u ∧ u ≤ 1/4) :
    Forces order (1577*(h+1)) (piece a b z u) := by
  obtain ⟨L,law⟩ := Tiny.low order ab az bz h rp bound g hu
  refine ⟨L.grow (by omega),fun i => ?_⟩
  change weights L.law i = _
  unfold piece
  split
  · subst i; exact law.first
  split
  · subst i; exact law.second
  split
  · subst i; exact law.third
  exact law.other i (by assumption) (by assumption) (by assumption)

/-- Remove one small coordinate by a fixed dyadic average. Normalizing the
remaining shares increases the common denominator by a bounded factor. -/
theorem peel (m : ℕ) {d : ℝ} (hd : d < 1) (dy : d = (1/2)^m)
    (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z)
    (hu : 0 ≤ p z/d ∧ p z/d ≤ 1/4)
    (eq : p = blend (piece a b z (p z/d)) q m) (s : Short order C q) :
    Short order (budget 1577 (C*(m+2)) m) p := by
  intro r h rp bound g
  have dp : 0 < d := by rw [dy]; positivity
  have den : 0 < 1-d := by linarith
  let u := p z/d
  let t := piece a b z u
  have ug : OnGrid r u := by
    have e : u = ((2^m:ℕ):ℝ)*p z := by
      unfold u
      rw [dy]
      simp [div_eq_mul_inv,inv_pow,mul_comm]
    rw [e]
    exact (g z).times _
  have tg (i : R) : OnGrid (2*r) (t i) := piece_grid ug i
  have dg : OnGrid (2^m) d := by
    refine ⟨1,?_⟩
    rw [dy,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
    norm_num
  let N := 2^m*(2*r)
  have gp : 0 < N := by unfold N; positivity
  have big : N ≤ 4^(h+m+1) := by
    have e : 2^m ≤ (4:ℕ)^m := Nat.pow_le_pow_left (by omega) _
    rw [pow_succ,pow_add]
    unfold N
    apply (Nat.mul_le_mul e (Nat.mul_le_mul_left 2 bound)).trans
    linarith [Nat.zero_le (4^h*4^m)]
  have gridD : OnGrid N (1-d) := by
    unfold N
    rw [mul_comm]
    exact dg.flip.scale _
  obtain ⟨k,hk⟩ := gridD.nat den.le
  have np : (0:ℝ) < N := by exact_mod_cast gp
  have kp : (0:ℝ) < k := hk ▸ mul_pos np den
  have kle : (k:ℝ) ≤ N := by linarith [mul_pos np dp]
  have kg (i : R) : OnGrid k (q i) := by
    have e : q i = (p i - d * t i)/(1-d) := by
      apply (eq_div_iff den.ne').mpr
      have v : p i = d*t i + (1-d)*q i := by
        have e' := congrFun eq i
        unfold blend at e'
        rw [← dy] at e'
        exact e'
      linarith
    rw [e]
    exact (((g i).scale 2).scale (2^m) |>.sub (dg.mul (tg i))).ratio den hk
  have qlaw : Forces order (C*(m+2)*(h+1)) q := by
    apply (s k (h+m+1) (by exact_mod_cast kp) (le_trans (by exact_mod_cast kle) big) kg).mono
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    nlinarith
  rw [eq]
  exact dyadic (realize_piece order ab az bz rp bound ug hu) qlaw m

end Short
end KFOL.Rounds.Game.Size
