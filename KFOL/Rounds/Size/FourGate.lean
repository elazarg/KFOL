module

public import KFOL.Rounds.Size.FourLaw
public import KFOL.Rounds.Size.Reduced

/-! # Repeated squaring by alternating two disjoint pairs -/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size.Four
open GameTheory GameTheory.Math.Probability PairGate Scalar

private theorem formula {P A B : ℝ} (pp : 0 < P) (ap : 0 < A) (bu : B < P) :
    let x := 1/(2-B/P)
    let y := 1/(1+A/P)
    let d := (P+A)*(2*P-B)
    d*eval x y (A/P) 0 0 1 = A*(2*P-B) ∧
    d*eval x y (B/P) 1 1 0 = P*(P+A) ∧
    ∀ c, d*eval x y (c/P) 0 0 0 = c*P := by
  have t : 0 < 2*P-B := by linarith
  have e : 1/(2-B/P) = P/(2*P-B) := by
    rw [show 2-B/P = (2*P-B)/P by field_simp]
    field_simp
  have f : 1/(1+A/P) = P/(P+A) := by
    rw [show 1+A/P = (P+A)/P by field_simp]
    field_simp
  have nt : 2*P-B ≠ 0 := t.ne'
  have nt' : P*2-B ≠ 0 := by linarith
  dsimp only
  rw [e,f]
  refine ⟨?_,?_,fun c => ?_⟩ <;> unfold eval avg <;> field_simp [nt,nt'] <;> ring

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]
variable {r : Roles R} {p : PMF R} {G : Game R} {v : Vector}

private theorem weight {a : ℕ} {x : ℝ} (pos : 0 < v.total)
    (e : (v.total:ℝ)*x = a) : x = (a:ℝ)/v.total := by
  exact (eq_div_iff (by positivity)).mpr (by rw [mul_comm,e])

/-- The old game occurs only in the upper left cell. The new order of
roles is fourth, third, first, second. -/
theorem gate_step (s : Interior v) (h : Law r p v) (hg : Reduced G p) :
    ∃ H q, Reduced H q ∧ pairs H = pairs G + 1 ∧ Law r.rotate q v.next := by
  have a := weight s.pos h.first
  have b := weight s.pos h.second
  have pp : (0:ℝ) < v.total := by exact_mod_cast s.pos
  have ap : (0:ℝ) < v.a := by exact_mod_cast s.bounds.1
  have bu : (v.b:ℝ) < v.total := by exact_mod_cast s.bounds.2.2.2.2
  have uu : weights (PMF.pure r.i) r.i = 1 := by simp [weights]
  have uv : weights (PMF.pure r.i) r.j = 0 := by simp [weights,r.ij.symm]
  have vv : weights (PMF.pure r.j) r.j = 1 := by simp [weights]
  have vu : weights (PMF.pure r.j) r.i = 0 := by simp [weights,r.ij]
  have cyc : Alternates r.i r.j p (PMF.pure r.j) (PMF.pure r.j) (PMF.pure r.i) := by
    left
    unfold Cycle
    rw [a,b,vu,uu,vv,uv]
    exact ⟨div_pos ap pp,zero_lt_one,(div_lt_one pp).mpr bu,zero_lt_one⟩
  obtain ⟨μ,hn⟩ := Observed.stage_exists_nash (binarySizes r.i r.j)
    (table r.i r.j r.ij p (PMF.pure r.j) (PMF.pure r.j) (PMF.pure r.i))
  change Profile2 r.i r.j at μ
  obtain ⟨x,y⟩ := cyc.rates hn
  rw [b,uv,vv,show (0:ℝ)-1 = -1 by ring,
    show (v.b:ℝ)/v.total+0-1-1 = -(2-(v.b:ℝ)/v.total) by ring,neg_div_neg_eq] at x
  rw [a,vu,uu,sub_zero,sub_zero,sub_zero,add_comm] at y
  have den : (v.next.total:ℝ) = ((v.total:ℝ)+v.a)*(2*(v.total:ℝ)-v.b) := by
    have e : (v.Y:ℝ)+(v.b:ℝ) = 2*(v.total:ℝ) := by exact_mod_cast v.y_eq
    rw [Vector.next_total,Nat.cast_mul,Vector.X,Nat.cast_add,eq_sub_of_add_eq e]
  obtain ⟨i,j,passive⟩ := formula pp ap bu
  refine ⟨_,_,.node r.ij hg (.leaf r.j) (.leaf r.j) (.leaf r.i) cyc μ hn,?_,?_,?_,?_,?_⟩
  · rw [pairs_gate r.ij,pairs_leaf,pairs_leaf]
    omega
  · simp only [Roles.rotate,den,coordinate,x,y,weight s.pos h.fourth,
      show weights (PMF.pure r.i) r.l = 0 by simp [weights,r.il.symm],
      show weights (PMF.pure r.j) r.l = 0 by simp [weights,r.jl.symm]]
    exact (passive v.d).trans (Nat.cast_mul v.d v.total).symm
  · simp only [Roles.rotate,den,coordinate,x,y,weight s.pos h.third,
      show weights (PMF.pure r.i) r.k = 0 by simp [weights,r.ik.symm],
      show weights (PMF.pure r.j) r.k = 0 by simp [weights,r.jk.symm]]
    exact (passive v.c).trans (Nat.cast_mul v.c v.total).symm
  · simp only [Roles.rotate,den,coordinate,x,y,a,vu,uu]
    have e : (v.Y:ℝ)+(v.b:ℝ) = 2*(v.total:ℝ) := by exact_mod_cast v.y_eq
    rw [i,← eq_sub_of_add_eq e,← Nat.cast_mul]
    rfl
  · simp only [Roles.rotate,den,coordinate,x,y,b,vv,uv]
    rw [j,← Nat.cast_add,← Nat.cast_mul]
    rfl

end KFOL.Rounds.Game.Size.Four
