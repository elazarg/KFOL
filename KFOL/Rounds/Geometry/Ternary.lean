module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Testing two inequalities with one three-by-three table

In local coordinates the first player's matrix has rows
`(a,0,0)`, `(2,M(s),0)`, `(1,3,5)`. The second player uses the transpose
of the same recipe with parameters `b,t`. The third player retains the
result if the sum of the two payoffs is at most four.

The test works for any two sets whose coordinatewise comparable
points in the indicated direction are identical. No regularity of
their boundaries is needed.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Geometry.Ternary

/-- A lottery over three actions. -/
structure Strategy where
  x : ℝ
  y : ℝ
  z : ℝ
  hx : 0 ≤ x
  hy : 0 ≤ y
  hz : 0 ≤ z
  total : x + y + z = 1

def M (a : ℝ) := 3*(a-2)/(a-1)

def H (a : ℝ) := 3*a/(a+2)

/-- The three pure payoffs against q are bounded by u and every
action used by p attains u. -/
structure Reply (a s : ℝ) (p q : Strategy) (u : ℝ) : Prop where
  first : a*q.x ≤ u
  second : 2*q.x + M s*q.y ≤ u
  third : q.x + 3*q.y + 5*q.z ≤ u
  use₁ : 0 < p.x → a*q.x = u
  use₂ : 0 < p.y → 2*q.x + M s*q.y = u
  use₃ : 0 < p.z → q.x + 3*q.y + 5*q.z = u

def Attains (a b s t u v : ℝ) : Prop :=
  ∃ p q : Strategy, Reply a s p q u ∧ Reply b t q p v

variable {a b s t u v : ℝ} {p q : Strategy}

private theorem small (hs : 3 < s) : M s < 3 := by
  unfold M
  exact (div_lt_iff₀ (by linarith : 0 < s-1)).mpr (by linarith)

private theorem no_middle (ha : 3 < a) (r : Reply a s p q u)
    (zero : q.y = 0) : 2 < u := by
  by_contra! h
  have low : 3 * q.x ≤ 2 :=
    (mul_le_mul_of_nonneg_right ha.le q.hx).trans (r.first.trans h)
  linarith [q.total, r.third]

private theorem forces (ha : 3 < a) (hs : 3 < s) (r : Reply a s p q u)
    (used : 0 < p.y) : 0 < q.x ∧ 0 < q.y := by
  have h := r.use₂ used
  have hi := mul_le_mul_of_nonneg_right (small hs).le q.hy
  have x : 0 < q.x := by
    by_contra! h'
    have y : 0 < q.y := by linarith [r.third,q.total,q.hx]
    linarith [mul_lt_mul_of_pos_right (small hs) y,r.third,q.hz]
  refine ⟨x,?_⟩
  by_contra! h'
  rw [le_antisymm h' q.hy, mul_zero] at h
  linarith [r.first,mul_lt_mul_of_pos_right ha x]

/-- Both first actions must be used by both players unless the sum
of the two payoffs exceeds four. -/
private theorem both (ha : 3 < a) (hb : 3 < b) (hs : 3 < s) (ht : 3 < t)
    (r : Reply a s p q u) (c : Reply b t q p v) (cap : u+v ≤ 4) :
    (0 < p.x ∧ 0 < p.y) ∧ (0 < q.x ∧ 0 < q.y) := by
  rcases p.hy.eq_or_lt with zero|used
  · rcases q.hy.eq_or_lt with zero'|used'
    · linarith [no_middle ha r zero'.symm,no_middle hb c zero.symm]
    · exact (forces hb ht c used').2.ne zero |>.elim
  have qpos := forces ha hs r used
  exact ⟨forces hb ht c qpos.2,qpos⟩

private theorem tie (hs : 3 < s) (r : Reply a s p q u)
    (used : 0 < p.x ∧ 0 < p.y) :
    (s-1)*(a-2)*q.x = 3*(s-2)*q.y := by
  have h : (a-2)*q.x = M s*q.y := by
    linarith [r.use₁ used.1, r.use₂ used.2]
  rw [mul_assoc, h, ← mul_assoc, M, mul_div_cancel₀ _ (by linarith : s-1 ≠ 0)]

private theorem comparison (hs : 3 < s) (r : Reply a s p q u)
    (used : 0 < p.x ∧ 0 < p.y) (pos : 0 < q.x) : a ≤ s := by
  have h : (s-2)*(3*q.y) ≤ (s-2)*((a-1)*q.x) :=
    mul_le_mul_of_nonneg_left (by linarith [r.use₁ used.1,r.third,q.hz]) (by linarith)
  by_contra! gt
  linarith [tie hs r used, mul_pos (sub_pos.mpr gt) pos]

private theorem output (ha : 3 < a) (r : Reply a a p q u)
    (used : 0 < p.x ∧ 0 < p.y) : u = H a := by
  have h : (a-1)*q.x = 3*q.y := by
    apply mul_left_cancel₀ (by linarith : a-2 ≠ 0)
    linarith [tie ha r used]
  have z : q.z = 0 := by linarith [r.use₁ used.1,r.third,q.hz]
  have sum : (a+2)*q.x = 3 := by linarith [q.total]
  rw [← r.use₁ used.1, H]
  apply (eq_div_iff (by linarith : a+2 ≠ 0)).mpr
  linarith [congrArg (a * ·) sum]

private def pick (a : ℝ) (ha : 3 < a) : Strategy where
  x := 3/(a+2)
  y := (a-1)/(a+2)
  z := 0
  hx := div_nonneg (by norm_num) (by linarith)
  hy := div_nonneg (by linarith) (by linarith)
  hz := le_rfl
  total := by rw [add_zero,← add_div]; exact (div_eq_iff (by linarith : a+2 ≠ 0)).mpr (by ring)

private theorem replies (p : Strategy) (ha : 3 < a) : Reply a a p (pick a ha) (H a) := by
  have e₁ : a*(pick a ha).x = H a := by simp [pick,H,mul_div_assoc',mul_comm]
  have e₂ : 2*(pick a ha).x + M a*(pick a ha).y = H a := by
    have : a-1 ≠ 0 := by linarith
    simp only [pick,M,H]
    field_simp
    ring
  have e₃ : (pick a ha).x + 3*(pick a ha).y + 5*(pick a ha).z = H a := by
    simp only [pick,H,mul_zero,add_zero]
    field_simp
    ring
  exact ⟨e₁.le,e₂.le,e₃.le,fun _ => e₁,fun _ => e₂,fun _ => e₃⟩

/-- Below the public cutoff a coordinatewise comparison suffices to
force exact agreement. The converse realizes the displayed pair. -/
theorem test (ha : 3 < a) (hb : 3 < b) (hs : 3 < s) (ht : 3 < t)
    (order : a ≤ s → b ≤ t → a = s ∧ b = t) (cap : u+v ≤ 4) :
    Attains a b s t u v ↔ a = s ∧ b = t ∧ u = H a ∧ v = H b := by
  constructor
  · rintro ⟨p,q,r,c⟩
    obtain ⟨pu,qu⟩ := both ha hb hs ht r c cap
    obtain ⟨rfl,rfl⟩ := order (comparison hs r pu qu.1) (comparison ht c qu pu.1)
    exact ⟨rfl,rfl,output ha r pu,output hb c qu⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨pick b hb,pick a ha,replies _ ha,replies _ hb⟩

end KFOL.Rounds.Geometry.Ternary
