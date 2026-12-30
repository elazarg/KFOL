module

public import KFOL.Rounds.Size.BinaryProducts
public import KFOL.Rounds.Size.Denominators

/-! # The Fibonacci denominator bound at a mixed stage -/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size.Binary.Bound

variable {m n i j P Q R S : ℕ} {a b c d x : ℝ}

private theorem oriented (A : Bound m P a) (B : Bound n Q b)
    (C : Bound i R c) (D : Bound j S d)
    (pos : 0 < a+b-c-d) (expr : x*(a+b-c-d) = a*b-c*d)
    (low : 0 ≤ x) (high : x ≤ 1) :
    ∃ M, Bound ((m+n)+(i+j)+1) M x := by
  have den : OnGrid (P*Q*(R*S)) (a+b-c-d) := by
    convert (A.grid.cross C.grid).cross (D.grid.cross B.grid) using 1 <;> ring
  have num := (A.grid.mul B.grid).cross (C.grid.mul D.grid)
  have ep := mul_pos (mul_pos A.pos B.pos) (mul_pos C.pos D.pos)
  obtain ⟨M,e⟩ := den.nat pos.le
  have mp : (0:ℝ) < M := e ▸ mul_pos (by positivity) pos
  have e₁ : (M:ℝ)*x ≤ F (m+n+1)*F (i+j+2) := by
    rw [← e,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_comm (a+b-c-d),expr]
    exact determinant A B C D
  have e₂ : (M:ℝ)*(1-x) ≤ F (i+j+1)*F (m+n+2) := by
    have rest : (a+b-c-d)*(1-x) = (1-c)*(1-d)-(1-a)*(1-b) := by linarith
    rw [← e,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,mul_assoc,rest,
      mul_comm ((P:ℝ)*Q)]
    exact determinant C.flip D.flip A.flip B.flip
  have cap := (add_le_add e₁ e₂).trans (sum (m+n) (i+j))
  refine ⟨M,by exact_mod_cast mp,?_,low,high,?_,?_,?_⟩
  · rw [(eq_div_iff pos.ne').mpr expr]
    exact num.ratio pos e
  · rw [show m+n+(i+j)+1+2 = m+n+(i+j)+3 by omega]
    linarith
  · rw [show m+n+(i+j)+1+1 = m+n+(i+j+1)+1 by omega]
    exact e₁.trans (product (m+n) (i+j+1))
  · rw [show m+n+(i+j)+1+1 = i+j+(m+n+1)+1 by omega]
    exact e₂.trans (product (i+j) (m+n+1))

/-- Count cells in tree order, with the first and fourth cells
on one diagonal. A negative determinant denominator exchanges
the two cell pairs before applying the estimate. -/
theorem stage (A : Bound m P a) (B : Bound n Q b)
    (C : Bound i R c) (D : Bound j S d)
    (ne : a+d-c-b ≠ 0) (expr : x*(a+d-c-b) = a*d-c*b)
    (low : 0 ≤ x) (high : x ≤ 1) :
    ∃ M, Bound (1+m+n+i+j) M x := by
  rcases lt_or_gt_of_ne ne with neg | pos
  · rw [show 1+m+n+i+j = (i+n)+(m+j)+1 by omega]
    exact oriented C B A D (by linarith) (by linarith) low high
  · rw [show 1+m+n+i+j = (m+j)+(i+n)+1 by omega]
    exact oriented A D C B pos expr low high

end KFOL.Rounds.Game.Size.Binary.Bound
