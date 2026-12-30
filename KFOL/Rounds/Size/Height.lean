module

public import KFOL.Rounds.Size.Grid

/-! # Common denominators for the closed offers in short tests

The height bound need not be sharp. It tracks the number of base-four
digits through the fixed arithmetic expressions used in the tests.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size

def Height (h : ℕ) (x : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ 4^h ∧ OnGrid q x

namespace Height
variable {m n : ℕ} {x y : ℝ}

theorem mono (h : Height m x) (le : m ≤ n) : Height n x := by
  obtain ⟨q,hq,b,g⟩ := h
  exact ⟨q,hq,b.trans (Nat.pow_le_pow_right (by norm_num) le),g⟩

theorem zero : Height 0 0 := ⟨1,by norm_num,by norm_num,OnGrid.zero _⟩

theorem one : Height 0 1 := ⟨1,by norm_num,by norm_num,OnGrid.one _⟩

theorem natural (a : ℕ) : Height 0 a := ⟨1,by norm_num,by norm_num,OnGrid.natural _ _⟩

theorem times (h : Height m x) (a : ℕ) : Height m ((a:ℝ)*x) := by
  obtain ⟨q,rp,b,g⟩ := h
  exact ⟨q,rp,b,g.times a⟩

theorem flip (h : Height m x) : Height m (1-x) := by
  obtain ⟨q,rp,b,g⟩ := h
  exact ⟨q,rp,b,g.flip⟩

theorem join (h : Height m x) (g : Height n y) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 4^(m+n) ∧ OnGrid q x ∧ OnGrid q y := by
  obtain ⟨a,ap,ab,u⟩ := h
  obtain ⟨b,bp,bb,v⟩ := g
  rw [pow_add]
  refine ⟨a*b,Nat.mul_pos ap bp,Nat.mul_le_mul ab bb,?_,v.scale a⟩
  rw [mul_comm]
  exact u.scale b

theorem add (h : Height m x) (g : Height n y) : Height (m+n) (x+y) := by
  obtain ⟨q,rp,b,hx,hy⟩ := h.join g
  exact ⟨q,rp,b,hx.add hy⟩

theorem sub (h : Height m x) (g : Height n y) : Height (m+n) (x-y) := by
  obtain ⟨q,rp,b,hx,hy⟩ := h.join g
  exact ⟨q,rp,b,hx.sub hy⟩

theorem divide (h : Height m x) (a : ℕ) (pos : 0 < a) (bound : a ≤ 4^n) :
    Height (m+n) (x/(a:ℝ)) := by
  obtain ⟨q,rp,b,g⟩ := h
  refine ⟨a*q,Nat.mul_pos pos rp,?_,g.divide _ pos⟩
  rw [pow_add,mul_comm a]
  exact Nat.mul_le_mul b bound

theorem ratio (h : Height m x) (g : Height n y) (pos : 0 < y) (small : y ≤ 4) :
    Height (m+n+1) (x/y) := by
  obtain ⟨q,rp,b,hx,hy⟩ := h.join g
  obtain ⟨r,hr⟩ := hy.nat pos.le
  have qp : (0:ℝ) < q := by exact_mod_cast rp
  have p : (0:ℝ) < r := hr ▸ mul_pos qp pos
  have u : (r:ℝ) ≤ q*4 := hr ▸ mul_le_mul_of_nonneg_left small qp.le
  rw [Height,pow_succ]
  exact ⟨r,by exact_mod_cast p,
    le_trans (by exact_mod_cast u) (Nat.mul_le_mul_right _ b),hx.ratio pos hr⟩

end Height
end KFOL.Rounds.Game.Size
