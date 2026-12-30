module

public import KFOL.Rounds.Size.Mixing

/-! # Recording rational grid coordinates without choosing lowest terms -/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size

def OnGrid (q : ℕ) (x : ℝ) := ∃ k : ℤ, q*x = k

namespace OnGrid
variable {q r : ℕ} {x y : ℝ}

theorem zero (q : ℕ) : OnGrid q 0 := ⟨0,by simp⟩

theorem one (q : ℕ) : OnGrid q 1 := ⟨q,by simp⟩

theorem natural (q n : ℕ) : OnGrid q n := ⟨(q:ℤ)*n,by simp⟩

theorem add (h : OnGrid q x) (g : OnGrid q y) : OnGrid q (x+y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a+b,by rw [mul_add,ha,hb,Int.cast_add]⟩

theorem sub (h : OnGrid q x) (g : OnGrid q y) : OnGrid q (x-y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a-b,by rw [mul_sub,ha,hb,Int.cast_sub]⟩

theorem flip (h : OnGrid q x) : OnGrid q (1-x) := (one q).sub h

theorem mul (h : OnGrid q x) (g : OnGrid r y) : OnGrid (q*r) (x*y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  refine ⟨a*b,?_⟩
  rw [Int.cast_mul,Nat.cast_mul,← ha,← hb]
  ring

theorem times (h : OnGrid q x) (n : ℕ) : OnGrid q ((n:ℝ)*x) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨(n:ℤ)*a,by rw [mul_left_comm,ha]; simp⟩

theorem scale (h : OnGrid q x) (n : ℕ) : OnGrid (n*q) x := by
  obtain ⟨a,ha⟩ := h
  exact ⟨(n:ℤ)*a,by rw [Nat.cast_mul,mul_assoc,ha]; simp⟩

theorem divide (h : OnGrid q x) (n : ℕ) (hn : 0 < n) :
    OnGrid (n*q) (x/(n:ℝ)) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_⟩
  rw [Nat.cast_mul,← ha]
  field_simp

theorem nat (h : OnGrid q x) (hx : 0 ≤ x) : ∃ n : ℕ, (q:ℝ)*x = n := by
  obtain ⟨a,ha⟩ := h
  have nn : 0 ≤ (a:ℝ) := ha ▸ mul_nonneg (Nat.cast_nonneg _) hx
  have na : 0 ≤ a := by exact_mod_cast nn
  exact ⟨a.toNat,by rw [ha,← Int.cast_natCast,Int.toNat_of_nonneg na]⟩

theorem ratio (h : OnGrid q x) (den : 0 < y) (e : (q:ℝ)*y = r) : OnGrid r (x/y) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_⟩
  rw [← e,← ha]
  field_simp

end OnGrid
end KFOL.Rounds.Game.Size
