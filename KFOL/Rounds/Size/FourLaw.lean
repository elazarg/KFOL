module

public import KFOL.Rounds.Size.FourGrowth
public import KFOL.Rounds.Size.Lowest

/-! # Four labeled coordinates with a large reduced denominator -/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size.Four
open GameTheory.Math.Probability PairGate

universe u
variable {R : Type u}

structure Roles (R : Type u) where
  i : R
  j : R
  k : R
  l : R
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l

def Roles.rotate (r : Roles R) : Roles R :=
  ⟨r.l,r.k,r.i,r.j,r.kl.symm,r.il.symm,r.jl.symm,r.ik.symm,r.jk.symm,r.ij⟩

def Roles.member (r : Roles R) (u : R) := u = r.i ∨ u = r.j ∨ u = r.k ∨ u = r.l

theorem Roles.rotate_member (r : Roles R) : r.rotate.member = r.member := by
  funext u
  apply propext
  simp only [member,rotate]
  tauto

structure Law (r : Roles R) (p : PMF R) (v : Vector) : Prop where
  first : (v.total:ℝ)*weights p r.i = v.a
  second : (v.total:ℝ)*weights p r.j = v.b
  third : (v.total:ℝ)*weights p r.k = v.c
  fourth : (v.total:ℝ)*weights p r.l = v.d

namespace Law
variable {r : Roles R} {p : PMF R} {v : Vector} {g n : ℕ}

theorem reduce (h : Law r p (v.scale g)) (pos : 0 < g) : Law r p v := by
  obtain ⟨a,b,c,d⟩ := h
  rw [Vector.total_scale] at a b c d
  simp only [Vector.scale,Nat.cast_mul,mul_assoc] at a b c d
  have ne : (g:ℝ) ≠ 0 := by positivity
  exact ⟨mul_left_cancel₀ ne a,mul_left_cancel₀ ne b,mul_left_cancel₀ ne c,mul_left_cancel₀ ne d⟩

theorem uniform (h : Law r p v) (s : Interior v) (i : R) (hi : r.member i) :
    1/100 ≤ weights p i := by
  have pos : (0:ℝ) < v.total := by exact_mod_cast s.pos
  have main {u : R} {a : ℕ} (e : (v.total:ℝ)*weights p u = a) (le : v.total ≤ 100*a) :
      1/100 ≤ weights p u := by
    apply le_of_mul_le_mul_left _ pos
    rw [e]
    linarith [show (v.total:ℝ) ≤ 100*a by exact_mod_cast le]
  rcases hi with rfl | rfl | rfl | rfl
  · exact main h.first (by have := s.first; omega)
  · exact main h.second s.second
  · exact main h.third (by have := s.third; omega)
  · exact main h.fourth (by have := s.fourth; omega)

private theorem fraction {i : R} {a : ℕ} (pos : 0 < v.total)
    (e : (v.total:ℝ)*weights p i = a) :
    ∃ d, Lowest (weights p i) d ∧ ∀ q, d ∣ q → v.total ∣ q*a := by
  have grid : OnGrid v.total (weights p i) := ⟨a,by simpa using e⟩
  obtain ⟨d,h⟩ := Lowest.of_grid pos grid ENNReal.toReal_nonneg
  refine ⟨d,h,fun q hq => ?_⟩
  obtain ⟨b,_,eb⟩ := h.2
  have equal : (d:ℝ)*a = v.total*b := by rw [← e,← eb]; ring
  exact dvd_trans (show v.total ∣ d*a from ⟨b,by exact_mod_cast equal⟩)
    (Nat.mul_dvd_mul_right hq a)

theorem large_coordinate (h : Law r p v) (good : Good v)
    (lo : 6*2^(2^(n+2)) ≤ v.total) :
    ∃ i, r.member i ∧ ∃ d, Lowest (weights p i) d ∧ 2^(2^n) ≤ d := by
  have pos : 0 < v.total := lt_of_lt_of_le (by positivity) lo
  obtain ⟨A,ha,ea⟩ := fraction pos h.first
  obtain ⟨B,hb,eb⟩ := fraction pos h.second
  obtain ⟨C,hc,ec⟩ := fraction pos h.third
  obtain ⟨D,hd,ed⟩ := fraction pos h.fourth
  have dvd := good.least (q:=A*B*C*D) (ea _ ⟨B*C*D,by ring⟩) (eb _ ⟨A*C*D,by ring⟩)
    (ec _ ⟨A*B*D,by ring⟩) (ed _ ⟨A*B*C,by ring⟩)
  have ub := Nat.le_of_dvd (mul_pos (mul_pos (mul_pos ha.1 hb.1) hc.1) hd.1) dvd
  by_contra! miss
  have a := miss r.i (.inl rfl) _ ha
  have b := miss r.j (.inr (.inl rfl)) _ hb
  have c := miss r.k (.inr (.inr (.inl rfl))) _ hc
  have d := miss r.l (.inr (.inr (.inr rfl))) _ hd
  have e := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt a b) c) d
  rw [pow_add 2 n,pow_mul] at lo
  norm_num at lo
  rw [show 2^(2^n)*2^(2^n)*2^(2^n)*2^(2^n) = (2^(2^n))^4 by ring] at e
  omega

end Law
end KFOL.Rounds.Game.Size.Four
