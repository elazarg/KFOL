module

public import KFOL.Rounds.Size.FourVector
public import Mathlib.Algebra.Field.ZMod

/-! # No cancellation at primes at least five

When a denominator vanishes modulo a large prime, the homogeneous
update sends the vector through three special projective points
before the ordinary nonvanishing conditions hold again.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size.Four

section Field
variable {K : Type} [Field K] {a b c d u : K}

def Healthy {K : Type} [CommRing K] (a b c d : K) : Prop :=
  (a ≠ 0 ∧ b ≠ 0 ∧ a+b+c+d = 0) ∨
  (a ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ a+b+c+d ≠ 0) ∨
  (a = 0 ∧ b = 0 ∧ c ≠ 0 ∧ d = 0) ∨
  (a = 0 ∧ b ≠ 0 ∧ c = 0 ∧ d = b) ∨
  (a ≠ 0 ∧ b = 0 ∧ c = 0 ∧ d = 2*a)

theorem Healthy.nonzero (h : Healthy a b c d) (ha : a = 0) (hb : b = 0) (hc : c = 0) :
    False := by simp [Healthy,ha,hb,hc] at h

theorem Healthy.cancel (h : Healthy (u*a) (u*b) (u*c) (u*d)) : Healthy a b c d := by
  have nu : u ≠ 0 := by
    intro hu
    exact h.nonzero (by rw [hu,zero_mul]) (by rw [hu,zero_mul]) (by rw [hu,zero_mul])
  have e : u*a + u*b + u*c + u*d = u*(a+b+c+d) := by ring
  have f : 2*(u*a) = u*(2*a) := by ring
  simpa only [Healthy,e,f,ne_eq,mul_eq_zero,nu,false_or,mul_right_inj' nu] using h

theorem Healthy.step (h : Healthy a b c d) (two : (2:K) ≠ 0) (three : (3:K) ≠ 0) :
    let p := a+b+c+d
    Healthy (d*p) (c*p) (a*(2*p-b)) (p*(p+a)) := by
  intro p
  have total : d*p+c*p+a*(2*p-b)+p*(p+a) = (p+a)*(2*p-b) := by unfold p; ring
  rcases h with ⟨ha,hb,zero⟩ | ⟨ha,hc,hd,np⟩ | ⟨ha,hb,hc,hd⟩ |
    ⟨ha,hb,hc,hd⟩ | ⟨ha,hb,hc,hd⟩
  · have eq : p = 0 := zero
    exact .inr (.inr (.inl (by simp [eq,ha,hb])))
  · by_cases z : (p+a)*(2*p-b) = 0
    · exact .inl ⟨mul_ne_zero hd np,mul_ne_zero hc np,total.trans z⟩
    have ns := mul_ne_zero_iff.mp z
    exact .inr (.inl ⟨mul_ne_zero hd np,mul_ne_zero ha ns.2,mul_ne_zero np ns.1,
      by rwa [total]⟩)
  · have eq : p = c := by simp [p,ha,hb,hd]
    exact .inr (.inr (.inr (.inl (by simp [ha,hb,hd,eq,hc]))))
  · have eq : p = 2*b := by unfold p; rw [ha,hc,hd]; ring
    refine .inr (.inr (.inr (.inr ⟨mul_ne_zero (hd ▸ hb) (eq ▸ mul_ne_zero two hb),
      by rw [hc,zero_mul],by rw [ha,zero_mul],?_⟩)))
    rw [ha,hd,eq]; ring
  · have eq : p = 3*a := by unfold p; rw [hb,hc,hd]; ring
    have np : p ≠ 0 := eq ▸ mul_ne_zero three ha
    have nx : p+a ≠ 0 := by
      rw [eq,show 3*a+a = 2*(2*a) by ring]
      exact mul_ne_zero two (mul_ne_zero two ha)
    have ny : 2*p-b ≠ 0 := by rw [hb,sub_zero]; exact mul_ne_zero two np
    refine .inr (.inl ⟨mul_ne_zero (hd ▸ mul_ne_zero two ha) np,mul_ne_zero ha ny,
      mul_ne_zero np nx,?_⟩)
    rw [total]
    exact mul_ne_zero nx ny

end Field

def Large (v : Vector) : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → Healthy (v.a : ZMod p) v.b v.c v.d

private theorem small_nonzero {p n : ℕ} (np : 0 < n) (lt : n < p) : (n:ZMod p) ≠ 0 :=
  fun h => lt.not_ge (Nat.le_of_dvd np ((ZMod.natCast_eq_zero_iff _ _).mp h))

theorem Large.seed : Large Four.seed := by
  intro p prime hp
  let : Fact p.Prime := ⟨prime⟩
  have two : (2:ZMod p) ≠ 0 := by
    simpa using small_nonzero (n:=2) (p:=p) (by decide) (by omega)
  have three : (3:ZMod p) ≠ 0 := by
    simpa using small_nonzero (n:=3) (p:=p) (by decide) (by omega)
  have nine : (9:ZMod p) ≠ 0 := by rw [show (9:ZMod p) = 3*3 by ring]; exact mul_ne_zero three three
  norm_num [Four.seed]
  by_cases e : (9:ZMod p)+3+2+3 = 0
  · exact .inl ⟨nine,three,e⟩
  · exact .inr (.inl ⟨nine,two,three,e⟩)

theorem Large.step {v w : Vector} {g : ℕ} (h : Large v) (e : w.scale g = v.next) : Large w := by
  intro p prime hp
  let : Fact p.Prime := ⟨prime⟩
  have two : (2:ZMod p) ≠ 0 := by
    simpa using small_nonzero (n:=2) (p:=p) (by decide) (by omega)
  have three : (3:ZMod p) ≠ 0 := by
    simpa using small_nonzero (n:=3) (p:=p) (by decide) (by omega)
  have y : (v.Y : ZMod p) = 2*(v.total : ZMod p)-v.b := by
    rw [eq_sub_iff_add_eq,← Nat.cast_add,v.y_eq,Nat.cast_mul,Nat.cast_ofNat]
  apply Healthy.cancel (u:=(g:ZMod p))
  simp only [Vector.scale,Vector.next,Vector.mk.injEq] at e
  rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul,e.1,e.2.1,e.2.2.1,e.2.2.2]
  simp only [Vector.X,Nat.cast_mul,y,Nat.cast_add]
  simpa only [Vector.total,Nat.cast_add] using (h p prime hp).step two three

end KFOL.Rounds.Game.Size.Four
