module

public import KFOL.Rounds.Size.Mixing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Reversible changes of two winning probabilities

A strict binary cycle applies separate fractional linear maps
to the two active shares. Two such steps can restore one share.
Changing which partner is restored implements a shear.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Geometry.Shear
open Game.PairGate Game.Size

structure Step where
  b : ℝ
  k : ℝ
  l : ℝ

namespace Step

variable (s : Step) (x t : ℝ)

def w := s.b + s.k + s.l
def F := s.w - s.k * s.l / (x - s.b)
def inverse : Step := ⟨s.w, -s.k, -s.l⟩
def weight := s.k / (x - s.b)
def first := avg t x (s.b + s.l)
def second := avg t (s.b + s.k) s.w

def Up : Prop := 0 < s.k ∧ s.k < x - s.b ∧ x - s.b < s.l
def Down : Prop := s.k < 0 ∧ x - s.b < s.k ∧ s.l < x - s.b

variable {s x t}

private theorem up_bounds (h : s.Up x) : 0 ≤ s.weight x ∧ s.weight x ≤ 1 := by
  have z := h.1.trans h.2.1
  exact ⟨(div_pos h.1 z).le, (div_le_one z).mpr h.2.1.le⟩

private theorem down_bounds (h : s.Down x) : 0 ≤ s.weight x ∧ s.weight x ≤ 1 := by
  have z := h.2.1.trans h.1
  exact ⟨(div_pos_of_neg_of_neg h.1 z).le, (div_le_one_of_neg z).mpr h.2.1.le⟩

private theorem tie (h : x - s.b ≠ 0) :
    s.first x t = s.second t ↔ t = s.weight x := by
  unfold first second w avg weight
  rw [eq_div_iff h]
  constructor <;> intro he <;> linarith

private theorem payout (h : x - s.b ≠ 0) :
    s.first x (s.weight x) = s.F x := by
  unfold first weight avg F w
  field_simp
  ring

theorem up_inverse (h : s.Up x) : s.inverse.Down (s.F x) := by
  obtain ⟨hk,hx,hl⟩ := h
  have z := hk.trans hx
  have l : 0 < s.l := z.trans hl
  have p : s.k < s.k*s.l / (x-s.b) :=
    (lt_div_iff₀ z).mpr (mul_lt_mul_of_pos_left hl hk)
  have q : s.k*s.l / (x-s.b) < s.l :=
    (div_lt_iff₀ z).mpr (by rw [mul_comm s.k]; exact mul_lt_mul_of_pos_left hx l)
  unfold Down inverse F
  dsimp
  exact ⟨neg_neg_of_pos hk,by linarith,by linarith⟩

theorem down_inverse (h : s.Down x) : s.inverse.Up (s.F x) := by
  obtain ⟨hk,hx,hl⟩ := h
  have z := hx.trans hk
  have l := hl.trans z
  have p : s.k*s.l / (x-s.b) < s.k :=
    (div_lt_iff_of_neg z).mpr (mul_lt_mul_of_neg_left hl hk)
  have q : s.l < s.k*s.l / (x-s.b) :=
    (lt_div_iff_of_neg z).mpr (by rw [mul_comm s.k]; exact mul_lt_mul_of_neg_left hx l)
  unfold Up inverse F
  dsimp
  exact ⟨neg_pos.mpr hk,by linarith,by linarith⟩

theorem restore (h : s.Up x ∨ s.Down x) : s.inverse.F (s.F x) = x := by
  obtain ⟨hx,hk,hl⟩ : x - s.b ≠ 0 ∧ s.k ≠ 0 ∧ s.l ≠ 0 := by
    rcases h with ⟨p,q,r⟩|⟨p,q,r⟩
    · exact ⟨(p.trans q).ne',p.ne',((p.trans q).trans r).ne'⟩
    · exact ⟨(q.trans p).ne,p.ne,(r.trans (q.trans p)).ne⟩
  have diff : s.F x - s.inverse.b = -(s.k*s.l / (x-s.b)) := by
    simp [F, inverse]
  rw [F,diff]
  unfold inverse w
  dsimp
  field_simp
  ring

end Step

/-- The two players use the same rule in transposed positions. -/
def Attains (a b : Step) (x y u v : ℝ) : Prop :=
  ∃ p q : ℝ, Best p (a.first x q) (a.second q) ∧ Best q (b.first y p) (b.second p) ∧
    u = avg p (a.first x q) (a.second q) ∧ v = avg q (b.first y p) (b.second p)

private theorem avg_same (p x : ℝ) : avg p x x = x := by unfold avg; ring

/-- The strict inequalities suffice for a unique pair of output shares. -/
theorem step {a b : Step} {x y u v : ℝ} (ha : a.Up x) (hb : b.Down y) :
    Attains a b x y u v ↔ u = a.F x ∧ v = b.F y := by
  have xa := (ha.1.trans ha.2.1).ne'
  have yb := (hb.2.1.trans hb.1).ne
  have ta := Step.tie (t := a.weight x) xa |>.mpr rfl
  have tb := Step.tie (t := b.weight y) yb |>.mpr rfl
  constructor
  · rintro ⟨p,q,r,c,rfl,rfl⟩
    obtain ⟨_,_,_,_,r',c'⟩ := strict_cycle r c
      (by linarith [ha.2.1]) (by unfold Step.w; linarith [ha.1])
      (by linarith [hb.2.1]) (by unfold Step.w; linarith [hb.1])
    obtain rfl := (Step.tie xa).mp r'
    obtain rfl := (Step.tie yb).mp c'
    rw [← ta,← tb,avg_same,avg_same,Step.payout xa,Step.payout yb]
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨p,q⟩ := Step.down_bounds hb
    obtain ⟨r,s⟩ := Step.up_bounds ha
    refine ⟨b.weight y,a.weight x,⟨p,q,?_,?_⟩,⟨r,s,?_,?_⟩,?_,?_⟩ <;>
      simp only [← ta,← tb,avg_same,Step.payout xa,Step.payout yb,le_refl]

/-- One move each for A and B. The third share is implicit. -/
def ab (a b : Step) (p : ℝ × ℝ) := (a.F p.1, b.F p.2)

/-- Switch from B to C. -/
def ac (a c : Step) (p : ℝ × ℝ) :=
  (a.F p.1, 1 - a.F p.1 - c.F (1 - p.1 - p.2))

def run (f s t b c d : Step) (p : ℝ × ℝ) :=
  ab f.inverse d.inverse (ab t.inverse d
    (ac t c.inverse (ac s.inverse c (ab s b.inverse (ab f b p)))))

/-- With the three successive partners restored, the first share
returns to x and the second one acquires a difference of maps. -/
theorem restore_six (f s t b c d : Step) (x y : ℝ)
    (hf : f.Up x) (hs : s.Down (f.F x)) (ht : t.Down (f.F x))
    (hb : b.Down y) (hc : c.Down (1 - s.F (f.F x) - y))
    (hd : d.Down (y + s.F (f.F x) - t.F (f.F x))) :
    run f s t b c d (x,y) = (x,y + s.F (f.F x) - t.F (f.F x)) := by
  simp only [run,ab,ac, Step.restore (.inr hb), Step.restore (.inr hs),
    Step.restore (.inr ht), Step.restore (.inl hf), sub_sub_cancel, Step.restore (.inr hc)]
  rw [show 1 - t.F (f.F x) - (1 - s.F (f.F x) - y) =
       y + s.F (f.F x) - t.F (f.F x) by ring,Step.restore (.inr hd)]

def start (b h : ℝ) : Step := ⟨b,h,3*h⟩
def finish (b h Δ s : ℝ) : Step := ⟨b+4*h+Δ,-h,-3*h+s⟩

/-- The resulting function of x has just one prescribed pole. -/
theorem pole (b h x p s : ℝ) (scale : h ≠ 0) (dom : x ≠ b)
    (off : b ≠ p) (reg : x ≠ p) :
    let Δ := 3*h^2/(b-p)
    let z := (start b h).F x
    (finish b h Δ s).F z - (finish b h Δ 0).F z =
      s*(1-(b-p)/(3*h) + (b-p)^2/(3*h)/(x-p)) := by
  have hx := sub_ne_zero.mpr dom
  have hp := sub_ne_zero.mpr off
  have hxp := sub_ne_zero.mpr reg
  have eq : (start b h).F x - (b + 4*h + 3*h^2/(b-p)) =
      -(3*h^2*(x-p)/((x-b)*(b-p))) := by
    simp only [start,Step.F,Step.w]
    field_simp
    ring
  dsimp only [finish,Step.F,Step.w] at eq ⊢
  rw [eq]
  field_simp
  ring

end KFOL.Rounds.Geometry.Shear
