module

public import KFOL.Rounds.Predicates.Circuit

/-! # Arithmetic on the cube

A rational polynomial is represented by a positive integer scale times
the difference of two output wires. Addition uses weighted averages.
Multiplication separates the positive and negative terms and averages
each pair. Thus all auxiliary wires remain in the closed unit interval.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open Comparison.Slot Circuit

universe u
variable {I : Type u}

def delta (y : Outputs) : ℝ := y true - y false

def Arithmetic (f : (I → ℝ) → ℝ) : Prop :=
  ∃ (C : Circuit I) (m : ℕ), 0 < m ∧ ∀ a, InCube a →
    (∃ y, C.Emits a y) ∧ ∀ y, C.Emits a y → f a = m * delta y

namespace Arithmetic

variable [Fintype I]

theorem input (i : I) : Arithmetic (fun a => a i) := by
  let g : Bool → (I ⊕ Bool → ℝ) → ℝ := fun b x =>
    if b then x (.inr b) - x (.inl i) else x (.inr b)
  have hg : ∀ b, Gate (g b) := by
    intro b
    cases b
    · exact Gate.wire _
    · exact (Gate.wire _).sub (Gate.wire _)
  refine ⟨initial g hg,1,by decide,fun a ha => ?_⟩
  constructor
  · refine ⟨outputs (a i) 0,(initial_iff ha _).mpr
      ⟨outputs_cube (ha i) ⟨le_rfl,zero_le_one⟩,?_⟩⟩
    intro b
    cases b <;> simp [g,outputs]
  · intro y hy
    have ht := ((initial_iff ha y).mp hy).2
    have hp : y true - a i = 0 := ht true
    have hn : y false = 0 := ht false
    simp only [delta,hn,sub_eq_zero.mp hp,sub_zero,Nat.cast_one,one_mul]

private theorem fraction (p n d : ℕ) (hd : 0 < d) :
    Arithmetic (I := I) (fun _ => ((p : ℝ) - n) / d) := by
  let m := p + n + 1
  have hm : 0 < m := Nat.succ_pos _
  let k := d * m
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.mul_pos hd hm)
  let num (b : Bool) := if b then p else n
  let g : Bool → (I ⊕ Bool → ℝ) → ℝ := fun b x => k * x (.inr b) - num b
  have hg : ∀ b, Gate (g b) := fun b =>
    (Gate.mul k (Gate.wire (Sum.inr b : I ⊕ Bool))).sub (Gate.nat (num b))
  refine ⟨initial g hg,m,hm,fun a ha => ?_⟩
  constructor
  · refine ⟨fun b => (num b : ℝ) / k,(initial_iff ha _).mpr ⟨?_,?_⟩⟩
    · intro b
      refine ⟨div_nonneg (Nat.cast_nonneg _) hk.le,(div_le_one hk).mpr ?_⟩
      apply Nat.cast_le.mpr
      have hmk : m ≤ k := Nat.le_mul_of_pos_left m hd
      apply le_trans _ hmk
      unfold m num
      split <;> omega
    · intro b
      exact sub_eq_zero.mpr (mul_div_cancel₀ _ hk.ne')
  · intro y hy
    have ht := ((initial_iff ha y).mp hy).2
    have hp : (k : ℝ) * y true = p := sub_eq_zero.mp (ht true)
    have hn : (k : ℝ) * y false = n := sub_eq_zero.mp (ht false)
    have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    change ((p : ℝ) - n) / d = m * (y true - y false)
    rw [div_eq_iff hd',← hp,← hn]
    unfold k
    push_cast
    ring

theorem rational (r : ℚ) : Arithmetic (I := I) (fun _ => (r : ℝ)) := by
  have he : (r.num.toNat : ℤ) - (-r.num).toNat = r.num := by omega
  have hreal : (r.num.toNat : ℝ) - (-r.num).toNat = r.num := by exact_mod_cast he
  simpa only [Rat.cast_def,hreal] using
    (fraction (I := I) r.num.toNat (-r.num).toNat r.den r.den_pos)

variable {f g : (I → ℝ) → ℝ}

theorem add (hf : Arithmetic f) (hg : Arithmetic g) : Arithmetic (fun a => f a + g a) := by
  obtain ⟨C,m,hm,hc⟩ := hf
  obtain ⟨D,n,hn,hd⟩ := hg
  let r : Bool → (Port → ℝ) → ℝ := fun b x =>
    ((m+n : ℕ) : ℝ) * x (out b) - (m * x (lhs b) + n * x (rhs b))
  have hr : ∀ b, Gate (r b) := fun b =>
    (Gate.mul _ (Gate.wire _)).sub ((Gate.mul _ (Gate.wire _)).add (Gate.mul _ (Gate.wire _)))
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨C.join D r hr,m+n,Nat.add_pos_left hm _,fun a ha => ?_⟩
  constructor
  · obtain ⟨l,hl⟩ := (hc a ha).1
    obtain ⟨y,hy⟩ := (hd a ha).1
    let mean (b : Bool) := (m * l b + n * y b) / ((m+n : ℕ) : ℝ)
    have hs : (0 : ℝ) < ((m+n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨mean,(C.join_iff D ..).mpr ⟨l,y,hl,hy,?_,?_⟩⟩
    · intro b
      obtain ⟨h₁,h₂⟩ := hl.cube b
      obtain ⟨h₃,h₄⟩ := hy.cube b
      refine ⟨div_nonneg (by positivity) hs.le, (div_le_one hs).mpr ?_⟩
      rw [Nat.cast_add]
      exact add_le_add (mul_le_of_le_one_right hm'.le h₂) (mul_le_of_le_one_right hn'.le h₄)
    · intro b
      exact sub_eq_zero.mpr (mul_div_cancel₀ _ hs.ne')
  · intro y hy
    obtain ⟨l,k,hl,hk,_,he⟩ := (C.join_iff D ..).mp hy
    have hh (b) : ((m+n : ℕ) : ℝ) * y b = m * l b + n * k b := sub_eq_zero.mp (he b)
    change f a + g a = _
    rw [(hc a ha).2 _ hl,(hd a ha).2 _ hk,delta,delta,delta,mul_sub, mul_sub, mul_sub,
      hh,hh]
    ring

private theorem product_bound {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ x * y ∧ x * y ≤ 1 :=
  ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

theorem mul (hf : Arithmetic f) (hg : Arithmetic g) : Arithmetic (fun a => f a * g a) := by
  obtain ⟨C,m,hm,hc⟩ := hf
  obtain ⟨D,n,hn,hd⟩ := hg
  let r : Bool → (Port → ℝ) → ℝ := fun b x =>
    2 * x (out b) - (x (lhs true) * x (rhs b) + x (lhs false) * x (rhs (!b)))
  have hr : ∀ b, Gate (r b) := fun b =>
    (Gate.wire _).twice.sub ((Gate.product _ _).add (Gate.product _ _))
  refine ⟨C.join D r hr,2*m*n,by positivity,fun a ha => ?_⟩
  constructor
  · obtain ⟨l,hl⟩ := (hc a ha).1
    obtain ⟨y,hy⟩ := (hd a ha).1
    let mean (b : Bool) := (l true * y b + l false * y (!b)) / 2
    refine ⟨mean,(C.join_iff D ..).mpr ⟨l,y,hl,hy,?_,?_⟩⟩
    · intro b
      have h₁ := product_bound (hl.cube true) (hy.cube b)
      have h₂ := product_bound (hl.cube false) (hy.cube (!b))
      unfold mean
      constructor <;> linarith
    · intro b
      exact sub_eq_zero.mpr (mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0))
  · intro y hy
    obtain ⟨l,k,hl,hk,_,he⟩ := (C.join_iff D ..).mp hy
    have hp : 2 * y true = l true * k true + l false * k false := sub_eq_zero.mp (he true)
    have hn : 2 * y false = l true * k false + l false * k true := sub_eq_zero.mp (he false)
    change f a * g a = _
    rw [(hc a ha).2 _ hl,(hd a ha).2 _ hk]
    unfold delta
    push_cast
    linear_combination -(m : ℝ) * n * hp + (m : ℝ) * n * hn

end Arithmetic

end KFOL.Rounds.Game.Predicates
