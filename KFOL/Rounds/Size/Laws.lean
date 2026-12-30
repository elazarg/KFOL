module

public import KFOL.Rounds.Size.Blends

/-! # Uniform short implementation away from the vertices

Keep two coordinates bounded below. A small third share is removed by
a fixed dyadic average with a tiny lottery. When all positive shares are
large, split at two of them and let a largest entry absorb the imbalance.
In both cases the support strictly shrinks.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability
open GameTheory.Languages.Bridges.FOSGToEFG

namespace Short
universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

private def supp (p : R → ℝ) := Finset.univ.filter fun i => 0 < p i

omit [DecidableEq R] in
@[simp] private theorem mem {p : R → ℝ} {i : R} : i ∈ supp p ↔ 0 < p i := by simp [supp]

private def Uniform (order : ExplicitOrder R) (n C : ℕ) (c : ℝ) : Prop :=
  ∀ p : R → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (supp p).card ≤ n →
    ∀ a b : R, a ≠ b → c ≤ p a → c ≤ p b → Short order C p

variable {order : ExplicitOrder R} {n C : ℕ} {c d : ℝ} {p : R → ℝ} {a b z : R}

private theorem shrink {q : R → ℝ} (hn : (supp p).card ≤ n+1)
    (hz : 0 < p z) (cut : q z = 0) (noNew : ∀ i, 0 < q i → 0 < p i) :
    (supp q).card ≤ n := by
  have sub : supp q ⊆ (supp p).erase z := by
    intro i hi
    have pos := mem.mp hi
    exact Finset.mem_erase.mpr ⟨by rintro rfl; linarith,mem.mpr (noNew i pos)⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem (mem.mpr hz)] at le
  omega

private theorem sparse (m : ℕ) (hd : 0 < d) (hd' : d < 1) (dc : d ≤ c/2)
    (dy : d = (1/2)^m) (ih : Uniform order n C (d/4))
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hn : (supp p).card ≤ n+1)
    (ab : a ≠ b) (ha : c ≤ p a) (hb : c ≤ p b)
    (hz : 0 < p z ∧ p z ≤ d/4) :
    Short order (budget 1577 (C*(m+2)) m) p := by
  have az : a ≠ z := by rintro rfl; linarith [hz.2]
  have bz : b ≠ z := by rintro rfl; linarith [hz.2]
  let u := p z/d
  have hu : 0 < u ∧ u ≤ 1/4 :=
    ⟨div_pos hz.1 hd,(div_le_iff₀ hd).mpr (by linarith [hz.2])⟩
  let t := piece a b z u
  have tp (i : R) : 0 ≤ t i := by
    unfold t piece
    split <;> [norm_num; split <;> [linarith [hu.2]; split <;> linarith [hu.1]]]
  have ts : ∑ i, t i = 1 := by
    have eq : (∑ i ∈ ({a,b,z} : Finset R), t i) = ∑ i, t i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
      simp [t,piece,hi.1,hi.2.1,hi.2.2]
    rw [← eq]
    norm_num [t,piece,ab,az,bz,ab.symm,az.symm,bz.symm]
  let q (i : R) := (p i - d * t i)/(1-d)
  have den : 0 < 1-d := by linarith
  have recovers (i : R) : p i = d * t i + (1-d) * q i := by
    unfold q
    rw [mul_div_cancel₀ _ den.ne']
    ring
  have cut : q z = 0 := by
    have eq : t z = u := by simp [t,piece,az.symm,bz.symm]
    unfold q
    rw [eq,show d*u = p z from mul_div_cancel₀ _ hd.ne',sub_self,zero_div]
  have qa : d/4 ≤ q a := by
    apply (le_div_iff₀ den).mpr
    rw [show t a = 1/2 by simp [t,piece]]
    nlinarith [sq_nonneg d]
  have qb : d/4 ≤ q b := by
    apply (le_div_iff₀ den).mpr
    rw [show t b = 1/2-u by simp [t,piece,ab.symm]]
    nlinarith [sq_nonneg d,mul_pos hd hu.1]
  have qp (i : R) : 0 ≤ q i := by
    by_cases ia : i = a
    · subst i; linarith
    by_cases ib : i = b
    · subst i; linarith
    by_cases iz : i = z
    · subst i; exact cut.ge
    have eq : t i = 0 := by simp [t,piece,ia,ib,iz]
    unfold q
    rw [eq,mul_zero,sub_zero]
    exact div_nonneg (hp i) den.le
  have qs : ∑ i, q i = 1 := by
    unfold q
    rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,hs,ts,mul_one,div_self den.ne']
  have dim := shrink hn hz.1 cut (fun i hi => by
    rw [recovers]; exact add_pos_of_nonneg_of_pos (mul_nonneg hd.le (tp i)) (mul_pos den hi))
  have eq : p = blend t q m := by
    funext i
    unfold blend
    rw [← dy]
    exact recovers i
  exact peel m hd' dy ab az bz ⟨hu.1.le,hu.2⟩ eq (ih q qp qs dim a b ab qa qb)

private def splitLaw (p : R → ℝ) (a b z i : R) :=
  p i + (if i = a then p a else 0) - (if i = b then p b else 0) +
    (if i = z then p b-p a else 0)

private theorem half (ih : Uniform order n C d) (hd : 0 < d)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hn : (supp p).card ≤ n+1)
    (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z)
    (ha : d ≤ p a) (hb : d ≤ p b) (max : p a ≤ p z) :
    Short order C (splitLaw p a b z) := by
  let q := splitLaw p a b z
  have qa : d ≤ q a := by
    simp [q,splitLaw,ab,az]
    linarith
  have qb : q b = 0 := by simp [q,splitLaw,ab.symm,bz]
  have qz : d ≤ q z := by
    simp [q,splitLaw,az.symm,bz.symm]
    linarith
  have other (i : R) (ia : i ≠ a) (ib : i ≠ b) (iz : i ≠ z) : q i = p i := by
    simp [q,splitLaw,ia,ib,iz]
  have qp (i : R) : 0 ≤ q i := by
    by_cases ia : i = a
    · subst i; linarith
    by_cases ib : i = b
    · subst i; exact qb.ge
    by_cases iz : i = z
    · subst i; linarith
    exact (hp i).trans (other i ia ib iz).ge
  have qs : ∑ i, q i = 1 := by
    simp [q,splitLaw,Finset.sum_add_distrib,Finset.sum_sub_distrib,hs]
  have sub (i : R) (hi : 0 < q i) : 0 < p i := by
    by_cases ia : i = a
    · subst i; linarith
    by_cases ib : i = b
    · subst i; linarith
    by_cases iz : i = z
    · subst i; linarith
    exact hi.trans_le (other i ia ib iz).le
  exact ih q qp qs (shrink hn (hd.trans_le hb) qb sub) a z az qa qz

omit [Fintype R] in
private theorem split_grid {r : ℕ} (g : ∀ i, OnGrid r (p i)) (i : R) :
    OnGrid r (splitLaw p a b z i) := by
  unfold splitLaw
  refine ((g i |>.add ?_).sub ?_).add ?_
  · split
    · exact g a
    exact OnGrid.zero _
  · split
    · exact g b
    exact OnGrid.zero _
  · split
    · exact (g b).sub (g a)
    exact OnGrid.zero _

private theorem many (ih : Uniform order n C d) (hd : 0 < d)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hn : (supp p).card ≤ n+1)
    (size : 2 < (supp p).card) (large : ∀ i ∈ supp p, d ≤ p i) :
    Short order (1+2*C+2*C) p := by
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image (supp p) p (Finset.card_pos.mp (by omega))
  have two : 1 < ((supp p).erase z).card := by
    rw [Finset.card_erase_of_mem hz]; omega
  obtain ⟨i,j,hi,hj,ij⟩ := Finset.one_lt_card_iff.mp two
  obtain ⟨iz,im⟩ := Finset.mem_erase.mp hi
  obtain ⟨jz,jm⟩ := Finset.mem_erase.mp hj
  have L := half ih hd hp hs hn ij iz jz (large i im) (large j jm) (hmax i im)
  have M := half ih hd hp hs hn ij.symm jz iz (large j jm) (large i im) (hmax j jm)
  have e : (fun x => (splitLaw p i j z x + splitLaw p j i z x)/2) = p := by
    funext x
    unfold splitLaw
    by_cases xz : x = z <;> simp only [xz,ite_true,ite_false] <;> ring
  intro r h rp bound g
  rw [← e]
  exact ((L r h rp bound (split_grid g)).mean (M r h rp bound (split_grid g))).mono
    (by rw [add_mul,add_mul,one_mul,mul_assoc]; omega)

private theorem binary_of_support (order : ExplicitOrder R) (m : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (size : (supp p).card ≤ 2)
    (ab : a ≠ b) (ha : 1/((m:ℝ)+8/3) ≤ p a) (hb : 1/((m:ℝ)+8/3) ≤ p b) :
    Short order (533+4*m) p := by
  have pair : ({a,b} : Finset R) = supp p := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      have pos : (0:ℝ) < 1/((m:ℝ)+8/3) := by positivity
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact mem.mpr (pos.trans_le ha)
      · exact mem.mpr (pos.trans_le hb)
    · simpa [ab] using size
  have other (i : R) (ia : i ≠ a) (ib : i ≠ b) : p i = 0 := by
    apply le_antisymm _ (hp i)
    by_contra! ht
    have := mem.mpr ht
    rw [← pair] at this
    simp [ia,ib] at this
  apply binary order m ab ha hb _ other
  have eq : (∑ i ∈ ({a,b} : Finset R), p i) = ∑ i, p i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ h =>
      other i (by rintro rfl; simp at h) (by rintro rfl; simp at h)
  simpa [ab] using eq.trans hs

private theorem uniform (order : ExplicitOrder R) (n : ℕ) (hc : 0 < c) :
    ∃ C : ℕ, Uniform order n C c := by
  induction n generalizing c with
  | zero =>
    refine ⟨0,fun p _ _ hn a _ _ ha _ => ?_⟩
    have := Finset.card_pos.mpr (show (supp p).Nonempty from ⟨a,mem.mpr (hc.trans_le ha)⟩)
    omega
  | succ n ih =>
    obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (lt_min (by linarith : (0:ℝ) < c/2)
      zero_lt_one) (by norm_num : (1:ℝ)/2 < 1)
    let d : ℝ := (1/2)^m
    have hd : 0 < d := by unfold d; positivity
    obtain ⟨dc,high⟩ := lt_min_iff.mp hm
    have small : 0 < d/4 := by positivity
    obtain ⟨C,bound⟩ := ih small
    obtain ⟨l,hl⟩ := exists_nat_gt (1/c)
    have low : 1/((l:ℝ)+8/3) ≤ c := by
      apply (div_le_iff₀ (by positivity : 0 < (l:ℝ)+8/3)).mpr
      linarith [(div_lt_iff₀ hc).mp hl]
    refine ⟨(533+4*l) + (1+2*C+2*C) + budget 1577 (C*(m+2)) m,
      fun p hp hs hn a b ab ha hb => ?_⟩
    by_cases tiny : ∃ z, 0 < p z ∧ p z ≤ d/4
    · obtain ⟨z,hz⟩ := tiny
      exact (sparse m hd high dc.le rfl bound hp hs hn ab ha hb hz).mono (by omega)
    by_cases size : 2 < (supp p).card
    · apply (many bound small hp hs hn size _).mono (by omega)
      exact fun i hi => (lt_of_not_ge fun h => tiny ⟨i,mem.mp hi,h⟩).le
    exact (binary_of_support order l hp hs (le_of_not_gt size) ab
      (low.trans ha) (low.trans hb)).mono (by omega)

/-- A uniform budget linear in the base-four length of any common denominator.
The constant depends only on the player set and the two-share lower bound. -/
theorem away_from_vertices (order : ExplicitOrder R) (hc : 0 < c) :
    ∃ C : ℕ, ∀ p : R → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      (∃ a b, a ≠ b ∧ c ≤ p a ∧ c ≤ p b) → Short order C p := by
  obtain ⟨C,h⟩ := uniform order (Fintype.card R) hc
  refine ⟨C,fun p hp hs hab => ?_⟩
  obtain ⟨i,j,ij,hi,hj⟩ := hab
  exact h p hp hs (Finset.card_le_univ _) i j ij hi hj

end Short
end KFOL.Rounds.Game.Size
