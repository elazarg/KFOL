module

public import KFOL.Rounds.Size.Laws
public import KFOL.Rounds.Size.Threshold

/-! # Uniform-cost side lotteries for the threshold tests -/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

def reserve (R : Type u) [Fintype R] := 1/(128*(Fintype.card R:ℝ))

def Supply (order : ExplicitOrder R) (C : ℕ) :=
  ∀ p : R → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
    (∃ a b, a ≠ b ∧ reserve R ≤ p a ∧ reserve R ≤ p b) → Short order C p

namespace Supply

omit [DecidableEq R] in
theorem range (w : R) : 0 < reserve R ∧ reserve R ≤ 1/128 := by
  have card : 1 ≤ Fintype.card R := Fintype.card_pos_iff.mpr ⟨w⟩
  have kp : (1:ℝ) ≤ Fintype.card R := by exact_mod_cast card
  unfold reserve
  have pos : 0 < 128*(Fintype.card R:ℝ) := by linarith
  exact ⟨div_pos zero_lt_one pos,(div_le_iff₀ pos).mpr (by linarith)⟩

omit [DecidableEq R] in
theorem large {t : R → ℝ} {w : R} (a : Threshold t w) : 8*reserve R ≤ t w := by
  have card : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨w⟩
  have kp : (0:ℝ) < Fintype.card R := by exact_mod_cast card
  apply le_trans _ a.large.le
  unfold reserve
  field_simp
  norm_num

theorem existence (order : ExplicitOrder R) (w : R) : ∃ C : ℕ, Supply order C :=
  Short.away_from_vertices order (range w).1

variable {order : ExplicitOrder R} {C : ℕ} {a b z : R} {x y : ℝ} {m n : ℕ}

theorem pair (s : Supply order C) (ab : a ≠ b) (g : Height m x)
    (lo : reserve R ≤ x) (hi : reserve R ≤ 1-x) :
    ∃ L : Lottery order (C*(m+1)), weights L.law a = x ∧ weights L.law b = 1-x ∧
      ∀ i, i ≠ a → i ≠ b → weights L.law i = 0 := by
  let p (i : R) := if i = a then x else if i = b then 1-x else 0
  have pa : p a = x := by simp [p]
  have pb : p b = 1-x := by simp [p,ab.symm]
  have pos (i : R) : 0 ≤ p i := by
    unfold p
    split
    · exact (range a).1.le.trans lo
    split
    · exact (range a).1.le.trans hi
    exact le_rfl
  have sum : ∑ i, p i = 1 := by
    have eq : (∑ i ∈ ({a,b} : Finset R), p i) = ∑ i, p i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ h
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
      simp [p,h.1,h.2]
    rw [← eq]
    simp [pa,pb,ab]
  obtain ⟨r,rp,bound,hg⟩ := g
  have grid (i : R) : OnGrid r (p i) := by
    unfold p
    split
    · exact hg
    split
    · exact hg.flip
    exact OnGrid.zero _
  obtain ⟨L,e⟩ := s p pos sum ⟨a,b,ab,pa.symm ▸ lo,pb.symm ▸ hi⟩ r m rp bound grid
  exact ⟨L,(e a).trans pa,(e b).trans pb,fun i ia ib => by rw [e]; simp [p,ia,ib]⟩

theorem triple (s : Supply order C) (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z)
    (gx : Height m x) (gy : Height n y)
    (lo : reserve R ≤ x) (pos : 0 ≤ y) (hi : reserve R ≤ 1-x-y) :
    ∃ L : Lottery order (C*(m+n+1)), Pays L.law a b z x y (1-x-y) := by
  let p (i : R) := if i = a then x else if i = b then y else if i = z then 1-x-y else 0
  have pa : p a = x := by simp [p]
  have pb : p b = y := by simp [p,ab.symm]
  have pz : p z = 1-x-y := by simp [p,az.symm,bz.symm]
  have nonneg (i : R) : 0 ≤ p i := by
    unfold p
    split
    · exact (range a).1.le.trans lo
    split
    · exact pos
    split
    · exact (range a).1.le.trans hi
    exact le_rfl
  have sum : ∑ i, p i = 1 := by
    have eq : (∑ i ∈ ({a,b,z} : Finset R), p i) = ∑ i, p i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ h
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
      simp [p,h.1,h.2.1,h.2.2]
    rw [← eq]
    simp [pa,pb,pz,ab,az,bz]
  obtain ⟨r,rp,bound,g,h⟩ := gx.join gy
  have grid (i : R) : OnGrid r (p i) := by
    unfold p
    split
    · exact g
    split
    · exact h
    split
    · exact g.flip.sub h
    exact OnGrid.zero _
  obtain ⟨L,e⟩ := s p nonneg sum ⟨a,z,az,pa.symm ▸ lo,pz.symm ▸ hi⟩ r (m+n) rp bound grid
  exact ⟨L,(e a).trans pa,(e b).trans pb,(e z).trans pz,
    fun i ia ib iz => by rw [e]; simp [p,ia,ib,iz]⟩

end Supply
end KFOL.Rounds.Game.Size
