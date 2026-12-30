module

public import KFOL.Rounds.Size.Grid
public import KFOL.Rounds.Size.Selection

/-! # Common denominators through a mixed stage

Write D for the product of the four cell denominators. The weight of
each cell uses two payoff differences, both omitting that cell. On
clearing the two mixing denominators, no cell denominator occurs more
than twice in any term. Thus D² clears every numerator.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory GameTheory.Math.Probability PairGate Scalar

namespace OnGrid

theorem neg {m : ℕ} {x : ℝ} (h : OnGrid m x) : OnGrid m (-x) := by
  simpa using (zero m).sub h

theorem cross {m n : ℕ} {x y : ℝ} (h : OnGrid m x) (g : OnGrid n y) :
    OnGrid (m*n) (x-y) := by
  apply OnGrid.sub _ (g.scale m)
  rw [mul_comm]; exact h.scale _

/-- A single denominator suffices for every coordinate of a vector
whose entries were divided by the same nonzero number. -/
theorem common {R : Type*} {m k : ℕ} {y : ℝ} {x : R → ℝ}
    (mp : 0 < m) (h : ∀ i, OnGrid m (x i)) (g : OnGrid m y)
    (ne : y ≠ 0) (cap : |y| ≤ k) :
    ∃ n : ℕ, 0 < n ∧ n ≤ m*k ∧ ∀ i, OnGrid n (x i/y) := by
  have pos := abs_pos.mpr ne
  have ga : OnGrid m |y| := by
    rcases lt_or_gt_of_ne ne with neg | pos
    · rw [abs_of_neg neg]; exact g.neg
    · rw [abs_of_pos pos]; exact g
  obtain ⟨n,e⟩ := ga.nat pos.le
  have p : (0:ℝ) < m := by exact_mod_cast mp
  have np : (0:ℝ) < n := e ▸ mul_pos p pos
  have nle : (n:ℝ) ≤ m*k := e ▸ mul_le_mul_of_nonneg_left cap p.le
  refine ⟨n,by exact_mod_cast np,by exact_mod_cast nle,fun i => ?_⟩
  rcases lt_or_gt_of_ne ne with neg | pos
  · rw [abs_of_neg neg] at e
    simpa using (h i).neg.ratio (neg_pos.mpr neg) e
  · rw [abs_of_pos pos] at e
    exact (h i).ratio pos e

end OnGrid

namespace Denominator

private theorem numerator {A B C D : ℕ} {p l r b α β γ δ : ℝ}
    (hp : OnGrid A p) (hl : OnGrid B l) (hr : OnGrid C r) (hb : OnGrid D b)
    (ha : OnGrid (D*B) α) (he : OnGrid (A*C) β)
    (hg : OnGrid (D*C) γ) (hd : OnGrid (A*B) δ) :
    OnGrid ((A*B*C*D)^2) (α*γ*p + β*γ*l + α*δ*r + β*δ*b) := by
  refine OnGrid.add (OnGrid.add (OnGrid.add ?_ ?_) ?_) ?_
  · convert ((ha.mul hg).mul hp).scale (A*B*C) using 1
    ring
  · convert ((he.mul hg).mul hl).scale (A*B*D) using 1
    ring
  · convert ((ha.mul hd).mul hr).scale (A*C*D) using 1
    ring
  · convert ((he.mul hd).mul hb).scale (B*C*D) using 1
    ring

private theorem mixed {p l r b x y α β γ δ : ℝ}
    (h : α+β ≠ 0) (g : γ+δ ≠ 0)
    (row : x = α/(α+β)) (col : y = γ/(γ+δ)) :
    eval x y p l r b = (α*γ*p + β*γ*l + α*δ*r + β*δ*b)/((α+β)*(γ+δ)) := by
  have row' : 1-x = β/(α+β) := by rw [row]; field_simp; ring
  have col' : 1-y = δ/(γ+δ) := by rw [col]; field_simp; ring
  unfold eval avg
  rw [row',col',row,col]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

universe u
variable {R : Type u} {i j : R} {q l r b : PMF R} {A B C D : ℕ}

private theorem height (q b l r : PMF R) (i : R) :
    |weights q i + weights b i - weights l i - weights r i| ≤ 2 := by
  have h (p : PMF R) : 0 ≤ weights p i := ENNReal.toReal_nonneg
  have e (p : PMF R) : weights p i ≤ 1 := pmf_toReal_apply_le_one p i
  rw [abs_le]
  constructor <;> linarith [h q,h b,h l,h r,e q,e b,e l,e r]

private theorem sum_grid {a b c d : ℝ}
    (ha : OnGrid A a) (hb : OnGrid B b) (hc : OnGrid C c) (hd : OnGrid D d) :
    OnGrid (A*B*C*D) (a+d-b-c) := by
  rw [show a+d-b-c = (a-b)-(c-d) by ring,mul_assoc (A*B)]
  exact (ha.cross hb).cross (hc.cross hd)

variable [Fintype R] [DecidableEq R] {ij : i ≠ j} {μ : Profile2 i j}

theorem stage (ap : 0 < A) (bp : 0 < B) (cp : 0 < C) (dp : 0 < D)
    (qg : ∀ z, OnGrid A (weights q z)) (lg : ∀ z, OnGrid B (weights l z))
    (rg : ∀ z, OnGrid C (weights r z)) (bg : ∀ z, OnGrid D (weights b z))
    (cyc : Alternates i j q l r b)
    (hn : IsNash (stageForm (binarySizes i j) (table i j ij q l r b)).mixed
      (euPreference (fun winner a => winnerPayoff id a winner)) μ) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 4*(A*B*C*D)^2 ∧ ∀ z,
      OnGrid n (weights ((independentProduct μ).bind (table i j ij q l r b)) z) := by
  let α := weights b j - weights l j
  let β := weights q j - weights r j
  let γ := weights b i - weights r i
  let δ := weights q i - weights l i
  have u : α+β = weights q j + weights b j - weights l j - weights r j := by
    unfold α β; ring
  have v : γ+δ = weights q i + weights b i - weights r i - weights l i := by
    unfold γ δ; ring
  have hu : α+β ≠ 0 := by rw [u]; exact cyc.col_ne
  have hv : γ+δ ≠ 0 := by rw [v]; exact cyc.row_ne
  obtain ⟨row,col⟩ := cyc.rates hn
  rw [← u] at row
  rw [← v] at col
  let f (z : R) :=
    α*γ*weights q z + β*γ*weights l z + α*δ*weights r z + β*δ*weights b z
  have grid (z : R) : OnGrid ((A*B*C*D)^2) (f z) :=
    numerator (qg z) (lg z) (rg z) (bg z) ((bg j).cross (lg j)) ((qg j).cross (rg j))
      ((bg i).cross (rg i)) ((qg i).cross (lg i))
  have den : OnGrid ((A*B*C*D)^2) ((α+β)*(γ+δ)) := by
    rw [pow_two,u,v]
    apply OnGrid.mul (sum_grid (qg j) (lg j) (rg j) (bg j))
    rw [sub_right_comm]
    exact sum_grid (qg i) (lg i) (rg i) (bg i)
  have cap : |(α+β)*(γ+δ)| ≤ ((4:ℕ):ℝ) := by
    rw [abs_mul,u,v]
    have le := mul_le_mul (height q b l r j) (height q b r l i) (abs_nonneg _) (by norm_num)
    norm_num at le ⊢
    exact le
  obtain ⟨n,np,le,g⟩ := OnGrid.common (by positivity) grid den (mul_ne_zero hu hv) cap
  refine ⟨n,np,by rw [mul_comm]; exact le,fun z => ?_⟩
  rw [coordinate,mixed hu hv row col]
  exact g z

omit [Fintype R] [DecidableEq R] in
/-- At either active player, the determinant formula only needs the
four child denominators for that coordinate. -/
theorem active (ap : 0 < A) (bp : 0 < B) (cp : 0 < C) (dp : 0 < D)
    (qg : OnGrid A (weights q i)) (lg : OnGrid B (weights l i))
    (rg : OnGrid C (weights r i)) (bg : OnGrid D (weights b i))
    (x y : ℝ)
    (ne : weights q i + weights b i - weights r i - weights l i ≠ 0)
    (t : avg y (weights q i) (weights r i) = avg y (weights l i) (weights b i)) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 2*(A*B*C*D) ∧
      OnGrid n (eval x y (weights q i) (weights l i) (weights r i) (weights b i)) := by
  let den := weights q i + weights b i - weights r i - weights l i
  let num := weights q i * weights b i - weights r i * weights l i
  have g : OnGrid (A*B*C*D) den := by
    unfold den
    rw [sub_right_comm]
    exact sum_grid qg lg rg bg
  have e : OnGrid (A*B*C*D) num := by
    convert (qg.mul bg).cross (rg.mul lg) using 1
    ring
  have eq : eval x y (weights q i) (weights l i) (weights r i) (weights b i) = num/den := by
    rw [eval,← t,show ∀ x y, avg x y y = y by intros; unfold avg; ring]
    apply (eq_div_iff ne).mpr
    unfold num
    unfold avg at t ⊢
    linear_combination (weights q i-weights r i) * t
  have cap : |den| ≤ ((2:ℕ):ℝ) := by simpa [den] using height q b r l i
  obtain ⟨n,np,le,h⟩ := OnGrid.common (by positivity) (fun _ : Unit => e) g ne cap
  exact ⟨n,np,by rw [mul_comm]; exact le,by rw [eq]; exact h ()⟩

/-- For two players the determinant formula saves the second denominator.
The two factors in each product come from different cells. -/
theorem binary_stage (card : Fintype.card R ≤ 2)
    (ap : 0 < A) (bp : 0 < B) (cp : 0 < C) (dp : 0 < D)
    (qg : ∀ z, OnGrid A (weights q z)) (lg : ∀ z, OnGrid B (weights l z))
    (rg : ∀ z, OnGrid C (weights r z)) (bg : ∀ z, OnGrid D (weights b z))
    (cyc : Alternates i j q l r b)
    (hn : IsNash (stageForm (binarySizes i j) (table i j ij q l r b)).mixed
      (euPreference (fun winner a => winnerPayoff id a winner)) μ) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 2*(A*B*C*D) ∧ ∀ z,
      OnGrid n (weights ((independentProduct μ).bind (table i j ij q l r b)) z) := by
  let p := (independentProduct μ).bind (table i j ij q l r b)
  obtain ⟨row,col⟩ := best_responses hn
  obtain ⟨n,np,le,h⟩ := active ap bp cp dp (qg i) (lg i) (rg i) (bg i)
    (zeroProbability μ i) (zeroProbability μ j) cyc.row_ne (cyc.indifferent row col).1
  have hit : OnGrid n (weights p i) := by unfold p; rw [coordinate]; exact h
  have all : ({i,j} : Finset R) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa [ij] using card)
  have total : weights p i + weights p j = 1 := by
    have h : ∑ x, weights p x = 1 :=
      (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights p)).2
    rw [← all,Finset.sum_pair ij] at h
    exact h
  refine ⟨n,np,le,fun z => ?_⟩
  change OnGrid n (weights p z)
  have hz := Finset.mem_univ z
  rw [← all,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact hit
  · rw [show weights p z = 1-weights p i by linarith]
    exact hit.flip

end Denominator
end KFOL.Rounds.Game.Size
