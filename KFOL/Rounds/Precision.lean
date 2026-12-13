module

public import KFOL.Rounds.FullAbstraction
public import Mathlib.Data.Sym.Card

/-! # Reconstructing the SE value set from one fixed list of binary questions

The list is indexed by multisets of players of one fixed cardinality.
One unit reserved at a largest entry permits the same relay for all laws
in the cell, without knowing which of them the unknown game realizes.
-/
@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Precision

open GameTheory.Math.Probability PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u}

/-- Total variation at most ε, in its event formulation. -/
def Near (ε : ℝ) (p q : PMF R) : Prop :=
  ∀ S : Finset R, |(∑ i ∈ S, weights p i) - ∑ i ∈ S, weights q i| ≤ ε

/-- A two-sided Hausdorff bound with explicit witnesses on both sides. -/
def Tracks (ε : ℝ) (A B : Set (PMF R)) : Prop :=
  (∀ p ∈ A, ∃ q ∈ B, Near ε p q) ∧ (∀ q ∈ B, ∃ p ∈ A, Near ε p q)

variable [Fintype R]

theorem mass (p : PMF R) : ∑ i, weights p i = 1 :=
  (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights p)).2

theorem near_of_floor {t : R → ℚ} {p q : PMF R} (hp : ∀ i, (t i : ℝ) ≤ weights p i)
    (hq : ∀ i, (t i : ℝ) ≤ weights q i) :
    Near (1 - (↑(∑ i, t i) : ℝ)) p q := by
  intro S
  have bound (x y : PMF R) (hx : ∀ i, (t i : ℝ) ≤ weights x i)
      (hy : ∀ i, (t i : ℝ) ≤ weights y i) :
      (∑ i ∈ S, weights x i) - ∑ i ∈ S, weights y i ≤ 1 - (↑(∑ i, t i) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.sum_le_sum (s := S) (fun i _ => sub_le_sub_left (hy i) (weights x i))).trans
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => sub_nonneg.mpr (hx i))).trans
    rw [Finset.sum_sub_distrib,mass,Rat.cast_sum]
  exact abs_sub_le_iff.mpr ⟨bound p q hp hq,bound q p hq hp⟩

variable [DecidableEq R] {n : ℕ}

def units (s : Sym R n) (i : R) := (s : Multiset R).count i

theorem total (s : Sym R n) : ∑ i, units s i = n :=
  (Multiset.sum_count_eq_card (m := (s : Multiset R)) (fun i _ => Finset.mem_univ i)).trans s.2

theorem list_length (R : Type u) [Fintype R] [DecidableEq R] (n : ℕ) :
    Fintype.card (Sym R n) = (Fintype.card R + n - 1).choose n :=
  Sym.card_sym_eq_choose _

private theorem allocate (n : ℕ) (c : R → ℕ) (hc : n ≤ ∑ i, c i) :
    ∃ s : Sym R n, ∀ i, units s i ≤ c i := by
  induction n generalizing c with
  | zero => exact ⟨Sym.nil,by simp [units]⟩
  | succ n ih =>
    have pos : ∃ i, c i ≠ 0 := by
      by_contra! e
      simp [e] at hc
    obtain ⟨i,hi⟩ := pos
    let d (j : R) := c j - if i = j then 1 else 0
    have eq (j : R) : c j = d j + if i = j then 1 else 0 := by
      unfold d
      split
      · subst j; omega
      · simp
    have sum : ∑ j, c j = (∑ j, d j) + 1 := by
      simp_rw [eq]
      simp [Finset.sum_add_distrib]
    obtain ⟨s,hs⟩ := ih d (by omega)
    refine ⟨Sym.cons i s, fun j => ?_⟩
    rw [eq j]
    change Multiset.count j (i ::ₘ (s : Multiset R)) ≤ _
    simpa [units,Multiset.count_cons,eq_comm] using
      Nat.add_le_add_right (hs j) (if i = j then 1 else 0)

theorem round_down (p : PMF R) (n D : ℕ) (hd : n + Fintype.card R = D + 1)
    (pos : 0 < D) (ne : Nonempty R) :
    ∃ s : Sym R n, ∀ i, (units s i : ℝ) / D ≤ weights p i := by
  let c (i : R) := ⌊weights p i * D⌋₊
  have lt := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
    (fun i _ => Nat.lt_floor_add_one (weights p i * D))
  change (∑ i, weights p i * D) < ∑ i, ((c i : ℝ) + 1) at lt
  rw [← Finset.sum_mul,mass,one_mul,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one] at lt
  have large : D < (∑ i, c i) + Fintype.card R := by exact_mod_cast lt
  obtain ⟨s,hs⟩ := allocate n c (by omega)
  refine ⟨s, fun i => (div_le_iff₀ (by positivity : (0:ℝ) < D)).mpr ?_⟩
  exact (Nat.cast_le.mpr (hs i)).trans (Nat.floor_le
    (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)))


variable (order : ExplicitOrder R) (o : R)

def yes (E : Game R → Game R) (G : Game R) :=
  o ∈ possibleWinners ((E G).sequentialValues order)

/-- One question per allocation. Every input law that rounds to the
allocation gives a yes. Every yes warrants a nearby input law. -/
theorem cell (K : 3 ≤ Fintype.card R) (D : ℕ) (hd : n + Fintype.card R = D + 1)
    (big : (2 * Fintype.card R + 1) * Fintype.card R < n) (s : Sym R n) :
    ∃ (E : Game R → Game R) (q : PMF R), Experiment E ∧
      (∀ G : Game R, ∀ p ∈ G.sequentialValues order,
        (∀ i, (units s i : ℝ) / D ≤ weights p i) →
        yes order o E G ∧ Near ((Fintype.card R : ℝ) / D) p q) ∧
      (∀ G : Game R, yes order o E G →
        ∃ p ∈ G.sequentialValues order, Near ((Fintype.card R : ℝ) / D) p q) := by
  have hn : 0 < n := by omega
  have dpos : 0 < D := by omega
  have dp : (0:ℚ) < D := by exact_mod_cast dpos
  have dn : n ≤ D := by omega
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (units s)
    (show (Finset.univ : Finset R).Nonempty from ⟨o,Finset.mem_univ _⟩)
  have many : 2 * Fintype.card R + 1 < units s k := by
    by_contra! le
    have bound := Finset.sum_le_sum (s := Finset.univ)
      (fun i hi => (hk i hi).trans le)
    rw [total, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at bound
    exact big.not_ge bound
  have large : 2 * (Fintype.card R : ℚ) + 1 < units s k := by exact_mod_cast many
  have smaller : (units s k : ℚ) ≤ D := by
    exact_mod_cast (Finset.single_le_sum (f := units s) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)).trans ((total s).le.trans dn)
  let t (a : R) : ℚ := ((units s a : ℚ) - atom k a) / D
  have pos (a : R) : 0 ≤ t a := by
    apply div_nonneg _ dp.le
    by_cases e : a = k
    · rw [e,atom_self]; linarith [Nat.cast_nonneg (α := ℚ) (Fintype.card R)]
    rw [atom_ne e,sub_zero]; positivity
  have slack : 1 - ∑ a, t a = (Fintype.card R : ℚ) / D := by
    unfold t
    rw [← Finset.sum_div, Finset.sum_sub_distrib, atom_sum, ← Nat.cast_sum, total]
    have eq : (n : ℚ) + Fintype.card R = (D : ℚ) + 1 := by exact_mod_cast hd
    field_simp
    linarith
  have tot : ∑ a, t a ≤ 1 := sub_nonneg.mp (slack.ge.trans' (by positivity))
  have gap : 2 * (1 - ∑ a, t a) < t k := by
    rw [slack,show t k = ((units s k : ℚ)-1)/D by simp [t],← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right dp).mpr (by linarith)
  have largeSet : 1 < (Finset.univ.erase k).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]; omega
  obtain ⟨i,j,hi,hj,ij⟩ := Finset.one_lt_card_iff.mp largeSet
  have ik := (Finset.mem_erase.mp hi).1
  have jk := (Finset.mem_erase.mp hj).1
  obtain ⟨T,hT,high,off⟩ := construct order t pos tot i j k ij ik jk gap
  let u : ℚ := 1 - ((units s k : ℚ) - 1/2) / D
  have up : 0 < u := sub_pos.mpr ((div_lt_one dp).mpr (by linarith))
  have ub : u < 1 := sub_lt_self _ (div_pos (by
    linarith [Nat.cast_nonneg (α := ℚ) (Fintype.card R)]) dp)
  have lt : u < 1 - t k := by
    unfold u t
    rw [atom_self]
    exact sub_lt_sub_left ((div_lt_div_iff_of_pos_right dp).mpr (by linarith)) _
  obtain ⟨E,he,hit,fail⟩ := transfer order T.run hT i j k o ij ik jk T.v u up ub
    (by rw [high]; exact_mod_cast lt) off
  let f (a : R) : ℝ := (units s a : ℝ) / n
  have valid : f ∈ simplexWeights R := by
    apply mem_simplexWeights.mpr
    refine ⟨fun a => by unfold f; positivity,?_⟩
    unfold f
    rw [← Finset.sum_div, ← Nat.cast_sum, total,div_self (by positivity)]
  let q := PMF.ofSimplex valid
  have weak (a : R) : (t a : ℝ) ≤ (units s a : ℝ) / D := by
    have z : 0 ≤ atom k a := by simp [atom]; split <;> norm_num
    have le : t a ≤ (units s a : ℚ) / D :=
      div_le_div_of_nonneg_right (sub_le_self _ z) dp.le
    simpa using (show (t a : ℝ) ≤ (((units s a : ℚ) / D : ℚ) : ℝ) from Rat.cast_le.mpr le)
  have cover (p : PMF R) (hp : ∀ a, (t a : ℝ) ≤ weights p a) :
      Near ((Fintype.card R : ℝ) / D) p q := by
    have hq (a : R) : (t a : ℝ) ≤ weights q a := by
      rw [show weights q = f from PMF.ofSimplex_toReal valid]
      exact (weak a).trans (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (by exact_mod_cast dn))
    have eq : 1 - ((∑ a, t a : ℚ) : ℝ) = (Fintype.card R : ℝ) / D := by
      simpa only [Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_natCast] using
        congrArg (fun z : ℚ => (z : ℝ)) slack
    rw [← eq]
    exact near_of_floor hp hq
  refine ⟨E,q,he,?_,?_⟩
  · intro G p hp pass
    have good (a : R) := (weak a).trans (pass a)
    refine ⟨hit G p (T.accept hp good) ?_,cover p good⟩
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := weights p)
      (Finset.subset_univ ({i,k} : Finset R)) (fun _ _ _ => ENNReal.toReal_nonneg)
    rw [mass,Finset.sum_pair ik] at h
    have lo : 1 - (units s k : ℚ) / D ≤ u :=
      sub_le_sub_left (div_le_div_of_nonneg_right (sub_le_self _ (by norm_num)) dp.le) _
    apply le_trans _ (show (1:ℝ) - (units s k : ℝ)/D ≤ (u : ℝ) by
      simpa using (show ((1 - (units s k : ℚ) / D : ℚ) : ℝ) ≤ (u : ℝ) from Rat.cast_le.mpr lo))
    linarith [pass k]
  · intro G ok
    by_contra! bad
    apply fail G (T.reject _) ok
    intro p hp
    by_contra! good
    exact bad p hp (cover p good)


/-- All questions and output laws are chosen before seeing G. The answer
set is exactly the image of the affirmative indices under the decoder. -/
theorem reconstruct (K : 3 ≤ Fintype.card R) (n D : ℕ)
    (hd : n + Fintype.card R = D + 1) (big : (2 * Fintype.card R + 1) * Fintype.card R < n) :
    ∃ (E : Sym R n → Game R → Game R) (q : Sym R n → PMF R),
      (∀ s, Experiment (E s)) ∧
      ∀ G : Game R, Tracks ((Fintype.card R : ℝ) / D) (G.sequentialValues order)
        (q '' {s | yes order o (E s) G}) := by
  choose E q he good sound using cell order o K D hd big
  refine ⟨E,q,he,fun G => ⟨?_,?_⟩⟩
  · intro p hp
    obtain ⟨s,pass⟩ := round_down p n D hd (by omega) ⟨o⟩
    obtain ⟨ok,close⟩ := good s G p hp pass
    exact ⟨_,⟨s,ok,rfl⟩,close⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact sound s G hs

end KFOL.Rounds.Game.Precision
