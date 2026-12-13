module

public import KFOL.Rounds.Coordination
public import KFOL.Rounds.PointTests

/-! # A packing of actual games against arbitrary binary transcripts -/
@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Precision
open GameTheory.Math.Probability PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R] {n : ℕ}

omit [Fintype R] [DecidableEq R] in
private theorem coordinate_gap {p q r : PMF R} {ε : ℝ}
    (hp : Near ε p r) (hq : Near ε q r) (i : R) :
    weights p i - weights q i ≤ 2 * ε := by
  have a := hp {i}
  have b := hq {i}
  simp only [Finset.sum_singleton,abs_le] at a b
  linarith

/-- Only the two deciding players need a baseline. The mesh 1/(3n+4)
does not depend on the number of other players. -/
def point (i j : R) (s : Sym R n) (a : R) : ℚ :=
  ((units s a : ℚ) + (n+2) * (atom i a + atom j a)) / (3*n+4)

omit [Fintype R] in
theorem point_nonneg (i j : R) (s : Sym R n) (a : R) : 0 ≤ point i j s a := by
  have ha (b : R) : 0 ≤ atom b a := by simp [atom]; split <;> norm_num
  have hi := ha i
  have hj := ha j
  unfold point
  positivity

theorem point_mass (i j : R) (s : Sym R n) : ∑ a, point i j s a = 1 := by
  unfold point
  rw [← Finset.sum_div,Finset.sum_add_distrib,← Nat.cast_sum,total,← Finset.mul_sum,
      Finset.sum_add_distrib,atom_sum,atom_sum]
  field_simp
  ring

variable (order : ExplicitOrder R)

/-- Each subset of the fixed-weight grid gives a small-menu game. No one
estimate can be accurate on two members of this family. -/
theorem packing (K : 3 ≤ Fintype.card R) (n : ℕ) {ε : ℝ}
    (fine : 2 * ε < 1 / (3 * (n : ℝ) + 4)) :
    ∃ F : Finset (Sym R n) → Game R, (∀ S, small (F S)) ∧
      (∀ o : R, ∃ E : Sym R n → Game R → Game R, (∀ s, Experiment (E s)) ∧
        ∀ s S, yes order o (E s) (F S) ↔ s ∈ S) ∧
      ∀ S T B, Tracks ε ((F S).sequentialValues order) B →
        Tracks ε ((F T).sequentialValues order) B → S = T := by
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card R by omega)
  have many : 1 < (Finset.univ.erase k).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]; omega
  obtain ⟨i,j,hi,hj,ij⟩ := Finset.one_lt_card_iff.mp many
  have ik := (Finset.mem_erase.mp hi).1
  have jk := (Finset.mem_erase.mp hj).1
  let T (s : Sym R n) := (realize order (point i j s) (point_nonneg i j s)
    (point_mass i j s)).some
  let v (s : Sym R n) := (T s).law
  have tickets (s : Sym R n) : ∃ G : Game R, small G ∧ G.sequentialValues order = {v s} :=
    ⟨_,(T s).size,(T s).unique⟩
  let D : ℝ := 3 * (n : ℝ) + 4
  let M : ℝ := (2 * (n : ℝ) + 2) / D
  have dp : 0 < D := by unfold D; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have law (s : Sym R n) (a : R) :
      weights (v s) a = ((units s a : ℝ) + (n+2)*((atom i a : ℝ) + (atom j a : ℝ))) / D := by
    rw [show v s = (T s).law from rfl,(T s).pays]
    simp [point,D]
  have bounds (s : Sym R n) (a : R) (ha : a = i ∨ a = j) :
      M/2 + 1/D ≤ weights (v s) a ∧ weights (v s) a ≤ M := by
    have eq : (atom i a : ℝ) + (atom j a : ℝ) = 1 := by
      rcases ha with rfl|rfl <;> simp [atom,ij,ij.symm]
    have le : (units s a : ℝ) ≤ n := by
      exact_mod_cast (Finset.single_le_sum (f := units s) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a)).trans (total s).le
    rw [law,eq]
    unfold M
    constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α := ℝ) (units s a)]
  have caps (s : Sym R n) : Capped i j M (v s) :=
    ⟨(bounds s i (.inl rfl)).2,(bounds s j (.inr rfl)).2⟩
  choose F smallF inc spec using encode order ij ik jk hM v tickets caps
  refine ⟨F,smallF,?_,?_⟩
  · intro o
    choose E he hit using fun s => exact_point order K o (v s) (point i j s) (T s).pays
    refine ⟨E,he,fun s S => (hit s (F S)).trans ⟨?_,inc S s⟩⟩
    intro mem
    have high (a : R) (ha : a = i ∨ a = j) : M/2 < weights (v s) a :=
      (lt_add_of_pos_right _ (one_div_pos.mpr dp)).trans_le (bounds s a ha).1
    obtain ⟨t,ht,e⟩ := (spec S (v s) mem).2 ⟨high i (.inl rfl),high j (.inr rfl)⟩
    have st : s = t := by
      apply Sym.ext
      apply Multiset.ext.mpr
      intro a
      have eq := congrArg (fun p => weights p a) e
      change weights (v s) a = weights (v t) a at eq
      rw [law,law,div_left_inj₀ dp.ne',add_left_inj] at eq
      exact_mod_cast (show (units s a : ℝ) = units t a from eq)
    exact st.symm ▸ ht
  have sub (S U : Finset (Sym R n)) (B : Set (PMF R))
      (l : Tracks ε ((F S).sequentialValues order) B)
      (r : Tracks ε ((F U).sequentialValues order) B) : S ⊆ U := by
    intro s hs
    obtain ⟨p,hp,near⟩ := l.1 _ (inc S s hs)
    obtain ⟨q,hq,other⟩ := r.2 p hp
    have high (a : R) (ha : a = i ∨ a = j) : M/2 < weights q a := by
      have gap := coordinate_gap near other a
      have mesh : 2 * ε < 1/D := fine
      linarith [(bounds s a ha).1]
    obtain ⟨t,ht,eq⟩ := (spec U q hq).2 ⟨high i (.inl rfl),high j (.inr rfl)⟩
    rw [eq] at other
    have le (x y : Sym R n) (xnear : Near ε (v x) p) (ynear : Near ε (v y) p) (a : R) :
        units x a ≤ units y a := by
      have lt := (coordinate_gap xnear ynear a).trans_lt fine
      change _ < 1/D at lt
      rw [law,law,← sub_div,div_lt_div_iff_of_pos_right dp] at lt
      have h : (units x a : ℝ) < (units y a : ℝ) + 1 := by linarith
      exact Nat.le_of_lt_succ (by exact_mod_cast h)
    have st : s = t := Sym.ext (Multiset.ext.mpr fun a =>
      le_antisymm (le s t near other a) (le t s other near a))
    exact st.symm ▸ ht
  exact fun S U B l r => Finset.Subset.antisymm (sub S U B l r) (sub U S B r l)

/-- The transcript function may be completely arbitrary. Thus the bound
also covers adaptive questions and early stopping padded to the budget. -/
theorem queries (K : 3 ≤ Fintype.card R) (n : ℕ) {ε : ℝ}
    (fine : 2 * ε < 1 / (3 * (n : ℝ) + 4)) (b : ℕ)
    (transcript : Game R → Fin b → Bool) (decode : (Fin b → Bool) → Set (PMF R))
    (correct : ∀ G, small G → Tracks ε (G.sequentialValues order) (decode (transcript G))) :
    (Fintype.card R + n - 1).choose n ≤ b := by
  obtain ⟨F,size,_,unique⟩ := packing order K n fine
  have inj : Function.Injective (fun S => transcript (F S)) := by
    intro S T eq
    change transcript (F S) = transcript (F T) at eq
    exact unique S T _ (correct _ (size S)) (by rw [eq]; exact correct _ (size T))
  have card := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_finset,list_length,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin] at card
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp card


/-- Probability of meeting the two-sided tolerance, using an independent
random seed. Fixing it leaves a deterministic binary protocol. -/
def success {Seed : Type*} [Fintype Seed] {b : ℕ} (μ : PMF Seed) (ε : ℝ)
    (transcript : Seed → Game R → Fin b → Bool)
    (decode : Seed → (Fin b → Bool) → Set (PMF R)) (G : Game R) : ℝ := by
  classical
  exact ∑ z, if Tracks ε (G.sequentialValues order) (decode z (transcript z G))
    then weights μ z else 0

/-- Even randomized adaptive transcripts cannot save a bit at success
probability strictly above one half on every input. -/
theorem randomized (K : 3 ≤ Fintype.card R) (n : ℕ) {ε : ℝ}
    (fine : 2 * ε < 1 / (3 * (n : ℝ) + 4)) (b : ℕ)
    {Seed : Type*} [Fintype Seed] (μ : PMF Seed)
    (transcript : Seed → Game R → Fin b → Bool)
    (decode : Seed → (Fin b → Bool) → Set (PMF R))
    (correct : ∀ G, small G → 1/2 < success order μ ε transcript decode G) :
    (Fintype.card R + n - 1).choose n ≤ b := by
  classical
  obtain ⟨F,size,_,unique⟩ := packing order K n fine
  let I := Finset (Sym R n)
  let ok (z : Seed) (S : I) := Tracks ε ((F S).sequentialValues order)
    (decode z (transcript z (F S)))
  have bound (z : Seed) :
      (∑ S : I, if ok z S then weights μ z else 0) ≤ (2 : ℝ)^b * weights μ z := by
    let good := Finset.univ.filter (ok z)
    have inj : Set.InjOn (fun S => transcript z (F S)) ↑good := by
      intro S hs T ht eq
      have l := (Finset.mem_filter.mp hs).2
      have r := (Finset.mem_filter.mp ht).2
      unfold ok at l r
      change transcript z (F S) = transcript z (F T) at eq
      rw [eq] at l
      exact unique S T _ l r
    have card : good.card ≤ 2^b := by
      have h := Finset.card_le_univ (good.image (fun S => transcript z (F S)))
      rwa [Finset.card_image_of_injOn inj,Fintype.card_fun,Fintype.card_bool,
        Fintype.card_fin] at h
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) ENNReal.toReal_nonneg
  have lower := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
    (fun S _ => correct (F S) (size S))
  unfold success at lower
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)] at lower
  have both := lower.trans_le (Finset.sum_le_sum (s := Finset.univ) (fun z _ => bound z))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_finset,list_length,nsmul_eq_mul,
    ← Finset.mul_sum,mass,mul_one] at both
  by_contra! short
  have gap := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt short)
  rw [pow_succ] at gap
  have le : (2 : ℝ)^b * 2 ≤ 2^((Fintype.card R+n-1).choose n) := by exact_mod_cast gap
  push_cast at both
  linarith

end KFOL.Rounds.Game.Precision
