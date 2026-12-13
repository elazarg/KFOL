module

public import KFOL.Rounds.Precision

/-! # Encoding a family of forced laws by two-player coordination

The child at 00 may already have many equilibrium laws. The child at
11 is a new lottery. Mismatches pay a third player. A law paying both
decision makers more than half the common cap is inherited unchanged.
-/
@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Precision

open GameTheory GameTheory.Math.Probability PairGate Scalar
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

private theorem pure_of_high {x y a b M : ℝ}
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (_hM : 0 ≤ M) (ha : a ≤ M) (hb : b ≤ M)
    (left : eval 1 y a 0 0 b ≤ eval x y a 0 0 b)
    (right : eval 0 y a 0 0 b ≤ eval x y a 0 0 b)
    (high : M/2 < eval x y a 0 0 b) : x = 0 ∨ x = 1 := by
  let u := y*a
  let v := (1-y)*b
  have e : eval x y a 0 0 b = x*u + (1-x)*v := by simp [u,v,eval,avg]
  rw [e] at left right high
  simp only [eval,avg,one_mul,sub_self,zero_mul,mul_zero,add_zero,sub_zero,zero_add] at left right
  change u ≤ _ at left
  change v ≤ _ at right
  by_contra! bad
  have xp := lt_of_le_of_ne x0 (Ne.symm bad.1)
  have xm := lt_of_le_of_ne x1 bad.2
  have eq : u = v := by
    rcases lt_trichotomy u v with h|h|h
    · linarith only [right,mul_lt_mul_of_pos_left h xp]
    · exact h
    · linarith only [left,mul_lt_mul_of_pos_left h (sub_pos.mpr xm)]
  have le : u + v ≤ M := by
    unfold u v
    linarith [mul_le_mul_of_nonneg_left ha y0,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr y1)]
  rw [eq] at high
  linarith

private theorem cap {x y a b M : ℝ}
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (hM : 0 ≤ M) (ha : a ≤ M) (hb : b ≤ M) :
    eval x y a 0 0 b ≤ M := by
  have bound {t u v : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) (hu : u ≤ M) (hv : v ≤ M) :
      avg t u v ≤ M := by
    unfold avg
    linarith [mul_le_mul_of_nonneg_left hu h,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h')]
  exact bound x0 x1 (bound y0 y1 ha hM) (bound y0 y1 hM hb)

variable {i j k : R} {M : ℝ}

def Capped (i j : R) (M : ℝ) (p : PMF R) := weights p i ≤ M ∧ weights p j ≤ M

def High (i j : R) (M : ℝ) (p : PMF R) := M/2 < weights p i ∧ M/2 < weights p j

theorem diagonal_bound (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (hM : 0 ≤ M)
    (p q : PMF R) (hp : Capped i j M p) (hq : Capped i j M q) (μ : Profile2 i j)
    (nash : IsNash (stageForm (binarySizes i j)
      (table i j ij p (PMF.pure k) (PMF.pure k) q)).mixed
      (euPreference (fun winner a => winnerPayoff id a winner)) μ) :
    let w := (independentProduct μ).bind (table i j ij p (PMF.pure k) (PMF.pure k) q)
    Capped i j M w ∧ (High i j M w → w = p ∨ w = q) := by
  let f := table i j ij p (PMF.pure k) (PMF.pure k) q
  let w := (independentProduct μ).bind f
  have eq (ν : Profile2 i j) (a : R) : (((independentProduct ν).bind f) a).toReal =
      eval (zeroProbability ν i) (zeroProbability ν j) (weights p a)
        (weights (PMF.pure k) a) (weights (PMF.pure k) a) (weights q a) :=
    coordinate i j ij p _ _ q ν a
  have zi : weights (PMF.pure k) i = 0 := by simp [weights,ik]
  have zj : weights (PMF.pure k) j = 0 := by simp [weights,jk]
  have ei : weights w i = eval (zeroProbability μ i) (zeroProbability μ j)
      (weights p i) 0 0 (weights q i) := by simpa only [zi] using! eq μ i
  have ej : weights w j = eval (zeroProbability μ i) (zeroProbability μ j)
      (weights p j) 0 0 (weights q j) := by simpa only [zj] using! eq μ j
  have x0 : 0 ≤ zeroProbability μ i := ENNReal.toReal_nonneg
  have y0 : 0 ≤ zeroProbability μ j := ENNReal.toReal_nonneg
  have x1 : zeroProbability μ i ≤ 1 := pmf_toReal_apply_le_one _ _
  have y1 : zeroProbability μ j ≤ 1 := pmf_toReal_apply_le_one _ _
  change Capped i j M w ∧ (High i j M w → w = p ∨ w = q)
  refine ⟨⟨ei.trans_le (cap x0 x1 y0 y1 hM hp.1 hq.1),
    ej.trans_le (cap x0 x1 y0 y1 hM hp.2 hq.2)⟩,?_⟩
  rintro ⟨hi,hj⟩
  have hn := (Observed.stage_nash_iff _ f μ).mp nash
  have r0 := hn i (PMF.pure 0)
  have r1 := hn i (PMF.pure (oneAction i j i (Or.inl rfl)))
  have c0 := hn j (PMF.pure 0)
  have c1 := hn j (PMF.pure (oneAction i j j (Or.inr rfl)))
  simp only [eq,zeroProbability_update_zero,zeroProbability_update_one,zi,zj,
    zeroProbability_update_other i j i j ij.symm,
    zeroProbability_update_other i j j i ij] at r0 r1 c0 c1
  rw [ei] at hi
  rw [ej] at hj
  have row := pure_of_high x0 x1 y0 y1 hM hp.1 hq.1 r0 r1 hi
  rw [eval_swap,eval_swap (zeroProbability μ i) (zeroProbability μ j)] at c0 c1
  rw [eval_swap] at hj
  have col := pure_of_high y0 y1 x0 x1 hM hp.2 hq.2 c0 c1 hj
  rcases row with hx|hx <;> rcases col with hy|hy
  · right; apply weights_injective; funext a
    simpa only [hx,hy,eval,avg,zero_mul,zero_add,sub_zero,one_mul] using! eq μ a
  · simp [hx,hy,eval,avg] at hi; linarith
  · simp [hx,hy,eval,avg] at hi; linarith
  · left; apply weights_injective; funext a
    simpa only [hx,hy,eval,avg,one_mul,sub_self,zero_mul,add_zero] using! eq μ a


private theorem both_one (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (p q : PMF R) :
    ∃ μ : Profile2 i j, IsNash (stageForm (binarySizes i j)
      (table i j ij p (PMF.pure k) (PMF.pure k) q)).mixed
      (euPreference (fun winner a => winnerPayoff id a winner)) μ ∧
      (independentProduct μ).bind (table i j ij p (PMF.pure k) (PMF.pure k) q) = q := by
  let σ : Profile2 i j := fun a => PMF.pure (if h : a = i ∨ a = j then oneAction i j a h else 0)
  have bit (a : R) (ha : a = i ∨ a = j) : zeroProbability σ a = 0 := by
    simp [σ,ha,zeroProbability,PMF.pure_map,zeroBit,oneAction]
  have played : (independentProduct σ).bind
      (table i j ij p (PMF.pure k) (PMF.pure k) q) = q := by
    apply weights_injective
    funext a
    rw [coordinate,bit i (.inl rfl),bit j (.inr rfl)]
    simp [eval,avg]
  refine ⟨σ,(Observed.stage_nash_iff _ _ _).mpr ?_,played⟩
  intro a ν
  let μ : Profile2 i j := Function.update σ a ν
  change weights ((independentProduct μ).bind
    (table i j ij p (PMF.pure k) (PMF.pure k) q)) a ≤
      weights ((independentProduct σ).bind _) a
  rw [played,coordinate]
  have untouched (x : R) (hx : x = i ∨ x = j) (ne : x ≠ a) : zeroProbability μ x = 0 := by
    simp only [zeroProbability,μ,Function.update_of_ne ne]
    exact bit x hx
  have loss (x : R) : (1 - zeroProbability μ x) * weights q a ≤ weights q a :=
    mul_le_of_le_one_left ENNReal.toReal_nonneg (sub_le_self _ ENNReal.toReal_nonneg)
  by_cases ai : a = i
  · subst a
    rw [untouched j (.inr rfl) ij.symm]
    simpa [weights,ik,eval,avg] using loss i
  by_cases aj : a = j
  · subst a
    rw [untouched i (.inl rfl) ij]
    simpa [weights,jk,eval,avg] using loss j
  rw [untouched i (.inl rfl) (Ne.symm ai),untouched j (.inr rfl) (Ne.symm aj)]
  simp [eval,avg]

variable (order : ExplicitOrder R)

/-- Any subset of a finite family of tickets can be read back exactly
above half the cap. The empty subset uses a single losing leaf. -/
theorem encode {I : Type*} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hM : 0 ≤ M) (v : I → PMF R)
    (tickets : ∀ a, ∃ G : Game R, small G ∧ G.sequentialValues order = {v a})
    (caps : ∀ a, Capped i j M (v a)) (S : Finset I) :
    ∃ G : Game R, small G ∧ (∀ a ∈ S, v a ∈ G.sequentialValues order) ∧
      ∀ w ∈ G.sequentialValues order, Capped i j M w ∧
        (High i j M w → ∃ a ∈ S, w = v a) := by
  classical
  have zi : weights (PMF.pure k) i = 0 := by simp [weights,ik]
  have zj : weights (PMF.pure k) j = 0 := by simp [weights,jk]
  have leaf : (Game.leaf k).sequentialValues order = {PMF.pure k} := sequentialValues_leaf _ _
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨.leaf k,trivial,by simp,?_⟩
    rw [leaf]
    rintro w rfl
    exact ⟨⟨zi.le.trans hM,zj.le.trans hM⟩,fun h => by
      have := h.1
      linarith⟩
  | @insert a S _ ih =>
    obtain ⟨G,smallG,inc,bound⟩ := ih
    obtain ⟨H,smallH,unique⟩ := tickets a
    have law := gate_values i j ij G (.leaf k) (.leaf k) H order
      (PMF.pure k) (PMF.pure k) (v a) leaf leaf unique
    refine ⟨gate i j G (.leaf k) (.leaf k) H,small_gate i j smallG trivial trivial smallH,?_,?_⟩
    · intro b hb
      apply (law _).mpr
      rcases Finset.mem_insert.mp hb with rfl|old
      · obtain ⟨p,hp⟩ := G.sequentialValues_nonempty order
        obtain ⟨μ,hn,eq⟩ := both_one ij ik jk p (v b)
        exact ⟨p,hp,μ,hn,eq.symm⟩
      obtain ⟨hn,eq⟩ := complete i j ij (v b) (PMF.pure k) (PMF.pure k) (v a)
        (zi.le.trans ENNReal.toReal_nonneg) (zj.le.trans ENNReal.toReal_nonneg)
      exact ⟨_,inc b old,_,hn,eq.symm⟩
    intro w hw
    obtain ⟨p,hp,μ,hn,rfl⟩ := (law w).mp hw
    obtain ⟨capP,inheritLaw⟩ := bound p hp
    obtain ⟨capW,pure⟩ := diagonal_bound ij ik jk hM p (v a) capP (caps a) μ hn
    refine ⟨capW,fun high => ?_⟩
    rcases pure high with e|e
    · obtain ⟨b,hb,eq⟩ := inheritLaw (e ▸ high)
      exact ⟨b,Finset.mem_insert_of_mem hb,e.trans eq⟩
    exact ⟨a,Finset.mem_insert_self _ _,e⟩

end KFOL.Rounds.Game.Precision
