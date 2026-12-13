module

public import KFOL.Rounds.PairExperiment

/-! # Public choices cannot detect missing interior laws

Interior is taken inside the affine hyperplane of mass one. A ray from
a tied rival through a missing point ends at a law that is still present.
Changing the mixing probability then recovers the entire tied segment.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Public
open GameTheory.Math.Probability
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] {A B : Set (PMF R)}

/-- B contains the relative boundary of A, with A assumed compact separately. -/
structure Covers (A B : Set (PMF R)) : Prop where
  sub : B ⊆ A
  inside : ∀ p ∈ A, p ∉ B → ∃ U : Set (R → ℝ), IsOpen U ∧ weights p ∈ U ∧
    ∀ z ∈ U, ∑ i, z i = 1 → z ∈ weights '' A

theorem total (p : PMF R) : ∑ i, weights p i = 1 :=
  (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights p)).2

theorem Covers.ray (h : Covers A B) (hc : IsCompact (weights '' A))
    {p : PMF R} (hp : p ∈ A) (d : R → ℝ) (hd : ∑ i, d i = 0)
    (neg : ∃ i, d i < 0) :
    ∃ q ∈ B, ∃ t : ℝ, 0 ≤ t ∧ ∀ i, weights q i = weights p i + t * d i := by
  obtain ⟨i,hi⟩ := neg
  let f (t : ℝ) (j : R) := weights p j + t * d j
  have cf : Continuous f := continuous_pi fun _ =>
    continuous_const.add (continuous_id.mul continuous_const)
  have mass (t : ℝ) : ∑ j, f t j = 1 := by
    simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum, total, hd, mul_zero, add_zero]
  let M := weights p i / (-d i)
  have pos : 0 < -d i := neg_pos.mpr hi
  let S := Set.Icc 0 M ∩ f ⁻¹' (weights '' A)
  have compact : IsCompact S := isCompact_Icc.inter_right (hc.isClosed.preimage cf)
  have hz : (0 : ℝ) ∈ S :=
    ⟨⟨le_rfl, div_nonneg ENNReal.toReal_nonneg pos.le⟩, p,hp,by ext; simp [f]⟩
  obtain ⟨t,⟨⟨ht,_⟩,q,hq,eq⟩,last⟩ := compact.exists_isMaxOn ⟨0,hz⟩ continuousOn_id
  refine ⟨q,?_,t,ht,congrFun eq⟩
  by_contra bad
  obtain ⟨U,op,mem,inc⟩ := h.inside q hq bad
  rw [eq] at mem
  obtain ⟨δ,hδ,ball⟩ := Metric.isOpen_iff.mp (op.preimage cf) t mem
  let u := t + δ/2
  have lt : t < u := by unfold u; linarith
  have inU : f u ∈ U := ball (show u ∈ Metric.ball t δ by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr lt)]
    unfold u; linarith)
  have hu := inc _ inU (mass u)
  obtain ⟨r,hr,er⟩ := hu
  have nn : 0 ≤ f u i := by rw [← er]; exact ENNReal.toReal_nonneg
  have le : u ≤ M := by
    apply (le_div_iff₀ pos).mpr
    unfold f at nn
    linarith
  exact lt.not_ge (last (show u ∈ S from ⟨⟨ht.trans lt.le,le⟩,r,hr,er⟩))

variable [DecidableEq R]

theorem Covers.shift (h : Covers A B) (hc : IsCompact (weights '' A))
    {p : PMF R} (hp : p ∈ A) (i j : R) (ne : i ≠ j) :
    ∃ q ∈ B, weights q i ≤ weights p i ∧ weights p j ≤ weights q j := by
  let d (x : R) : ℝ := (if x = j then 1 else 0) - (if x = i then 1 else 0)
  obtain ⟨q,hq,t,ht,e⟩ := h.ray hc hp d (by simp [d,Finset.sum_sub_distrib])
    ⟨i,by simp [d,ne]⟩
  refine ⟨q,hq,?_,?_⟩
  · rw [e]; simp [d,ne,ht]
  · rw [e]; simp [d,ne.symm,ht]

omit [DecidableEq R] in
theorem Covers.extend (h : Covers A B) (hc : IsCompact (weights '' A))
    {p : PMF R} (hp : p ∈ A) {v : PMF R} (ne : p ≠ v) :
    ∃ q ∈ B, ∃ t : ℝ, 0 ≤ t ∧
      ∀ i, weights q i = weights p i + t * (weights p i - weights v i) := by
  apply h.ray hc hp (fun i => weights p i - weights v i)
  · rw [Finset.sum_sub_distrib,total,total,sub_self]
  by_contra! bad
  apply ne
  apply weights_injective
  funext i
  have le (x : R) := sub_nonneg.mp (bad x)
  apply le_antisymm _ (le i)
  by_contra! gt
  have := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => le j) ⟨i,Finset.mem_univ _,gt⟩
  rw [total,total] at this
  exact lt_irrefl _ this


variable (order : ExplicitOrder R) (K : 1 < Fintype.card R)

include K in
theorem Covers.winners (h : Covers A B) (hc : IsCompact (weights '' A)) :
    possibleWinners A = possibleWinners B := by
  ext o
  constructor
  · rintro ⟨p,hp,ho⟩
    obtain ⟨i,ne⟩ := Fintype.exists_ne_of_one_lt_card K o
    obtain ⟨q,hq,_,le⟩ := h.shift hc hp i o ne
    refine ⟨q,hq,fun e => ?_⟩
    have pos : 0 < weights p o := ENNReal.toReal_pos ho (p.apply_ne_top o)
    have := pos.trans_le le
    simp [weights,e] at this
  · rintro ⟨p,hp,ho⟩
    exact ⟨p,h.sub hp,ho⟩

variable {G H V : Game R}

include K in
theorem Covers.choice (h : Covers (G.sequentialValues order) (H.sequentialValues order))
    (x : R) (V : Game R) :
    Covers ((publicChoice x G V).sequentialValues order)
      ((publicChoice x H V).sequentialValues order) := by
  constructor
  · intro w hw
    obtain ⟨p,hp,v,hv,rest⟩ := (sequentialValues_publicChoice_iff x H V order w).mp hw
    exact (sequentialValues_publicChoice_iff x G V order w).mpr ⟨p,h.sub hp,v,hv,rest⟩
  intro w hw miss
  obtain ⟨p,hp,v,hv,a,ha,h1,hl,hr,e⟩ :=
    (sequentialValues_publicChoice_iff x G V order w).mp hw
  have hc := G.compact_sequentialValues order
  have side (le : weights p x ≤ weights v x) :
      v ∈ (publicChoice x H V).sequentialValues order := by
    obtain ⟨y,ne⟩ := Fintype.exists_ne_of_one_lt_card K x
    obtain ⟨q,hq,l,_⟩ := h.shift hc hp x y ne.symm
    exact PairGate.right order hq hv (l.trans le)
  have gt : weights v x < weights p x := by
    by_contra! le
    apply miss
    by_cases az : a = 0
    · simp only [e,az,mix_zero]; exact side le
    by_cases same : p = v
    · have wv : w = v := by
        apply weights_injective
        funext i
        rw [e,same]; simp only [weights,mix_apply_toReal]; ring
      rw [wv]; exact side le
    have tie : weights p x = weights v x := le_antisymm le (hl (lt_of_le_of_ne ha (Ne.symm az)))
    obtain ⟨q,hq,t,ht,eq⟩ := h.extend hc hp same
    have qx : weights q x = weights v x := by rw [eq,tie]; ring
    have pos : 0 < 1+t := by linarith
    refine (sequentialValues_publicChoice_iff x H V order w).mpr
      ⟨q,hq,v,hv,a/(1+t),div_nonneg ha pos.le,(div_le_one pos).mpr (by linarith),
        fun _ => qx.ge,fun _ => qx.le,?_⟩
    apply weights_injective
    funext i
    rw [e]
    simp only [weights, mix_apply_toReal]
    have qi := eq i
    unfold weights at qi
    rw [qi]
    field_simp
    ring
  have ao : a = 1 := le_antisymm h1 (le_of_not_gt fun lt => gt.not_ge (hr lt))
  simp only [e,ao,mix_one] at miss ⊢
  have np : p ∉ H.sequentialValues order := fun mem =>
    miss (PairGate.keep order mem hv gt.le)
  obtain ⟨U,op,mem,inc⟩ := h.inside p hp np
  refine ⟨U ∩ {z | weights v x < z x},op.inter (isOpen_lt continuous_const (continuous_apply _)),
    ⟨mem,gt⟩,?_⟩
  rintro z ⟨hz,lt⟩ mass
  obtain ⟨q,hq,rfl⟩ := inc z hz mass
  exact ⟨q,PairGate.keep order hq hv (le_of_lt lt),rfl⟩

omit [DecidableEq R] in
theorem Covers.trans {C : Set (PMF R)} (h : Covers A B) (g : Covers B C) : Covers A C := by
  refine ⟨g.sub.trans h.sub,?_⟩
  intro p hp np
  by_cases b : p ∈ B
  · obtain ⟨U,op,mem,inc⟩ := g.inside p b np
    exact ⟨U,op,mem,fun z hz mass => Set.image_mono h.sub (inc z hz mass)⟩
  exact h.inside p hp b

theorem choice_swap (x : R) (G V : Game R) :
    (publicChoice x G V).sequentialValues order =
      (publicChoice x V G).sequentialValues order := by
  have sub (L M : Game R) : (publicChoice x L M).sequentialValues order ⊆
      (publicChoice x M L).sequentialValues order := by
    intro w hw
    obtain ⟨p,hp,v,hv,a,ha,h1,hl,hr,e⟩ :=
      (sequentialValues_publicChoice_iff x L M order w).mp hw
    refine (sequentialValues_publicChoice_iff x M L order w).mpr
      ⟨v,hv,p,hp,1-a,by linarith,by linarith,fun lt => hr (by linarith),
        fun lt => hl (by linarith),?_⟩
    apply weights_injective
    funext i
    rw [e]; simp only [weights,mix_apply_toReal]; ring
  exact Set.Subset.antisymm (sub G V) (sub V G)

/-- A context with arbitrary closed side branches and any finite number of
independent uses. Every decision above an occurrence must be public. -/
inductive Tests : (Game R → Game R) → Prop where
  | hole : Tests id
  | closed (V : Game R) : Tests (fun _ => V)
  | choice (x : R) {F L : Game R → Game R} (f : Tests F) (l : Tests L) :
      Tests (fun G => publicChoice x (F G) (L G))

include K in
theorem Covers.tests (h : Covers (G.sequentialValues order) (H.sequentialValues order))
    {F : Game R → Game R} (test : Tests F) :
    Covers ((F G).sequentialValues order) ((F H).sequentialValues order) := by
  induction test with
  | hole => exact h
  | closed => exact ⟨Set.Subset.rfl, fun p hp np => (np hp).elim⟩
  | @choice x F L _ _ f l =>
    apply (f.choice order K x (L G)).trans
    dsimp only
    rw [choice_swap order x (F H) (L G),choice_swap order x (F H) (L H)]
    exact l.choice order K x (F H)

end KFOL.Rounds.Game.Public
