module

public import KFOL.Rounds.PairConstruction

/-! # Full abstraction by a single player's possible victory -/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.PairGate
open GameTheory.Math.Probability
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {Role : Type u} [Fintype Role] [DecidableEq Role]

/-- Raise the separating lower bounds sufficiently close to a target
law. Even when the target is a point mass, keep the last price below one. -/
theorem close_threshold (G : Game Role) (order : ExplicitOrder Role)
    (p : PMF Role) (miss : p ∉ G.sequentialValues order) :
    ∃ (t : Role → ℚ) (k : Role), (∀ a, 0 ≤ t a) ∧ ∑ a, t a ≤ 1 ∧
      2 * (1 - ∑ a, t a) < t k ∧ t k < 1 ∧
      (∀ a, (t a : ℝ) ≤ weights p a) ∧
      ∀ q ∈ G.sequentialValues order, ∃ a, weights q a < (t a : ℝ) := by
  obtain ⟨s,hs,⟨k,hk⟩,hm⟩ := G.separating_threshold_lt order p miss
  let n := (Fintype.card Role : ℝ)
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos_iff.mpr ⟨k⟩
  have hsk : (0:ℝ) < s k := by exact_mod_cast hk
  let d := (s k : ℝ)/(4*n)
  have hd : 0 < d := by unfold d; positivity
  have approx (a : Role) : ∃ r : ℚ, s a ≤ r ∧ r < 1 ∧
      (r : ℝ) ≤ weights p a ∧ weights p a - d < (r : ℝ) := by
    obtain ⟨u,hu,hu'⟩ := exists_rat_btwn (sub_lt_self (weights p a) hd)
    have hu1 : u < 1 := by
      have one : weights p a ≤ 1 := pmf_toReal_apply_le_one _ _
      exact_mod_cast hu'.trans_le one
    refine ⟨max (s a) u, le_max_left _ _, max_lt (hs a).2.2 hu1, ?_, ?_⟩
    · rw [Rat.cast_max]; exact max_le (hs a).2.1 hu'.le
    · rw [Rat.cast_max]; exact hu.trans_le (le_max_right _ _)
  choose t ht using approx
  have mass : ∑ a, weights p a = 1 :=
    (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights p)).2
  have tot : ∑ a, t a ≤ 1 := by
    have h := (Finset.sum_le_sum (s := Finset.univ)
      (fun a _ => (ht a).2.2.1)).trans mass.le
    exact_mod_cast h
  have gap : 2 * (1 - ∑ a, t a) < s k := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => (ht a).2.2.2.le)
    rw [Finset.sum_sub_distrib,mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
    have he : (Fintype.card Role : ℝ) * d = (s k : ℝ)/4 := by
      change n * ((s k : ℝ)/(4*n)) = _
      field_simp
    rw [he] at h
    have realGap : 2 * (1 - ∑ a, (t a : ℝ)) < (s k : ℝ) := by linarith
    exact_mod_cast realGap
  refine ⟨t,k,fun a => (hs a).1.trans (ht a).1,tot,gap.trans_le (ht k).1,(ht k).2.1,
    fun a => (ht a).2.2.1,?_⟩
  intro q hq
  obtain ⟨a,ha⟩ := hm q hq
  exact ⟨a,ha.trans_le (by exact_mod_cast (ht a).1)⟩

omit [DecidableEq Role] in
private theorem helpers (K : 3 ≤ Fintype.card Role) (k : Role) (p : PMF Role)
    (a : ℝ) (ha : a ≤ weights p k) :
    ∃ i j : Role, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ weights p i ≤ (1-a)/2 := by
  classical
  have many : 1 < (Finset.univ.erase k).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]; omega
  obtain ⟨i,j,hi,hj,ij⟩ := Finset.one_lt_card_iff.mp many
  have ik := (Finset.mem_erase.mp hi).1
  have jk := (Finset.mem_erase.mp hj).1
  have tot : ∑ x, weights p x = 1 :=
    (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights p)).2
  have bound := (Finset.sum_le_sum_of_subset_of_nonneg (f := weights p)
    (Finset.subset_univ ({i,j,k} : Finset Role)) (fun _ _ _ => ENNReal.toReal_nonneg)).trans tot.le
  simp only [Finset.sum_insert (by simp [ij,ik] : i ∉ ({j,k} : Finset Role)),
    Finset.sum_insert (by simp [jk] : j ∉ ({k} : Finset Role)),Finset.sum_singleton] at bound
  by_cases h : weights p i ≤ (1-a)/2
  · exact ⟨i,j,ij,ik,jk,h⟩
  · exact ⟨j,i,ij.symm,jk,ik,by linarith⟩


omit [DecidableEq Role] [Fintype Role] in
private theorem nonzero {p : PMF Role} {o : Role} (h : 0 < weights p o) : p o ≠ 0 := by
  intro e
  simp [weights,e] at h

omit [DecidableEq Role] [Fintype Role] in
private theorem vanish {p : PMF Role} {o : Role} (h : weights p o = 0) : p o = 0 := by
  exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (p.apply_ne_top o)

/-- Convert a share gap at a helper to a positive answer for any observer,
including one with zero payoff in the component. -/
private theorem transfer (order : ExplicitOrder Role) (G H : Game Role)
    (F : Game Role → Game Role) (hf : Experiment F)
    (i j k o : Role) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (p v : PMF Role) (hp : p ∈ (F G).sequentialValues order)
    (hv : (F H).sequentialValues order = {v}) (c : ℚ)
    (hc : 0 < c) (hc' : c ≤ 1) (low : weights p i ≤ (c : ℝ)/2)
    (high : weights v i = (c : ℝ)) (off : weights v j = 0) :
    ∃ E : Game Role → Game Role, Experiment E ∧
      o ∈ possibleWinners ((E G).sequentialValues order) ∧
      o ∉ possibleWinners ((E H).sequentialValues order) := by
  let u := 3*c/4
  let b := (1-u)/2
  let z := if o = i then j else o
  have zi : z ≠ i := by unfold z; split; exact ij.symm; assumption
  have hu : 0 < u := by unfold u; linarith
  have ub : u < 1 := by unfold u; linarith
  have hb : 0 < b := by unfold b; linarith
  let f (a : Role) := u * atom i a + b * atom j a + b * atom z a
  have part (a x : Role) : 0 ≤ atom a x := by simp [atom]; split <;> norm_num
  obtain ⟨U⟩ := realize order f (fun x => add_nonneg
    (add_nonneg (mul_nonneg hu.le (part i x)) (mul_nonneg hb.le (part j x)))
    (mul_nonneg hb.le (part z x))) (by
      simp only [f,Finset.sum_add_distrib,← Finset.mul_sum,atom_sum]
      unfold b; ring)
  have ui : weights U.law i = (u : ℝ) := by
    rw [U.pays]; simp [f,atom_ne ij,atom_ne zi.symm]
  have uj : (b : ℝ) ≤ weights U.law j := by
    rw [U.pays]
    exact_mod_cast (show b ≤ f j by
      simpa [f,atom_ne ij.symm] using mul_nonneg hb.le (part z j))
  have uo : U.law o ≠ 0 := by
    apply nonzero
    by_cases ho : o = i
    · rw [ho,ui]; exact_mod_cast hu
    rw [U.pays]
    have zo : z = o := by simp [z,ho]
    exact_mod_cast (show 0 < f o by
      rw [show f o = u * atom i o + b * atom j o + b * atom z o from rfl,zo,atom_self,mul_one]
      exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hu.le (part i o))
        (mul_nonneg hb.le (part j o))) hb)
  have lo : weights p i ≤ weights U.law i := by
    rw [ui]; apply low.trans
    exact_mod_cast (show c/2 ≤ u by unfold u; linarith)
  have hi : weights U.law i < weights v i := by
    rw [ui,high]
    exact_mod_cast (show u < c by unfold u; linarith)
  let E := fun A => publicChoice i (F A) U.game
  have hE : Experiment E := .extend i hf U.size
  by_cases oj : o = j
  · refine ⟨E,hE,⟨U.law,right order hp (by rw [U.unique]; rfl) lo,uo⟩,?_⟩
    have final : (E H).sequentialValues order = {v} := forced_left order hv U.unique hi
    rw [final,oj]
    rintro ⟨_,rfl,h⟩
    exact h (vanish off)
  let w := if o = i then k else i
  have wj : w ≠ j := by unfold w; split; exacts [jk.symm, ij]
  have wo : w ≠ o := by
    unfold w
    split
    · next h => rw [h]; exact ik.symm
    · next h => exact Ne.symm h
  obtain ⟨W⟩ := realize order (pair j w b) (pair_pos j w hb.le (by unfold b; linarith))
    (pair_sum j w b)
  have wpay : weights W.law j = (b : ℝ) := by
    rw [W.pays]; simp [pair,atom_ne wj.symm]
  have lost : W.law o = 0 := by
    apply vanish; rw [W.pays]; simp [pair,atom_ne oj,atom_ne wo.symm]
  refine ⟨fun A => publicChoice j (E A) W.game,.extend j hE W.size,?_⟩
  exact relay order i j o hp hv U.unique W.unique lo hi
    (by rw [off,wpay]; exact_mod_cast hb) (wpay.le.trans uj) uo lost

/-- A missing law supplies an actual experiment. No assumption of a
given payoff table, realizable exits or closed value set is required. -/
theorem separate (K : 3 ≤ Fintype.card Role) (order : ExplicitOrder Role)
    (G H : Game Role) (o : Role) (miss : ¬ G.sequentialValues order ⊆ H.sequentialValues order) :
    ∃ E : Game Role → Game Role, Experiment E ∧
      o ∈ possibleWinners ((E G).sequentialValues order) ∧
      o ∉ possibleWinners ((E H).sequentialValues order) := by
  obtain ⟨p,hp,bad⟩ := Set.not_subset.mp miss
  obtain ⟨t,k,pos,tot,gap,strict,below,exclude⟩ := close_threshold H order p bad
  obtain ⟨i,j,ij,ik,jk,low⟩ := helpers K k p _ (below k)
  obtain ⟨T,size,high,off⟩ := construct order t pos tot i j k ij ik jk gap
  exact transfer order G H T.run size i j k o ij ik jk p T.v (T.accept hp below)
    (T.reject exclude) (1-t k) (by linarith) (by linarith [pos k])
    (by push_cast; exact low) (by push_cast; exact high) off

end KFOL.Rounds.Game.PairGate

namespace KFOL.Rounds.Game
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {Role : Type u} [Fintype Role] [DecidableEq Role]

/-- Full abstraction with exactly one simultaneous pair on the one-hole path. -/
theorem sequentialValues_subset_iff_pair_experiments (K : 3 ≤ Fintype.card Role)
    (order : ExplicitOrder Role) (G H : Game Role) (o : Role) :
    G.sequentialValues order ⊆ H.sequentialValues order ↔
      ∀ E : Game Role → Game Role, PairGate.Experiment E →
        o ∈ possibleWinners ((E G).sequentialValues order) →
        o ∈ possibleWinners ((E H).sequentialValues order) := by
  constructor
  · intro h E he
    obtain ⟨C,_,fill⟩ := he.context
    rw [← fill, ← fill]
    exact fun a => possibleWinners_context_mono C order h a
  · intro obs
    by_contra miss
    obtain ⟨E,he,yes,no⟩ := PairGate.separate K order G H o miss
    exact no (obs E he yes)

/-- The same preorder in Boolean contexts, even with repeated holes. -/
theorem sequentialValues_subset_iff_boolean (K : 3 ≤ Fintype.card Role)
    (order : ExplicitOrder Role) (G H : Game Role) (o : Role) :
    G.sequentialValues order ⊆ H.sequentialValues order ↔
      ∀ C : Context Role, C.BooleanMenus →
        o ∈ possibleWinners ((C.fill G).sequentialValues order) →
        o ∈ possibleWinners ((C.fill H).sequentialValues order) := by
  constructor
  · exact fun h C _ a => possibleWinners_context_mono C order h a
  · intro obs
    apply (sequentialValues_subset_iff_pair_experiments K order G H o).mpr
    intro E he
    obtain ⟨C,hc,fill⟩ := he.context
    rw [← fill, ← fill]
    exact obs C hc

/-- A fixed observer sees equality of arbitrary games on any finite role
set with at least three players. The games can have unrestricted menus. -/
theorem sequentialValues_eq_iff_boolean (K : 3 ≤ Fintype.card Role)
    (order : ExplicitOrder Role) (G H : Game Role) (o : Role) :
    G.sequentialValues order = H.sequentialValues order ↔
      ∀ C : Context Role, C.BooleanMenus →
        (o ∈ possibleWinners ((C.fill G).sequentialValues order) ↔
        o ∈ possibleWinners ((C.fill H).sequentialValues order)) := by
  rw [Set.Subset.antisymm_iff, sequentialValues_subset_iff_boolean K order G H o,
    sequentialValues_subset_iff_boolean K order H G o]
  exact ⟨fun ⟨h,g⟩ C hc => ⟨h C hc,g C hc⟩,
    fun obs => ⟨fun C hc => (obs C hc).mp, fun C hc => (obs C hc).mpr⟩⟩

end KFOL.Rounds.Game
