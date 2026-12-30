module

public import KFOL.Rounds.Predicates.Protocol

/-! # The deviation budget forces the announced equations

On either mismatch the securing deviations yield a strict surplus. At
equilibrium every positive-probability tuple must therefore be a match.
A win for the observer rules out the testing and quitting regime.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison

universe u
variable {U H V T : Type u} {o : U} {p : Stage U H V T}
variable {b : Reference U H V} {f : Tests U H V T}
variable [Fintype U] [DecidableEq U]

namespace Rules

variable (G : Rules o p b f)
include G

omit [Fintype U] in
theorem secure_normal (x : Tuple U H V T) (h : Normal x) (i : Actor U) :
    secure p b i x = ref b i x := by
  rcases i with _ | _ | i
  · exact ite_eq_right h.2
  · change response p B none x = ref b B x
    rw [G.quit,ite_eq_left h.1,ref,G.second]
  · exact G.spare x i h

omit [Fintype U] in
theorem average_signs (x : Tuple U H V T) (t : T) :
    response p A (some (t,true)) x + response p A (some (t,false)) x =
      secure p b A x + secure p b A x := by
  rw [G.check,G.check]
  change _ = (if x B = none then 1 / 4 else ref b A x) +
    (if x B = none then 1 / 4 else ref b A x)
  split <;> simp
  ring

theorem budget (x : Tuple U H V T) :
    1 ≤ ∑ i, secure p b i x ∧
      ((∑ i, secure p b i x) = 1 → Normal x ∨ Fallback x) := by
  have hs : (∑ i, secure p b i x) =
      (if x B = none then 1 / 4 else ref b A x) +
        ((if x A = none then 1 / 4 else 3 / 4) + ∑ i, response p (P i) none x) := by
    rw [Fintype.sum_option, Fintype.sum_option, ← G.quit]
    rfl
  have hp (i : U) : 0 ≤ response p (P i) none x := ENNReal.toReal_nonneg
  have hn : 0 ≤ ∑ i, response p (P i) none x := Finset.sum_nonneg (fun i _ => hp i)
  by_cases ha : x A = none
  · by_cases hb : x B = none
    · have ho : response p (P o) none x ≤ ∑ i, response p (P i) none x :=
        Finset.single_le_sum (f := fun i => response p (P i) none x)
          (fun i _ => hp i) (Finset.mem_univ o)
      rw [G.mismatch x ha hb] at ho
      rw [hs,ite_eq_left hb,ite_eq_left ha]
      exact ⟨by linarith,fun h => by linarith⟩
    · have h : Normal x := ⟨ha,hb⟩
      refine ⟨?_,fun _ => Or.inl h⟩
      simp only [G.secure_normal x h,ref,mass,le_refl]
  · by_cases hb : x B = none
    · rw [hs,ite_eq_left hb,ite_eq_right ha]
      exact ⟨by linarith,fun _ => Or.inr ⟨ha,hb⟩⟩
    · have hc : 1 / 2 ≤ ref b A x := G.first _
      rw [hs,ite_eq_right hb,ite_eq_right ha]
      exact ⟨by linarith,fun h => by linarith⟩

variable [Fintype H] [Fintype V] [Fintype T]
variable {σ : Strategy U H V T}

theorem secure_le (hs : Stable (players U) p σ) (t : T) (i : Actor U) :
    expect (independentProduct σ) (secure p b i) ≤ weights (outcome p σ) i := by
  rcases i with _ | _ | i
  · have he : value p σ A (some (t,true)) + value p σ A (some (t,false)) =
        expect (independentProduct σ) (secure p b A) +
        expect (independentProduct σ) (secure p b A) := by
      unfold value gain
      rw [← mean_add, ← mean_add]
      exact expect_congr_on_support fun x _ => G.average_signs x t
    have h1 : value p σ A (some (t,true)) ≤ weights (outcome p σ) A := pure_le σ hs _ _
    have h2 : value p σ A (some (t,false)) ≤ weights (outcome p σ) A := pure_le σ hs _ _
    change _ ≤ weights (outcome p σ) A
    linarith
  · exact pure_le σ hs B none
  · exact pure_le σ hs (P i) none

theorem audit (hs : Stable (players U) p σ) (hn : Agree σ)
    (he : weights (outcome p σ) A = benchmark b σ A) : Pass f σ := by
  intro t
  have h (s : Bool) :
      (expect (independentProduct σ) fun x => ref b A x + (if s then f t x else -f t x))
        ≤ benchmark b σ A := by
    refine le_trans ?_ ((pure_le σ hs A (some (t,s))).trans he.le)
    exact (expect_congr_on_support (fun x hx =>
      ((G.check x t s).trans (ite_eq_right (hn x hx).2)).symm)).le
  have hp := h true
  have hm := h false
  simp only [ite_true, Bool.false_eq_true, ite_false, mean_add, expect_neg, benchmark] at hp hm
  linarith

/-- On acceptance with correct tests, indifference of the other players
suffices. The checker's benchmark follows by conservation of the prize. -/
theorem complete (hn : Agree σ) (ha : Pass f σ)
    (ho : ∀ i, i ≠ A → ∀ a, value p σ i a = benchmark b σ i) :
    Stable (players U) p σ ∧ ∀ i, weights (outcome p σ) i = benchmark b σ i := by
  have hrest (i : Actor U) (hi : i ≠ A) : weights (outcome p σ) i = benchmark b σ i := by
    refine (expected_gain (players U) p σ i).symm.trans ?_
    exact (expect_congr_on_support (fun a _ => ho i hi a)).trans (expect_constant _ _)
  have hA : weights (outcome p σ) A = benchmark b σ A := by
    have ht := (mass (outcome p σ)).trans (benchmark_sum b σ).symm
    rw [Fintype.sum_option,Fintype.sum_option (benchmark b σ)] at ht
    have h' (i : Option U) : weights (outcome p σ) (some i) = benchmark b σ (some i) :=
      hrest _ (by simp [A])
    simp only [h', add_left_inj] at ht
    exact ht
  have hσ : σ A = PMF.pure none := by
    apply eq_pure
    intro a ha'
    obtain ⟨x,hx⟩ := (independentProduct σ).support_nonempty
    exact (Function.update_self ..).symm.trans (hn _ (support_replace σ hx A ha')).1
  have he (i : Actor U) (a : Menu U H V T i) : value p σ i a = benchmark b σ i := by
    by_cases hi : i = A
    · subst i
      rcases a with _ | ⟨t,s⟩
      · unfold value
        rw [gain_eq, ← hσ, Function.update_eq_self]
        exact hA
      · have ht : value p σ A (some (t,s)) =
            expect (independentProduct σ) fun x => ref b A x + (if s then f t x else -f t x) :=
          expect_congr_on_support fun x hx => (G.check x t s).trans (ite_eq_right (hn x hx).2)
        rw [ht]
        cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, mean_add, expect_neg,
          ha t, neg_zero, add_zero, benchmark]
    · exact ho i hi a
  constructor
  · exact (stable_iff_best ..).mpr fun i a _ c => ((he i c).trans (he i a).symm).le
  · intro i
    by_cases hi : i = A
    · exact hi.symm ▸ hA
    exact hrest i hi

variable [Nonempty T]

theorem sound (hs : Stable (players U) p σ) (hwin : 0 < weights (outcome p σ) (P o)) :
    Agree σ ∧ Pass f σ ∧ ∀ i, weights (outcome p σ) i = benchmark b σ i := by
  obtain ⟨t⟩ := ‹Nonempty T›
  obtain ⟨he,ht⟩ := tight σ (secure p b) (outcome p σ) (fun x => (G.budget x).1)
    (G.secure_le hs t)
  have hm : ∀ x ∈ (independentProduct σ).support, Normal x ∨ Fallback x :=
    fun x hx => (G.budget x).2 (ht x hx)
  have hw : ∃ x ∈ (independentProduct σ).support, Normal x := by
    by_contra! h
    have hz : weights (outcome p σ) (P o) = 0 := by
      rw [mean_table]
      exact (expect_congr_on_support (fun x hx => G.loses x
        ((hm x hx).resolve_left (h x hx)))).trans (expect_constant _ 0)
    exact hwin.ne' hz
  obtain ⟨x,hx,hg⟩ := hw
  have hn : Agree σ := by
    intro y hy
    refine (hm y hy).resolve_right ?_
    intro hbad
    have hr := support_replace σ hy A ((independentProduct_support_iff ..).mp hx A)
    rcases hm _ hr with good | bad
    · exact good.2 ((Function.update_of_ne (by simp [B,A] : (B : Actor U) ≠ A) _ _).trans hbad.2)
    · exact bad.1 ((Function.update_self ..).trans hg.1)
  have hh (i : Actor U) : weights (outcome p σ) i = benchmark b σ i :=
    (he i).symm.trans (expect_congr_on_support fun y hy => G.secure_normal y (hn y hy) i)
  exact ⟨hn,G.audit hs hn (hh A),hh⟩

end Rules

end KFOL.Rounds.Game.Predicates
