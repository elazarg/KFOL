module

public import KFOL.Rounds.Filtering.Edges

/-! # Pure cells witnessing vertex outcomes

A joint action in the support of an equilibrium with a certain
winner also gives that winner at a pure equilibrium. Every player
who loses gets zero after every unilateral deviation from the cell.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering.Vertices
open GameTheory GameTheory.Math.Probability

universe u
variable {R : Type u} {s : R → ℕ} {i j w : R}

structure Corner (A : Cell s → Set (PMF R)) (i j w : R)
    (p : Cell s → PMF R) (a : Cell s) : Prop where
  legal : ∀ c, p c ∈ A c
  win : p a = PMF.pure w
  zero : ∀ c, c i = a i → p c j = 0
  optimal : ∀ c, c j = a j → (p c i).toReal ≤ (p a i).toReal

variable [Fintype R] [DecidableEq R] {p : Cell s → PMF R} {μ : Plan s}
variable {A : Cell s → Set (PMF R)} {a : Cell s}

private theorem no_prize (pair : Pair s i j) (hn : Best p μ)
    (win : play p μ = PMF.pure w) (jw : j ≠ w)
    (support : a ∈ (independentProduct μ).support) (c : Cell s) (row : c i = a i) :
    p c j = 0 := by
  by_contra ne
  let ν := Function.update μ j (PMF.pure (c j))
  have supported : c ∈ (independentProduct ν).support := by
    apply (independentProduct_support_iff _ _).mpr
    intro x
    by_cases xj : x = j
    · subst x; simp [ν]
    have eq : c x = a x := by
      by_cases xi : x = i
      · subst x; exact row
      apply Fin.ext
      have := pair.2 x xi xj
      have := (a x).isLt
      have := (c x).isLt
      omega
    simpa [ν,xj,eq] using (independentProduct_support_iff _ _).mp support x
  have positive : j ∈ (play p ν).support :=
    (PMF.mem_support_bind_iff _ _ _).mpr ⟨c,supported,ne⟩
  have h : (play p ν j).toReal ≤ (play p μ j).toReal := hn j _
  rw [win,PMF.pure_apply_of_ne _ _ jw,ENNReal.toReal_zero] at h
  exact (ENNReal.toReal_pos positive ((play p ν).apply_ne_top j)).not_ge h

theorem corner (pair : Pair s i j) (jw : j ≠ w) (member : PMF.pure w ∈ roundOperator s A) :
    ∃ p a, Corner A i j w p a := by
  obtain ⟨p,hp,μ,hn,win⟩ := member
  change Plan s at μ
  have best := (best_iff p μ).mp hn
  have eq : play p μ = PMF.pure w := win.symm
  obtain ⟨a,ha⟩ := (independentProduct μ).support_nonempty
  have law : p a = PMF.pure w := by
    apply pmf_eq_pure_of_support_subset_singleton
    intro x hx
    have mem : x ∈ (play p μ).support :=
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨a,ha,hx⟩
    simpa [eq] using mem
  refine ⟨p,a,hp,law,no_prize pair best eq jw ha,fun c hc => ?_⟩
  by_cases iw : i = w
  · rw [law,← iw,PMF.pure_apply_self,ENNReal.toReal_one]
    exact pmf_toReal_apply_le_one _ _
  rw [no_prize pair.symm best eq iw ha c hc,ENNReal.toReal_zero]
  exact ENNReal.toReal_nonneg

end KFOL.Rounds.Game.Filtering.Vertices
