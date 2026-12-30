module

public import KFOL.Equational.Rooted.Diagonals
public import Mathlib.Data.Set.Card

/-! # One equation per symbol, with a minimum allowance of two -/

@[expose] public section

namespace KFOL.Equational.Rooted

universe u v

variable {σ : ℕ → Type u} {M : Type v} [(language σ).Structure M]

theorem upper [Finite (Op σ)] [Nonempty (Op σ)] {P : Product σ}
    (law : P.Laws M) (pres : Preserves P.port M) (fb : HasFiniteBasis σ M) :
    ∃ T : Theory σ, T.Finite ∧ IsBasis M T ∧ T.ncard ≤ max 2 (Nat.card (Op σ)) := by
  classical
  let _ := Fintype.ofFinite (Op σ)
  obtain ⟨T,fin,basis⟩ := fb
  obtain ⟨e,he,get⟩ := Product.combine.{u,v,u} law pres fin basis.models
  have hu (f : Op σ) : (unit f).Holds M := (holds_unit _).mpr (law.idem f.2)
  obtain ⟨f⟩ := ‹Nonempty (Op σ)›
  by_cases uniq : ∀ g : Op σ, g = f
  · let U : Theory σ := {e,unit f}
    have models : Models U M := by
      rintro a (rfl | a')
      · exact he
      · exact (Set.mem_singleton_iff.mp a').symm ▸ hu f
    refine ⟨U,(Set.finite_singleton _).insert _,replace_basis basis models ?_,?_⟩
    · intro N _ hN
      apply get N _ (hN e (by simp [U]))
      intro k a x
      change d (⟨k,a⟩ : Op σ) x = x
      rw [uniq ⟨k,a⟩]
      exact (holds_unit _).mp (hN (unit f) (by simp [U])) x
    · apply (Set.ncard_insert_le _ _).trans
      simp
  push Not at uniq
  obtain ⟨g,ne⟩ := uniq
  let rest := (Finset.univ.erase f).erase g
  let U : Theory σ := insert (packed f g e) (insert (double f g) (unit '' (rest : Set (Op σ))))
  have models : Models U M := by
    rintro a (hp | hd | ⟨z,_,rfl⟩)
    · rw [hp]
      exact (holds_packed law.idem _ _ _).mpr he
    · rw [hd]
      exact (holds_double _ _).mpr fun x => ((holds_unit f).mp (hu _) _).trans
        ((holds_unit g).mp (hu _) x)
    · exact hu z
  refine ⟨U,(((rest.finite_toSet).image unit).insert _).insert _,
    replace_basis basis models ?_,?_⟩
  · intro N _ hN
    have other : ∀ z, z ≠ f → z ≠ g → (unit z).Holds N := by
      intro z nf ng
      exact hN _ (.inr (.inr ⟨z,by simp [rest,nf,ng],rfl⟩))
    obtain ⟨idem,h⟩ := unpack (hN (double f g) (.inr (.inl rfl)))
      (hN (packed f g e) (.inl rfl)) other
    exact get N idem h
  · have h1 : (unit '' (rest : Set (Op σ))).ncard ≤ rest.card := by
      simpa only [Set.ncard_coe_finset] using
        (Set.ncard_image_le (f := unit) rest.finite_toSet)
    have h2 : rest.card + 2 = Nat.card (Op σ) := by
      have ha := Finset.card_erase_add_one (Finset.mem_univ f)
      have hb := Finset.card_erase_add_one (show g ∈ Finset.univ.erase f by simp [ne])
      rw [Finset.card_univ] at ha
      rw [Nat.card_eq_fintype_card]
      unfold rest
      omega
    have h3 := Set.ncard_insert_le (double f g) (unit '' (rest : Set (Op σ)))
    apply (Set.ncard_insert_le _ _).trans
    omega

end KFOL.Equational.Rooted
