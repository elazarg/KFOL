module

public import KFOL.Rounds.Filtering.Grid

/-! # Recovering the selected subset from a filtered equilibrium set -/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering.Grid
open GameTheory.Math.Probability Precision
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [DecidableEq R] [Fintype R] {n : ℕ} {ε : ℝ}
variable (order : ExplicitOrder R) {i j k : R} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
variable {S T : Finset (Sym R n)} {B : Set (PMF R)}

omit [Fintype R] [DecidableEq R] in
private theorem difference {p q w : PMF R} (hp : Near ε p w) (hq : Near ε q w) (x : R) :
    weights p x - weights q x ≤ 2 * ε := by
  have a := hp {x}
  have b := hq {x}
  simp only [Finset.sum_singleton,abs_le] at a b
  linarith

private theorem units_le (i j : R) (fine : 2 * ε < 1 / (3 * (n : ℝ) + 4))
    {s t : Sym R n} {w : PMF R}
    (hs : Near ε (law order i j s) w) (ht : Near ε (law order i j t) w) (x : R) :
    units s x ≤ units t x := by
  have lt := (difference hs ht x).trans_lt fine
  rw [weights_law,weights_law,← sub_div,div_lt_div_iff_of_pos_right (by positivity)] at lt
  have le : (units s x : ℝ) < (units t x : ℝ) + 1 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast le)

include ij ik jk

/-- The filtered family embeds the order of subsets. -/
theorem family_subset_iff :
    (family order i j k S).sequentialValues order ⊆
      (family order i j k T).sequentialValues order ↔ S ⊆ T := by
  constructor
  · intro h t ht
    exact (family_mem order ij ik jk T t).mp (h ((family_mem order ij ik jk S t).mpr ht))
  · intro h
    rw [family_values order ij ik jk,family_values order ij ik jk]
    rintro w (rfl | ⟨t,ht,rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨t,h ht,rfl⟩

private theorem tracks_subset (fine : 2 * ε < 1 / (3 * (n : ℝ) + 4))
    (hs : Tracks ε ((family order i j k S).sequentialValues order) B)
    (ht : Tracks ε ((family order i j k T).sequentialValues order) B) : S ⊆ T := by
  intro s mem
  obtain ⟨w,hw,sw⟩ := hs.1 _ ((family_mem order ij ik jk S s).mpr mem)
  obtain ⟨q,hq,qw⟩ := ht.2 w hw
  rw [family_values order ij ik jk] at hq
  rcases hq with rfl | ⟨t,memT,rfl⟩
  · have near := (difference sw qw j).trans_lt fine
    rw [fallback_zero order ij jk] at near
    linarith [(bounds order ij s j (.inr rfl)).1,cap_pos n]
  have eq : s = t := Sym.ext (Multiset.ext.mpr fun x =>
    le_antisymm (units_le order i j fine sw qw x) (units_le order i j fine qw sw x))
  exact eq.symm ▸ memT

/-- Accuracy below half a grid step determines the selected subset. -/
theorem tracks_unique (fine : 2 * ε < 1 / (3 * (n : ℝ) + 4))
    (hs : Tracks ε ((family order i j k S).sequentialValues order) B)
    (ht : Tracks ε ((family order i j k T).sequentialValues order) B) : S = T :=
  Finset.Subset.antisymm (tracks_subset order ij ik jk fine hs ht)
    (tracks_subset order ij ik jk fine ht hs)

end KFOL.Rounds.Game.Filtering.Grid
