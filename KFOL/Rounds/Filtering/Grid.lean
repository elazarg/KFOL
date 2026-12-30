module

public import KFOL.Rounds.Filtering.Filter
public import KFOL.Rounds.Packing

/-! # Exact coordination and filtering on the packing grid

The grid and its denominator are those of the query lower bound. An explicit
binary coordination tree realizes every subset sum in the new coordinates.
One more public choice leaves only the selected points and the fixed fallback.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering.Grid

open GameTheory.Math.Probability PairGate Precision
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [DecidableEq R] [Fintype R]
variable {n : ℕ} (order : ExplicitOrder R) {i j k : R}

def cap (n : ℕ) : ℝ := (2 * (n : ℝ) + 2) / (3 * n + 4)

theorem cap_pos (n : ℕ) : 0 < cap n := by unfold cap; positivity

/-- The filter's offer is half a mesh step above half the cap. -/
def cut (n : ℕ) : ℚ := (2 * (n : ℚ) + 3) / (2 * (3 * n + 4))

theorem cut_bounds (n : ℕ) : 0 ≤ cut n ∧ cut n ≤ 1 := by
  unfold cut
  exact ⟨by positivity, (div_le_one (by positivity)).mpr
    (by linarith [Nat.cast_nonneg (α := ℚ) n])⟩

def ticket (i j : R) (s : Sym R n) : Ticket order (point i j s) :=
  (realize order (point i j s) (point_nonneg i j s) (point_mass i j s)).some

def law (i j : R) (s : Sym R n) : PMF R := (ticket order i j s).law

def fallback (i k : R) (n : ℕ) : Ticket order (pair i k (cut n)) :=
  (realize order _ (pair_pos i k (cut_bounds n).1 (cut_bounds n).2) (pair_sum i k _)).some

/-- The game before filtering. -/
def original (i j k : R) (S : Finset (Sym R n)) : Game R :=
  game i j k (fun s => (ticket order i j s).game) S.toList

/-- The filtered game for the noisy lower bound. -/
def family (i j k : R) (S : Finset (Sym R n)) : Game R :=
  publicChoice i (original order i j k S) (fallback order i k n).game

theorem original_small (i j k : R) (S : Finset (Sym R n)) :
    small (original order i j k S) :=
  game_small (tickets := fun s : Sym R n => (ticket order i j s).game)
    (fun s => (ticket _ _ _ s).size) _

theorem family_small (i j k : R) (S : Finset (Sym R n)) : small (family order i j k S) :=
  small_choice i (original_small order i j k S) (fallback order i k n).size

theorem weights_law (i j : R) (s : Sym R n) (a : R) :
    weights (law order i j s) a =
      ((units s a : ℝ) + (n+2)*((atom i a : ℝ) + (atom j a : ℝ))) / (3*n+4) := by
  rw [law,(ticket order i j s).pays]
  simp [point]

theorem bounds (ij : i ≠ j) (s : Sym R n) (a : R) (ha : a = i ∨ a = j) :
    cap n/2 + 1/(3*(n:ℝ)+4) ≤ weights (law order i j s) a ∧
      weights (law order i j s) a ≤ cap n := by
  have eq : (atom i a : ℝ) + (atom j a : ℝ) = 1 := by
    rcases ha with rfl|rfl <;> simp [atom,ij,ij.symm]
  have le : (units s a : ℝ) ≤ n := by
    exact_mod_cast (Finset.single_le_sum (f := units s) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)).trans (total s).le
  rw [weights_law,eq]
  unfold cap
  constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α := ℝ) (units s a)]

theorem positive (ij : i ≠ j) (s : Sym R n) : Positive i j (law order i j s) :=
  ⟨lt_of_lt_of_le (by have := cap_pos n; positivity) (bounds order ij s i (.inl rfl)).1,
   lt_of_lt_of_le (by have := cap_pos n; positivity) (bounds order ij s j (.inr rfl)).1⟩

theorem capped (ij : i ≠ j) (s : Sym R n) : Capped i j (cap n) (law order i j s) :=
  ⟨(bounds order ij s i (.inl rfl)).2,(bounds order ij s j (.inr rfl)).2⟩

theorem fallback_share (ik : i ≠ k) (n : ℕ) :
    weights (fallback order i k n).law i = cap n/2 + 1/(3*(n:ℝ)+4)/2 := by
  rw [(fallback order i k n).pays]
  simp [pair,atom,ik,cut,cap]
  field_simp
  ring

theorem fallback_zero (ij : i ≠ j) (jk : j ≠ k) (n : ℕ) :
    weights (fallback order i k n).law j = 0 := by
  rw [(fallback order i k n).pays]
  simp [pair,atom,ij.symm,jk]

variable (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
include ij ik jk

/-- The complete subset-sum description of the original games. -/
theorem original_represents (S : Finset (Sym R n)) :
    Represents i j k (law order i j) S ((original order i j k S).sequentialValues order) := by
  simpa [original] using represents order ij ik jk (p := law order i j)
    (tickets := fun s : Sym R n => (ticket order i j s).game)
    (fun s => (ticket order i j s).unique) (positive order ij) S.nodup_toList

/-- At three roles the two parallel sums specify every nontrivial law. -/
theorem original_three (three : Fintype.card R = 3) (S : Finset (Sym R n)) (w : PMF R) :
    w ∈ (original order i j k S).sequentialValues order ↔ w = PMF.pure k ∨
    ∃ T ⊆ S, T.Nonempty ∧ weights w i = parallelShare (law order i j) T i ∧
      weights w j = parallelShare (law order i j) T j :=
  (original_represents order ij ik jk S).three_iff three ij ik jk (positive order ij) w

/-- The filtered equilibrium set contains exactly the fixed alternative and
the selected points, for every number of roles. -/
theorem family_values (S : Finset (Sym R n)) :
    (family order i j k S).sequentialValues order =
      insert (fallback order i k n).law (law order i j '' (S : Set (Sym R n))) := by
  apply filtered order ik jk (cap_pos n) (positive order ij) (capped order ij)
    (original_represents order ij ik jk S) (fallback order i k n).unique
  · rw [fallback_share order ik n]
    exact lt_add_of_pos_right _ (by positivity)
  · intro t
    rw [fallback_share order ik n]
    exact lt_of_lt_of_le (add_lt_add_right (half_lt_self (by positivity)) _)
      (bounds order ij t i (.inl rfl)).1

omit ij ik jk in
theorem law_injective (i j : R) : Function.Injective (law (n := n) order i j) := by
  intro s t eq
  apply Sym.ext
  apply Multiset.ext.mpr
  intro a
  have h := congrArg (fun p => weights p a) eq
  change weights (law order i j s) a = weights (law order i j t) a at h
  rw [weights_law,weights_law,div_left_inj₀ (by positivity),add_left_inj] at h
  exact_mod_cast (show (units s a : ℝ) = units t a from h)

theorem family_mem (S : Finset (Sym R n)) (s : Sym R n) :
    law order i j s ∈ (family order i j k S).sequentialValues order ↔ s ∈ S := by
  rw [family_values order ij ik jk]
  constructor
  · rintro (eq | ⟨t,ht,eq⟩)
    · have pos := (positive order ij s).2
      rw [eq,fallback_zero order ij jk] at pos
      exact (lt_irrefl _ pos).elim
    · exact law_injective order i j eq ▸ ht
  · exact fun hs => .inr ⟨s,hs,rfl⟩

end KFOL.Rounds.Game.Filtering.Grid
