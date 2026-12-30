module

public import KFOL.Rounds.Comparison.Readout

/-! # The one-round game of a projected quadratic system

Three active players suffice regardless of the number of coordinates to
read. The two displayed active coordinates and all passive coordinates vary
affinely with the input. A single exceptional law is always present.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Comparison
open GameTheory.Math.Probability Seat Slot
open GameTheory.Languages.Bridges.FOSGToEFG

universe u v
variable {V E : Type u} {R : Type v} {owner : Seat ↪ R}

/-- Variables and equations may be indexed by any finite types. Every list
of distinct visible variables satisfies the two requirements on labels. -/
structure Presentation (owner : Seat ↪ R) (V E : Type u) where
  equations : E → Quadratic V
  first : V
  second : V
  labels : Outside owner ↪ V
  disjoint : ∀ r, labels r ≠ second

/-- The dimension of the visible vector is two plus the number of passive
recipients. No ordering of the latter is necessary. -/
abbrev Visible (owner : Seat ↪ R) := ℝ × ℝ × (Outside owner → ℝ)

abbrev Menus (V E : Type u) :=
  menu (Slot V) (Column (Slot V)) (Audit (Question V E))

namespace Presentation

variable (P : Presentation owner V E)

def project (z : V → ℝ) : Visible owner :=
  (z P.first, z P.second, fun r => z (P.labels r))

variable [Fintype V]

def presented : Set (Visible owner) :=
  {a | ∃ z, Solution P.equations z ∧ a = P.project z}

def image : Set (PMF R) := target P.equations P.first P.second P.labels

theorem positive {z : V → ℝ} {q : PMF R} (hz : Solution P.equations z)
    (hq : Readout P.first P.second P.labels z q) : 0 < weights q (owner row) := by
  let : Nonempty V := ⟨P.first⟩
  rw [hq.1]
  have h := div_nonneg (hz.1 P.first).1 (scale_pos V).le
  linarith

variable [Fintype R] [DecidableEq R] [DecidableEq V] [Fintype E]

def bound := magnitude P.equations

instance : NeZero P.bound := inferInstanceAs (NeZero (magnitude P.equations))

omit [Fintype R] [DecidableEq R] in
theorem scheme :
    Scheme owner (8 * P.bound) (rowShare P.first) (colShare P.second)
      (perturb P.equations P.bound) (gift P.labels) :=
  allocation (magnitude_bounds P.equations) _ _ _ P.disjoint

include P in
theorem exceptional : ∃ q : PMF R, Exceptional owner q :=
  ⟨_, P.scheme.exceptional⟩

theorem readout {z : V → ℝ} (hz : Solution P.equations z) :
    ∃ q, Readout P.first P.second P.labels z q := by
  let : Nonempty V := ⟨P.first⟩
  obtain ⟨μ,hμ⟩ := code_law hz.1
  exact ⟨_,P.scheme.readout hμ hμ⟩

theorem exists_list :
    ∃ f : ((i : Seat) → Menus V E i) → Fin (8 * P.bound) → R,
      ∀ order : ExplicitOrder R, (oneRound owner (select f)).sequentialValues order = P.image := by
  let : Nonempty V := ⟨P.first⟩
  obtain ⟨f,hf⟩ := P.scheme.signed.realize P.scheme.ticket
  exact ⟨f,fun order => (hf order).trans P.scheme.image⟩

/-- Any choice of such lists works. -/
def lists := P.exists_list.choose

/-- A single deterministic round with a winner leaf at every child. -/
def game : Game R := oneRound owner (select P.lists)

/-- The entire set of sequential-equilibrium winner laws in every order. -/
theorem values (order : ExplicitOrder R) :
    P.game.sequentialValues order = P.image :=
  P.exists_list.choose_spec order

/-- The row player wins with positive probability in some equilibrium
exactly for feasible input systems. -/
theorem possible (order : ExplicitOrder R) :
    owner row ∈ possibleWinners (P.game.sequentialValues order) ↔
      ∃ z, Solution P.equations z := by
  rw [P.values]
  constructor
  · rintro ⟨q,hq,hpos⟩
    rcases hq with hb | ⟨z,hz,_⟩
    · exact ((ENNReal.toReal_pos hpos (q.apply_ne_top _)).ne' hb.1).elim
    exact ⟨z,hz⟩
  · rintro ⟨z,hz⟩
    obtain ⟨q,hq⟩ := P.readout hz
    refine ⟨q,Or.inr ⟨z,hz,hq⟩,fun he => ?_⟩
    exact (P.positive hz hq).ne' (by simp [weights,he])

theorem row_size :
    P.game.size (owner row) + 1 = (2 * Fintype.card V + 1) * (8 * P.bound) := by
  rw [game, compiled_size]
  simp [Menus,menu,Slot,Fintype.card_prod,Nat.mul_comm]

theorem col_size :
    P.game.size (owner col) + 1 = (2 * Fintype.card V + 3) * (8 * P.bound) := by
  rw [game, compiled_size]
  simp [Menus,menu,Column,Slot,Fintype.card_prod,Nat.mul_comm,Nat.add_assoc]

theorem judge_size :
    P.game.size (owner judge) + 1 =
      (2 * (3 * Fintype.card V + Fintype.card E + 1) + 1) * (8 * P.bound) := by
  rw [game, compiled_size]
  simp only [Menus,menu,Audit,Question,Fintype.card_prod,Fintype.card_option,
    Fintype.card_sum,Fintype.card_bool]
  ring

theorem passive_size (r : Outside owner) : P.game.size r.val = 0 :=
  sizes_passive owner (Tagged (Menus V E) (8 * P.bound)) r.val r.property

end Presentation

end KFOL.Rounds.Game.Comparison
