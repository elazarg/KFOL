module

public import KFOL.Rounds.Comparison.Agreement
public import KFOL.Rounds.Comparison.Scheme

/-! # Assigning visible variables and bounding payouts -/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Comparison
open GameTheory.Math.Probability Slot

universe u v
variable {V E : Type u} {R : Type v} {owner : Seat ↪ R}

/-- Recipients with no strategic choice in the compiled round. -/
abbrev Outside (owner : Seat ↪ R) := {r // r ∉ Set.range owner}

/-- The designated passive cells all use a positive row slot and the
distinguished column. No two recipients can claim the same cell. -/
def gift (labels : Outside owner ↪ V) (x y : Slot V) : Option R := by
  classical
  exact if h : ∃ r : Outside owner, x = pos (labels r) ∧ y = none
    then some h.choose.val else none

theorem gift_some (labels : Outside owner ↪ V) (x y : Slot V) (r : R) :
    gift labels x y = some r ↔
      ∃ s : Outside owner, s.val = r ∧ x = pos (labels s) ∧ y = none := by
  unfold gift
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · intro he
      exact ⟨_,he,h.choose_spec⟩
    · rintro ⟨s,rfl,hx,_⟩
      have hpos := h.choose_spec.1.symm.trans hx
      have he : h.choose = s := labels.injective (congrArg Prod.fst (Option.some.inj hpos))
      rw [he]
  · rename_i h
    exact iff_of_false (by simp) (fun ⟨s,_,hs⟩ => h ⟨s,hs⟩)

theorem gift_iff (labels : Outside owner ↪ V) (x y : Slot V) (r : Outside owner) :
    gift labels x y = some r.val ↔ x = pos (labels r) ∧ y = none := by
  rw [gift_some]
  constructor
  · rintro ⟨s,hs,h⟩
    exact Subtype.ext hs ▸ h
  · exact fun h => ⟨r,rfl,h⟩

variable [DecidableEq V]

private theorem grid_eighth (M : ℕ) (z : ℤ) : Grid (8 * M) (z / 8) := by
  refine ⟨z * M,?_⟩
  push_cast
  ring

theorem row_bound (v : V) (M : ℕ) (y : Slot V) :
    0 ≤ rowShare v y ∧ rowShare v y ≤ 1 / 4 ∧ Grid (8 * M) (rowShare v y) := by
  have hg : Grid (8 * M) (rowShare v y) := by
    simpa only [rowShare, Int.cast_add, Int.cast_sub, Int.cast_one] using
      grid_eighth M (1 - hit none y + hit (pos v) y)
  refine ⟨?_,?_,hg⟩ <;> cases y <;> unfold rowShare hit pos <;> split_ifs <;> norm_num

theorem col_bound (w : V) (M : ℕ) (x : Slot V) :
    0 ≤ colShare w x ∧ colShare w x ≤ 1 / 2 ∧ Grid (8 * M) (colShare w x) := by
  have hg : Grid (8 * M) (colShare w x) := by
    simpa only [colShare, Int.cast_add, Int.cast_mul, Int.cast_ofNat] using
      grid_eighth M (hit (pos w) x + 4 * hit none x)
  refine ⟨?_,?_,hg⟩ <;> cases x <;> unfold colShare hit pos <;> split_ifs <;> norm_num <;>
    contradiction

variable [Fintype V]

def Bounds (Q : E → Quadratic V) (M : ℕ) : Prop :=
  ∀ t x y, (raw Q t x y).natAbs ≤ M

def magnitude [Fintype E] (Q : E → Quadratic V) : ℕ :=
  max 1 (Finset.univ.sup fun t => Finset.univ.sup fun x =>
    Finset.univ.sup fun y => (raw Q t x y).natAbs)

instance [Fintype E] (Q : E → Quadratic V) : NeZero (magnitude Q) :=
  ⟨(lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)).ne'⟩

theorem magnitude_bounds [Fintype E] (Q : E → Quadratic V) : Bounds Q (magnitude Q) := by
  intro t x y
  refine le_trans ?_ (le_max_right _ _)
  exact le_trans (Finset.le_sup (f := fun z => (raw Q t x z).natAbs) (Finset.mem_univ y))
    (le_trans (Finset.le_sup (f := fun a => Finset.univ.sup fun z => (raw Q t a z).natAbs)
      (Finset.mem_univ x)) (Finset.le_sup (f := fun b => Finset.univ.sup fun a =>
      Finset.univ.sup fun z => (raw Q b a z).natAbs) (Finset.mem_univ t)))

variable {Q : E → Quadratic V} {M : ℕ} [NeZero M]

theorem perturb_bound (h : Bounds Q M) (t : Question V E) (x y : Slot V) :
    |perturb Q M t x y| ≤ 1 / 8 ∧ Grid (8 * M) (perturb Q M t x y) := by
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  unfold perturb
  constructor
  · have hq : |(raw Q t x y : ℝ)| ≤ M := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast h t x y
    rw [abs_div, abs_of_pos (by positivity : 0 < 8 * (M : ℝ)), div_le_iff₀ (by positivity)]
    linarith
  · exact ⟨raw Q t x y, by push_cast; field_simp⟩

theorem allocation (h : Bounds Q M) (v w : V) (labels : Outside owner ↪ V)
    (hw : ∀ r, labels r ≠ w) :
    Scheme owner (8 * M) (rowShare v) (colShare w) (perturb Q M) (gift labels) := by
  refine ⟨row_bound v M, col_bound w M, ?_, ?_, ?_⟩
  · intro t x y
    obtain ⟨ht,hg⟩ := perturb_bound h t x y
    refine ⟨by linarith,?_,hg⟩
    have ha := (row_bound v M y).1
    have hb := (col_bound w M x).1
    rcases y with _ | s
    · rcases x with _ | s
      · have hu : colShare w none = 1 / 2 := by norm_num [colShare,hit,pos]
        linarith
      · rw [perturb, raw_zero, Int.cast_zero, zero_div, abs_zero]
        exact add_nonneg ha hb
    · have hu : 1 / 8 ≤ rowShare v (some s) := by
        unfold rowShare hit pos
        split_ifs <;> norm_num <;> contradiction
      linarith
  · intro x y r hr
    obtain ⟨s,rfl,rfl,rfl⟩ := (gift_some ..).mp hr
    refine ⟨s.property,?_,?_,?_⟩
    · norm_num [rowShare,hit,pos]
    · norm_num [colShare,hit,pos,hw]
    · intro t
      simp [perturb,pos,raw_zero]
  · convert grid_eighth M 2 using 1
    norm_num

end KFOL.Rounds.Game.Comparison
