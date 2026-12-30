module

public import KFOL.Owner.Several.Marked
public import KFOL.Owner.Several.Omitted

/-! # Local validity of the two-star algebra -/

@[expose] public section

namespace KFOL.Owner.Several.Paired

open State WinnerSet Level Equational

variable {R D V : Type*} {s i : R} {P : State R → Prop}

namespace Colour

variable (c : Colour s i P)

/-- The top has a separate test. The other outcomes determine either
an atom or the presence of a single observer in an ambiguous value. -/
def Records (c : Colour s i P) (x : State R) (A : WinnerSet R) : Prop :=
  match x with
  | .tok a => P (tok a) ∧ A = singleton (c.tag a)
  | .gate => P gate ∧ A = singleton s
  | .base => A.Ambiguous ∧ c.k ∉ A.val
  | .gain => A.Ambiguous ∧ c.k ∈ A.val
  | .high => True

noncomputable def second (c : Colour s i P) (three : Fin 3 ↪ R) : State R → WinnerSet R
  | .tok a => singleton (c.tag a)
  | .gate => singleton s
  | x => marker three c.k (x = gain)

variable {c} {A B : WinnerSet R} {x y : State R}

theorem Records.add_root {l : Level} (hx : c.Records x A)
    (pass : l ≠ full → (c.k ∈ B.val ↔ l = mid)) :
    c.Records (add x l) (B.reset A) := by
  cases x <;> cases l <;> simp_all [Records, add]

theorem Records.pass (hx : c.Records x A) (hy : c.Records y B) (d : R)
    (h : both s i d x y ≠ full) :
    c.k ∈ (choice d A B).val ↔ both s i d x y = mid := by
  have hg := c.gate_ne
  cases x <;> cases y <;> simp only [Records, both, ne_eq, not_true_eq_false] at hx hy h ⊢
  case tok.tok a b =>
    rw [hx.2, hy.2]
    exact c.test _ _ _ hx.1 hy.1 h
  all_goals
    by_cases hd : d = s <;> simp_all [source_win, Ambiguous]
  all_goals grind

theorem simulation (three : Fin 3 ↪ R) (ι : D ↪ R) (v : V → State R) (hv : ∀ j, P (v j))
    (t : Owner.Term D V) (c : Colour s i P) :
    c.Records ((algebra ι s i).eval v t) ((players ι).eval (c.second three ∘ v) t) := by
  induction t using Term.induction_owner with
  | var j =>
    have hp := hv j
    simp only [Ops.var, Function.comp_apply]
    cases he : v j <;> rw [he] at hp <;> simp [Records, second, hp]
  | step x y hx hy =>
    apply hy.add_root (l := single ((algebra ι s i).eval v x)) (B := (players ι).eval _ x)
    simpa only [choice_self, both_self] using hx.pass hx s
  | guarded d _ _ _ hx hy hz => exact hx.add_root (hy.pass hz (ι d))

end Colour

theorem local_eq [Fintype R] [Fintype V] (three : Fin 3 ↪ R) (hi : i ≠ s)
    (small : Fintype.card V ≤ 2 * Fintype.card R + 1)
    (ι : D ↪ R) (p q : Owner.Term D V)
    (valid : ∀ u, (players ι).eval u p = (players ι).eval u q)
    (v : V → State R) : (algebra ι s i).eval v p = (algebra ι s i).eval v q := by
  have root := root_eq ι three p q valid
  have op := outcome ι s i v p
  have oq := outcome ι s i v q
  rw [← root] at oq
  by_cases ord : Ordinary (v p.root)
  · have ord' := ord
    rw [root] at ord'
    have hh : (algebra ι s i).eval v p = high ↔ (algebra ι s i).eval v q = high := by
      rw [← detect_high three hi ι v p ord, ← detect_high three hi ι v q ord']
      simp only [valid]
    by_cases hb : v p.root = base
    · obtain ⟨c⟩ := colour_exists three hi small v ⟨_, hb⟩
      have hp := Colour.simulation three ι v (fun j => Set.mem_range_self j) p c
      have hq := Colour.simulation three ι v (fun j => Set.mem_range_self j) q c
      rw [valid] at hp
      rw [hb] at op oq
      simp only [Outcome] at op oq
      rcases op with h | h | h <;> rcases oq with g | g | g <;>
        simp_all [Colour.Records]
    · cases he : v p.root <;> rw [he] at op oq ord hb <;> simp_all [Outcome, Ordinary] <;> grind
  · unfold Ordinary at ord
    push Not at ord
    obtain ⟨a,ha⟩ := ord
    rw [ha] at op oq
    exact Eq.trans op (Eq.symm oq)

theorem local_holds [Fintype R] (three : Fin 3 ↪ R) (hi : i ≠ s)
    (ι : D ↪ R) (e : Identity (Symbol D))
    (small : e.variableCount ≤ 2 * Fintype.card R + 1) :
    letI := (players ι).model
    letI := (algebra ι s i).model
    e.Holds (WinnerSet R) → e.Holds (State R) := by
  let _ := (players ι).model
  let _ := (algebra ι s i).model
  have : Nonempty (WinnerSet R) := ⟨singleton s⟩
  intro he
  apply e.holds_of_small_arity _ small he
  intro a h h'
  exact local_eq three hi (by rw [Fintype.card_fin]; exact h) ι a.lhs a.rhs h'

end KFOL.Owner.Several.Paired
