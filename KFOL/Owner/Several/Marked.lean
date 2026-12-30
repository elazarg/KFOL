module

public import KFOL.Owner.Several.Tokens

/-! # Detecting the top element

At every nontoken root a win in some marking is equivalent to reaching
the top. Each marking uses one singleton per token, even for repeated uses.
-/

@[expose] public section

namespace KFOL.Owner.Several.Paired

open WinnerSet State Level

variable {R D V : Type*} {s i : R}

structure Mark (s i : R) where
  tag : Token R → R
  forced : ∀ {x y d}, Edge s i d x y → tag x = s → tag y = d

/-- Marking a token can be done without giving an arbitrary non-neighbour
the winning colour or the label of the current guard. -/
theorem focus (three : Fin 3 ↪ R) (hi : i ≠ s) (d : R) (x : Token R) :
    ∃ m : Mark s i, m.tag x = s ∧
      ∀ y, ¬Edge s i d x y → s = d ∨ m.tag y ≠ d := by
  classical
  obtain ⟨a, ha, hd⟩ := exists_role_outside_pair three s d
  let f : Token R → R := fun y => if y = x then s else
    if h : ∃ j, Edge s i j x y then h.choose else a
  have forced : ∀ {u v j}, Edge s i j u v → f u = s → f v = j := by
    intro u v j e hu
    have ux : u = x := by
      by_contra ne
      simp only [f, ite_eq_right ne] at hu
      split at hu
      · rename_i h
        exact h.choose_spec.ne hi hu
      · exact ha hu
    subst u
    have vx : v ≠ x := by rintro rfl; exact Edge.irrefl _ _ _ _ e
    have h : ∃ j, Edge s i j x v := ⟨_, e⟩
    simp only [f, ite_eq_right vx, dite_eq_left h]
    exact h.choose_spec.unique e
  refine ⟨⟨f, forced⟩, by simp [f], ?_⟩
  intro y ne
  change s = d ∨ f y ≠ d
  unfold f
  split
  · exact em _
  split
  · rename_i h
    exact Or.inr fun he => ne (he ▸ h.choose_spec)
  · exact Or.inr hd

theorem mark_pair (three : Fin 3 ↪ R) (hi : i ≠ s) (d : R) (x y : Token R) :
    (∃ m : Mark s i, s ∈ (choice d (singleton (m.tag x)) (singleton (m.tag y))).val) ↔
      pair s i d x y = full := by
  simp only [pair_full, atomic_source]
  constructor
  · rintro ⟨m, h⟩ e
    rcases h with ⟨hx,h⟩ | ⟨hy,h⟩
    · exact h.elim (Ne.symm (e.ne hi)) (fun hn => hn (m.forced e hx))
    · exact h.elim (Ne.symm (e.ne hi)) (fun hn => hn (m.forced e.symm hy))
  · intro he
    obtain ⟨m,hx,hy⟩ := focus three hi d x
    exact ⟨m, .inl ⟨hx, hy y he⟩⟩

def Ordinary (x : State R) := ∀ a, x ≠ tok a

inductive Matches (s i : R) : State R → (Mark s i → WinnerSet R) → Prop
  | atom (a : Token R) : Matches s i (tok a) (fun m => singleton (m.tag a))
  | many {x F} (reg : Ordinary x) (amb : ∀ m, (F m).Ambiguous)
      (poss : (∃ m, s ∈ (F m).val) ↔ x = high) : Matches s i x F

variable {x y z : State R} {F G H : Mark s i → WinnerSet R}

theorem Matches.add_root {l : Level} (hx : Matches s i x F)
    (pass : (∃ m, s ∈ (G m).val) ↔ l = full) :
    Matches s i (add x l) (fun m => (G m).reset (F m)) := by
  cases hx with
  | atom a =>
    have he : (fun m => (G m).reset (singleton (Mark.tag m a))) =
        (fun m : Mark s i => WinnerSet.singleton (m.tag a)) := by simp
    rw [he]
    exact .atom _
  | @many x F reg amb poss =>
    have res : Ordinary (add x l) ∧ (add x l = high ↔ x = high ∨ l = full) := by
      cases x <;> cases l <;> simp_all [Ordinary, add]
    refine .many res.1 (fun m => (ambiguous_reset _ _).mpr (amb m)) ?_
    simp only [mem_reset, amb, true_and, exists_or, pass, poss, res.2]

theorem Matches.pass (three : Fin 3 ↪ R) (hi : i ≠ s) (hx : Matches s i x F)
    (hy : Matches s i y G) (d : R) :
    (∃ m, s ∈ (choice d (F m) (G m)).val) ↔ both s i d x y = full := by
  cases hx with
  | atom a =>
    cases hy with
    | atom b => exact mark_pair three hi d a b
    | @many y G reg amb _ =>
      have he : both s i d (tok a) y = full := by cases y <;> simp_all [Ordinary, both]
      obtain ⟨m,hm,_⟩ := focus three hi d a
      exact iff_of_true ⟨m,(source_win _ _ _ _).mpr (.inl ⟨by simp [hm], .inr (amb m d)⟩)⟩ he
  | @many x F rx ax px =>
    cases hy with
    | atom b =>
      have he : both s i d x (tok b) = full := by cases x <;> simp_all [Ordinary, both]
      obtain ⟨m,hm,_⟩ := focus three hi d b
      exact iff_of_true ⟨m,(source_win _ _ _ _).mpr (.inr ⟨by simp [hm], .inr (ax m d)⟩)⟩ he
    | @many y G ry ay py =>
      have he : both s i d x y = full ↔ x = high ∨ y = high := by
        cases x <;> cases y <;> simp_all [Ordinary, both] <;> split <;> simp
      have ha : ∀ m, s = d ∨ F m ≠ singleton d := fun m => .inr (ax m d)
      have hb : ∀ m, s = d ∨ G m ≠ singleton d := fun m => .inr (ay m d)
      simp only [source_win, ha, hb, and_true, exists_or, px, py, he]

noncomputable def first (three : Fin 3 ↪ R) (m : Mark s i) : State R → WinnerSet R
  | .tok a => singleton (m.tag a)
  | x => marker three s (x = high)

theorem matches_eval (three : Fin 3 ↪ R) (hi : i ≠ s) (ι : D ↪ R) (v : V → State R)
    (t : Owner.Term D V) :
    Matches s i ((algebra ι s i).eval v t)
      (fun m => (players ι).eval (first three m ∘ v) t) := by
  induction t using Term.induction_owner with
  | var j =>
    simp only [Ops.var, Function.comp_apply]
    have : Nonempty (Mark s i) := ⟨(focus three hi s (true,s)).choose⟩
    cases v j with
    | tok a => exact .atom a
    | _ => apply Matches.many <;> simp [Ordinary, first]
  | step p q hp hq =>
    apply hq.add_root (G := fun m => (players ι).eval (first three m ∘ v) p)
      (l := single ((algebra ι s i).eval v p))
    simpa only [choice_self, both_self] using Matches.pass three hi hp hp s
  | guarded d x y z hx hy hz => exact hx.add_root (hy.pass three hi hz (ι d))

theorem Matches.detect {r : State R} (h : Matches s i x F) (reg : Ordinary r)
    (o : Outcome r x) : (∃ m, s ∈ (F m).val) ↔ x = high := by
  cases h with
  | atom a => cases r <;> simp_all [Ordinary, Outcome]
  | many _ _ hp => exact hp

theorem detect_high (three : Fin 3 ↪ R) (hi : i ≠ s) (ι : D ↪ R) (v : V → State R)
    (t : Owner.Term D V) (reg : Ordinary (v t.root)) :
    (∃ m : Mark s i, s ∈ ((players ι).eval (first three m ∘ v) t).val) ↔
      (algebra ι s i).eval v t = high := by
  exact (matches_eval three hi ι v t).detect reg (outcome ι s i v t)

end KFOL.Owner.Several.Paired
