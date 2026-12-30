module

public import KFOL.Owner.Several.Tokens

/-! # Omitting an input

A second test makes the central edge visible. It need only respect edges
whose two ends occur as inputs, since no operation creates a token.
-/

@[expose] public section

namespace KFOL.Owner.Several.Paired

open State WinnerSet Level

variable {R V : Type*} {s i : R} {P : State R → Prop}

structure Colour (s i : R) (P : State R → Prop) where
  k : R
  tag : Token R → R
  gate_ne : P gate → k ≠ s
  side : ∀ (b : Bool) d, d ≠ s → P (tok (b,s)) → P (tok (b,d)) →
    k ∉ (choice d (singleton (tag (b,s))) (singleton (tag (b,d)))).val
  central : ∀ (b c : Bool), b ≠ c → P (tok (b,s)) → P (tok (c,s)) →
    k ∈ (choice i (singleton (tag (b,s))) (singleton (tag (c,s)))).val

theorem missing_centre (hi : i ≠ s) (l : Bool) (miss : ¬P (tok (l,s))) :
    Nonempty (Colour s i P) := by
  refine ⟨⟨i, fun _ => s, fun _ => hi, ?_, ?_⟩⟩
  · intro b d _ _ _
    simp [hi]
  · intro b c ne hb hc
    have : b = l ∨ c = l := by cases b <;> cases c <;> cases l <;> simp_all
    rcases this with rfl | rfl
    · exact absurd hb miss
    · exact absurd hc miss

theorem missing_leaf (three : Fin 3 ↪ R) (i : R) (l : Bool) (k : R)
    (hg : P gate → k ≠ s) (miss : k ≠ s → ¬P (tok (l,k))) :
    Nonempty (Colour s i P) := by
  classical
  obtain ⟨a, ha, hi⟩ := exists_role_outside_pair three k i
  let tag : Token R → R := fun x => if x.1 = l then if x.2 = s then k else x.2 else a
  refine ⟨⟨k, tag, hg, ?_, ?_⟩⟩
  · intro b d hd _ hp
    by_cases h : b = l
    · subst b
      have ne : d ≠ k := by rintro rfl; exact miss hd hp
      simp [atomic_source, tag, hd, ne, Ne.symm ne]
    · simp [tag, h, Ne.symm ha]
  · intro b c ne _ _
    have : b = l ∨ c = l := by cases b <;> cases c <;> cases l <;> simp_all
    rcases this with rfl | rfl
    · simp [atomic_source, tag, Ne.symm ne, hi]
    · simp [atomic_source, tag, ne, hi]

/-- The two extra slots are the base root and the gate. -/
def input : Token R ⊕ Bool → State R
  | .inl u => tok u
  | .inr false => base
  | .inr true => gate

theorem input_injective (R : Type*) : Function.Injective (input (R := R)) := by
  intro x y
  rcases x with a | (_ | _) <;> rcases y with b | (_ | _) <;> simp [input]

theorem colour_exists [Fintype R] [Fintype V] (three : Fin 3 ↪ R) (hi : i ≠ s)
    (small : Fintype.card V ≤ 2 * Fintype.card R + 1)
    (v : V → State R) (hb : base ∈ Set.range v) :
    Nonempty (Colour s i (fun u => u ∈ Set.range v)) := by
  have ho : ∃ u, input u ∉ Set.range v := by
    by_contra! h
    choose f hf using h
    have hinj : Function.Injective f := fun x y he =>
      input_injective R ((hf x).symm.trans ((congrArg v he).trans (hf y)))
    have bound := Fintype.card_le_of_injective f hinj
    simp [Token] at bound
    omega
  rcases ho with ⟨⟨l,k⟩ | (_ | _),ho⟩
  · by_cases hk : k = s
    · subst k
      exact missing_centre hi l ho
    · exact missing_leaf three i l k (fun _ => hk) (fun _ => ho)
  · exact absurd hb ho
  · exact missing_leaf three i false s (fun h => False.elim (ho h)) (fun h => (h rfl).elim)

theorem Colour.test (col : Colour s i P) (d : R) (x y : Token R) (hx : P (tok x))
    (hy : P (tok y)) (h : pair s i d x y ≠ full) :
    col.k ∈ (choice d (singleton (col.tag x)) (singleton (col.tag y))).val ↔
      pair s i d x y = mid := by
  classical
  obtain ⟨b,u⟩ := x
  obtain ⟨c,v⟩ := y
  unfold pair at *
  split_ifs at h ⊢ with h1 h2
  · obtain ⟨ne, rfl, h'⟩ : d ≠ s ∧ b = c ∧ (u = s ∧ v = d ∨ u = d ∧ v = s) := h1
    rcases h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact iff_of_false (col.side _ _ ne hx hy) (by decide)
    · rw [choice_comm]
      exact iff_of_false (col.side _ _ ne hy hx) (by decide)
  · obtain ⟨rfl,ne,rfl,rfl⟩ : d = i ∧ b ≠ c ∧ u = s ∧ v = s := h2
    exact iff_of_true (col.central _ _ ne hx hy) rfl
  · exact (h rfl).elim

end KFOL.Owner.Several.Paired
