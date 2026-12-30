module

public import KFOL.Rounds.Predicates.Split

/-! # The acceptance cells

Write the changes as adjustments to a reference payment for B and for
each role in U. If everyone marks the same hole, the resulting lottery
is precisely its law. Otherwise the changes are numerical and leave a
nonnegative residual for A.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison

universe u
variable {U H V : Type u} [Fintype U] [DecidableEq U] [DecidableEq H] [DecidableEq V]

def others (i : U) (h : H) (u : U → Move H V) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, atom (mark h) (u j)

theorem others_eq (i : U) (h : H) (u : U → Move H V) :
    others i h u = if ∀ j, j ≠ i → u j = mark h then 1 else 0 := by
  split
  · rename_i ha
    exact Finset.prod_eq_one fun j hj => by
      simp only [atom,ha j (Finset.mem_erase.mp hj).1,ite_true]
  · rename_i hn
    push Not at hn
    obtain ⟨j,hj,hm⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
      (by simp [atom,hm])

theorem others_bound (i : U) (h : H) (u : U → Move H V) : 0 ≤ others i h u ∧ others i h u ≤ 1 := by
  rw [others_eq]
  split <;> norm_num

namespace Labels

variable (L : Labels U H V) (o : U) (q : Laws U H)
variable (m : Move H V) (u : U → Move H V)

def amountB : Move H V → (U → Move H V) → ℝ
  | some (.inl h), u => 1 / 4 + changeB L q h (u o) * others o h u
  | _, _ => 1 / 4

def amountP (m : Move H V) (u : U → Move H V) (i : U) : ℝ :=
  L.award o m i + match u i with
  | some (.inl h) => changeP L q h i (some m) * others i h u
  | _ => 0

theorem unanimous (h : H) (ha : ∀ i, u i = mark h) :
    L.amountB o q (mark h) u = weights (q h) B ∧
    ∀ i, L.amountP o q (mark h) u i = weights (q h) (P i) := by
  have ht (i : U) : others i h u = 1 := by rw [others_eq,ite_eq_left (fun j _ => ha j)]
  constructor
  · change 1 / 4 + changeB L q h (u o) * others o h u = _
    rw [ha, ht]
    simp [changeB, atom, mark, slot]
  · intro i
    unfold amountP
    rw [ha]
    change L.award o (mark h) i + changeP L q h i (some (mark h)) * others i h u = _
    rw [ht,award,gives_mark]
    simp [changeP,atom,mark,slot]

theorem divided (h : H) (ha : ¬∀ i, u i = mark h) :
    0 ≤ L.amountB o q (mark h) u ∧ L.amountB o q (mark h) u ≤ 1 ∧
    ∀ i, L.amountP o q (mark h) u i = 0 := by
  have hx (i : U) (hi : u i = mark h) : others i h u = 0 := by
    rw [others_eq,ite_eq_right]
    intro he
    exact ha (fun j => if e : j = i then e.symm ▸ hi else he j e)
  have hb : 0 ≤ L.amountB o q (mark h) u ∧ L.amountB o q (mark h) u ≤ 1 := by
    change 0 ≤ 1 / 4 + changeB L q h (u o) * others o h u ∧
      1 / 4 + changeB L q h (u o) * others o h u ≤ 1
    by_cases ht : u o = mark h
    · rw [hx o ht]
      norm_num
    · rw [changeB,show atom (mark h) (u o) = 0 by simp [atom,ht],others_eq]
      unfold atom
      split_ifs <;> norm_num
  refine ⟨hb.1,hb.2,fun i => ?_⟩
  rw [amountP,award,gives_mark]
  rcases hi : u i with _ | (k | v)
  · simp
  · by_cases hk : k = h
    · subst k
      simp [hx i hi]
    · simp [changeP,atom,slot,mark,Ne.symm hk]
  · simp

theorem regularB (hm : ∀ h, m ≠ mark h) : L.amountB o q m u = 1 / 4 := by
  rcases m with _ | (h | v)
  · rfl
  · exact (hm h rfl).elim
  · rfl

theorem regularP (hd : L.Distinct) (hm : ∀ h, m ≠ mark h) (i : U) :
    0 ≤ L.amountP o q m u i ∧ L.amountP o q m u i ≤ L.award o m i := by
  have hl := L.award_nonneg o m i
  unfold amountP
  rcases hi : u i with _ | (h | v)
  · simpa only [add_zero] using And.intro hl (le_refl (L.award o m i))
  · have hz : atom (some (mark h)) (some m) = 0 := by simp [atom, hm]
    simp only [changeP,hz]
    by_cases he : m = slot (L.share h i) true
    · subst m
      rw [award,L.gives_share o hd,ite_eq_left rfl]
      have hh := others_bound i h u
      simp [atom]
      constructor <;> linarith
    · simp [atom,he,hl]
  · simpa only [add_zero] using And.intro hl (le_refl (L.award o m i))

theorem valid (hd : L.Distinct) : Split (L.amountB o q m u) (L.amountP o q m u) := by
  by_cases hm : ∃ h, m = mark h
  · obtain ⟨h,rfl⟩ := hm
    by_cases ha : ∀ i, u i = mark h
    · obtain ⟨hb,hp⟩ := L.unanimous o q u h ha
      rw [hb,funext hp]
      refine ⟨ENNReal.toReal_nonneg,fun _ => ENNReal.toReal_nonneg,?_⟩
      have ht := mass (q h)
      rw [Fintype.sum_option,Fintype.sum_option] at ht
      exact ht ▸ le_add_of_nonneg_left (show 0 ≤ weights (q h) A from ENNReal.toReal_nonneg)
    · obtain ⟨hl,hu,hp⟩ := L.divided o q u h ha
      exact ⟨hl,fun i => (hp i).ge,by simpa only [hp,Finset.sum_const_zero,add_zero] using hu⟩
  · have hh := L.regularP o q m u hd (fun h he => hm ⟨h,he⟩)
    rw [L.regularB o q m u (fun h he => hm ⟨h,he⟩)]
    exact ⟨by norm_num,fun i => (hh i).1,(add_le_add_right
      (Finset.sum_le_sum (fun i _ => (hh i).2)) _).trans (L.fair o m).total⟩

def acceptance (hd : L.Distinct) : PMF (Actor U) := (L.valid o q m u hd).pay

end Labels

end KFOL.Rounds.Game.Predicates
