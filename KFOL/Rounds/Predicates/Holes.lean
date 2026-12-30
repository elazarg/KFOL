module

public import KFOL.Rounds.Predicates.Table

/-! # One cell per hole

At each designated tuple the table is exactly that hole's law. Every
other cell is independent of all hole laws.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison

universe u
variable {U H V T : Type u}

def hole (h : H) : Tuple U H V T
  | none => none
  | some none => some (mark h)
  | some (some _) => mark h

theorem hole_injective : Function.Injective (hole (U := U) (H := H) (V := V) (T := T)) := by
  intro h k he
  have hb := congrFun he B
  simpa [hole,B,mark] using hb

theorem hole_eq {x : Tuple U H V T} {h : H}
    (ha : x A = none) (hb : x B = some (mark h)) (hp : ∀ i, x (P i) = mark h) :
    x = hole h := by
  funext i
  rcases i with _ | _ | i
  · exact ha
  · exact hb
  · exact hp i

variable [Fintype U] [DecidableEq U] [DecidableEq H] [DecidableEq V]

omit [DecidableEq U] in
theorem actor_ext {p q : PMF (Actor U)} (hb : weights p B = weights q B)
    (hp : ∀ i, weights p (P i) = weights q (P i)) : p = q :=
  congrFun (laws_ext (q := fun _ : Actor U => p) (z := fun _ => q)
    (fun _ => hb) (fun _ => hp)) A

namespace Labels
variable (L : Labels U H V) (o : U) (q q' : Laws U H)
variable (hd : L.Distinct) {f : Tests U H V T} (hf : Safe f)

theorem table_hole (h : H) : L.table o q hd hf (hole h) = q h := by
  let u : U → Move H V := fun _ => mark h
  change L.acceptance o q (mark h) u hd = q h
  obtain ⟨hb,hp⟩ := L.unanimous o q u h (fun _ => rfl)
  exact actor_ext ((L.valid o q _ _ hd).payB.trans hb)
    (fun i => ((L.valid o q _ _ hd).payP i).trans (hp i))

theorem numerical (m : Move H V) (u : U → Move H V)
    (hn : ∀ h, m = mark h → ¬∀ i, u i = mark h) :
    L.acceptance o q m u hd = L.acceptance o q' m u hd := by
  apply actor_ext
  · rw [acceptance,acceptance,Split.payB,Split.payB]
    rcases m with _ | (h | v)
    · rfl
    · by_cases hm : u o = mark h
      · have hz : others o h u = 0 := by
          rw [others_eq,ite_eq_right]
          intro he
          exact hn h rfl (fun i => if e : i = o then e.symm ▸ hm else he i e)
        simp only [amountB,hz,mul_zero]
      · have hz : atom (mark h) (u o) = 0 := by simp [atom,hm]
        simp only [amountB,changeB,hz,mul_zero]
    · rfl
  · intro i
    rw [acceptance,acceptance,Split.payP,Split.payP]
    by_cases hm : ∃ h, m = mark h
    · obtain ⟨h,rfl⟩ := hm
      exact ((L.divided o q u h (hn h rfl)).2.2 i).trans
        ((L.divided o q' u h (hn h rfl)).2.2 i).symm
    · have hz (h : H) : atom (some (mark h)) (some m) = 0 := by
        simp [atom,show m ≠ mark h from fun he => hm ⟨h,he⟩]
      unfold amountP
      rcases u i with _ | (h | v) <;> simp only [changeP,hz,mul_zero]

theorem table_off (x : Tuple U H V T) (hn : ∀ h, x ≠ hole h) :
    L.table o q hd hf x = L.table o q' hd hf x := by
  rcases ha : (x A : Audit T) with _ | ⟨t,s⟩ <;>
    rcases hb : (x B : Option (Move H V)) with _ | m <;> simp only [table,ha,hb]
  apply L.numerical
  intro h he hm
  exact hn h (hole_eq ha (hb.trans (congrArg some he)) hm)

end Labels

end KFOL.Rounds.Game.Predicates
