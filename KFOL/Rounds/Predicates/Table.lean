module

public import KFOL.Rounds.Predicates.Acceptance

/-! # An explicit stage implementing the payments -/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Predicates
open GameTheory.Math.Probability Comparison

universe u
variable {U H V T : Type u} [Fintype U] [DecidableEq U] [DecidableEq H] [DecidableEq V]

def actions (x : Tuple U H V T) (i : U) : Move H V := x (P i)

theorem others_update (x : Tuple U H V T) (i : U) (h : H) (m : Move H V) :
    others i h (actions (Function.update x (P i) m)) = others i h (actions x) := by
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : P j ≠ P i := by simpa only [P, Option.some.injEq, ne_eq] using (Finset.mem_erase.mp hj).1
  simp only [actions, Function.update_of_ne hne]

/-- A bounded adjustment depending only on the other players' actions. -/
structure Safe (f : Tests U H V T) : Prop where
  small (t x) : |f t x| ≤ 1 / 4
  independent (t x a) : f t (Function.update x A a) = f t x

namespace Labels

variable (L : Labels U H V) (o : U) (q : Laws U H)
variable {f : Tests U H V T}

def price (f : Tests U H V T) (x : Tuple U H V T) (t : T) (s : Bool) :=
  ref (L.base o) A x + if s then f t x else -f t x

omit [DecidableEq H] [DecidableEq V] in
theorem test (hf : Safe f) (x : Tuple U H V T) (t : T) (s : Bool) :
    Split (0 : ℝ) (fun i => if i = o then 1 - L.price o f x t s else 0) := by
  have ha : 1 / 2 ≤ ref (L.base o) A x ∧ ref (L.base o) A x ≤ 3 / 4 := L.baseA o _
  have hc := abs_le.mp (hf.small t x)
  apply Split.single _ _ _ le_rfl
  · unfold price
    split <;> linarith
  · unfold price
    split <;> linarith

variable (hd : L.Distinct) (hf : Safe f)

def table (hd : L.Distinct) (hf : Safe f) : Stage U H V T := fun x =>
  match (x A : Audit T), (x B : Option (Move H V)) with
  | none, some m => L.acceptance o q m (actions x) hd
  | none, none => (Split.single (1 / 4) o (3 / 4) (by norm_num) (by norm_num) (by norm_num)).pay
  | some (t,s), some _ => (L.test o hf x t s).pay
  | some _, none => (Split.duo (3 / 4) (by norm_num)).pay

theorem answeringB (x : Tuple U H V T) (hn : Normal x) (m : Move H V) :
    response (L.table o q hd hf) B (some m) x = L.amountB o q m (actions x) := by
  have he : actions (Function.update x B (some m)) = actions x := by
    funext i
    exact Function.update_of_ne (by simp [P,B]) _ _
  change weights (L.table o q hd hf (Function.update x B (some m))) B = _
  simp only [table, Function.update_of_ne (by simp [A,B] : (A : Actor U) ≠ B),
    Function.update_self, hn.1, he, acceptance, Split.payB]

theorem answeringP (x : Tuple U H V T) (hn : Normal x) (m : Move H V) (i : U) :
    response (L.table o q hd hf) (P i) m x =
      L.amountP o q ((x B : Option (Move H V)).getD none) (actions (Function.update x (P i) m)) i := by
  change weights (L.table o q hd hf (Function.update x (P i) m)) (P i) = _
  rcases hb : (x B : Option (Move H V)) with _ | b
  · exact (hn.2 hb).elim
  simp only [table, Function.update_of_ne (by simp [A,P] : A ≠ P i),
    Function.update_of_ne (by simp [B,P] : B ≠ P i), hn.1, hb, acceptance, Split.payP]
  rfl

theorem ordinaryP (x : Tuple U H V T) (hn : Normal x) (m : Move H V) (i : U)
    (hm : ∀ h, m ≠ mark h) :
    response (L.table o q hd hf) (P i) m x = ref (L.base o) (P i) x := by
  rw [L.answeringP o q hd hf x hn, amountP, ref, baseP]
  have he : actions (Function.update x (P i) m) i = m := Function.update_self ..
  rw [he]
  rcases m with _ | (h | v)
  · exact add_zero _
  · exact (hm h rfl).elim
  · exact add_zero _

theorem rules : Rules o (L.table o q hd hf) (L.base o) f := by
  refine ⟨fun m => (L.baseA o m).1,L.baseB o,?_,?_,?_,?_,?_⟩
  · intro x t s
    change weights (L.table o q hd hf (Function.update x A (some (t,s)))) A = _
    rcases hb : (x B : Option (Move H V)) with _ | m
    · simp only [table, Function.update_self, Function.update_of_ne (by simp [A,B] :
        (B : Actor U) ≠ A),hb, Split.payA]
      norm_num
    · simp only [table, Function.update_self, Function.update_of_ne (by simp [A,B] :
        (B : Actor U) ≠ A), hb, Split.payA, price, hf.independent, ref]
      simp
  · intro x
    change weights (L.table o q hd hf (Function.update x B none)) B = _
    rcases ha : (x A : Audit T) with _ | ⟨t,s⟩ <;>
      simp [table, ha, Split.payB]
  · intro x i hn
    exact L.ordinaryP o q hd hf x hn none i (by simp [mark])
  · intro x ha hb
    change weights (L.table o q hd hf (Function.update x (P o) none)) (P o) = _
    simp [table, ha, hb, Split.payP]
  · rintro x ⟨ha,hb⟩
    rcases he : (x A : Audit T) with _ | t
    · exact (ha he).elim
    simp [table,he,hb,Split.payP]

variable [Fintype H]

theorem payments : Payments o L (L.table o q hd hf) (L.base o) q := by
  constructor
  · intro x hn
    rcases hb : (x B : Option (Move H V)) with _ | m
    · exact (hn.2 hb).elim
    rw [ref,hb]
    exact L.observer o hd m
  · intro h x hn
    rw [L.answeringB o q hd hf x hn,ref,baseB,block,one_mul]
    rfl
  · intro h i x hn
    rw [L.answeringP o q hd hf x hn,amountP,ref,baseP,block,one_mul]
    have he : actions (Function.update x (P i) (mark h)) i = mark h := Function.update_self ..
    rcases hb : (x B : Option (Move H V)) with _ | m
    · exact (hn.2 hb).elim
    simp only [he,mark,others_update]
    rfl
  · intro m hm x hn
    rw [L.answeringB o q hd hf x hn,L.regularB o q m _ hm,ref,baseB]
  · intro i m hm x hn
    exact L.ordinaryP o q hd hf x hn m i hm

end Labels

end KFOL.Rounds.Game.Predicates
