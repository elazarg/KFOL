module

public import KFOL.Owner.Several.Transfer
public import KFOL.Owner.Basis.Compact
public import KFOL.Owner.Basis.WordNormalForm

/-! # Actions along a path with different guarded owners

The only mixed deletion needed here repeats a one-index test. It therefore
uses five variables even though repeating a general action would use six.
-/

@[expose] public section

namespace KFOL.Owner.Several

open Equational FiniteBasis WinnerSet

variable {D R M : Type*}

namespace Ops

variable (A : Ops D M) (r : M)

def action (i : D) (a b x : M) := A.h i r (A.f x a) b

def test : Option D → M → M → M
  | none, a, x => A.f (A.f x a) r
  | some i, a, x => A.h i r (A.f x r) a

@[simp] theorem test_none (a x : M) : A.test r none a x = A.f (A.f x a) r := rfl

@[simp] theorem test_some (i : D) (a x : M) :
    A.test r (some i) a x = A.h i r (A.f x r) a := rfl

end Ops

/-- The one-owner presentations with a common reset and one mixed law. -/
structure Paths (A : Ops D M) : Prop where
  laws : ∀ i, Laws A.f (A.h i)
  mixed : ∀ (i j : D) (r t a b x : M),
    A.test r (some i) t (A.action r j a b (A.test r (some i) t x)) =
    A.test r (some i) t (A.action r j a b x)

theorem actual_mixed (i j : R) (r t a b x : WinnerSet R) :
    let T := fun y : WinnerSet R => (choice i (y.reset r) t).reset r
    let F := fun y : WinnerSet R => (choice j (y.reset a) b).reset r
    T (F (T x)) = T (F x) := by
  classical
  dsimp only
  by_cases hr : r.Ambiguous
  · by_cases ht : t = singleton i
    · simp [choice, ht]
    have test (y : WinnerSet R) :
        (choice i (y.reset r) t).reset r = ((y.union r).union t).union r := by
      have h := (ambiguous_reset y r).mpr hr
      rw [choice, ite_eq_right (not_or.mpr ⟨h i,ht⟩), reset_of_ambiguous _ _ hr,
        reset_of_ambiguous _ _ hr]
    by_cases hb : b = singleton j
    · simp [choice, hb]
    by_cases ha : a.Ambiguous
    · have act (y : WinnerSet R) :
          (choice j (y.reset a) b).reset r = ((y.union a).union b).union r := by
        have h := (ambiguous_reset y a).mpr ha
        rw [choice, ite_eq_right (not_or.mpr ⟨h j,hb⟩), reset_of_ambiguous _ _ hr,
          reset_of_ambiguous _ _ ha]
      rw [test, test, act, test, act]
      apply Subtype.ext
      ext k
      simp only [val_union, Set.mem_union]
      tauto
    · have hh (y : WinnerSet R) : y.reset a = a := by simp [reset,ha]
      simp only [hh]
  · have hh (y : WinnerSet R) : y.reset r = r := by simp [reset,hr]
    simp only [hh]

theorem one_eval (ι : D ↪ R) (d : D) {V : Type*} (v : V → WinnerSet R)
    (p : Owner.Term Unit V) :
    letI := oneOwnerStructure (ι d)
    ((players ι).reduct d).eval v p = p.realize v := by
  let _ := oneOwnerStructure (ι d)
  induction p using Term.induction_owner with
  | var => rfl
  | step _ _ hx hy => rw [Ops.step, hx, hy]; rfl
  | guarded _ _ _ _ hx hy hz => rw [Ops.guarded, hx, hy, hz]; rfl

theorem Transfers.paths {ι : D ↪ R} {A : Ops D M} {n : ℕ}
    (h : Transfers (players ι) A n) (n5 : 5 ≤ n) (three : Fin 3 ↪ R) : Paths A := by
  constructor
  · intro d
    let _ := (A.reduct d).model
    let _ := oneOwnerStructure (ι d)
    have hm : Models Compact.theory M := by
      rintro e ⟨i,rfl⟩
      obtain ⟨k,hk,_⟩ := exists_role_outside_pair three (ι d) (ι d)
      apply h.reduct d (Compact.equation i) n5
      intro v
      change ((players ι).reduct d).eval v _ = ((players ι).reduct d).eval v _
      rw [one_eval, one_eval]
      exact (Compact.isBasis_winnerSet three (ι d) k hk).models _ ⟨i,rfl⟩ v
    exact (Compact.models_laws hm).recover.to_full
  · intro i j r t a b x
    let v : Fin 5 → Owner.Term D (Fin 5) := fun i => .var i
    let T := fun y => Term.guarded i (v 0) (Term.step y (v 0)) (v 1)
    let F := fun y => Term.guarded j (v 0) (Term.step y (v 2)) (v 3)
    exact h.terms (by simpa using n5) (T (F (T (v 4)))) (T (F (v 4)))
      (fun u => actual_mixed (ι i) (ι j) (u 0) (u 1) (u 2) (u 3) (u 4)) ![r,t,a,b,x]

namespace Paths

variable {A : Ops D M} (L : Paths A)

include L

theorem diagonal (i : D) (r t x : M) : A.test r none t x = A.action r i t t x := by
  let l := L.laws i
  rw [Ops.test_none, Ops.action, l.reset_back r t x, l.G_def, ← l.h_back]

theorem root (i : D) (r x : M) : A.action r i r r x = A.f x r :=
  (L.laws i).K_root _ _

theorem repeat_test (q : Option D) (j : D) (r t a b x : M) :
    A.test r q t (A.action r j a b (A.test r q t x)) =
    A.test r q t (A.action r j a b x) := by
  cases q with
  | some i => exact L.mixed i j r t a b x
  | none =>
    simp only [L.diagonal j, Ops.action]
    simpa only [← (L.laws j).h_back] using (L.laws j).F_band r t t a b x

theorem act_join (i : D) (r a b x y : M) :
    A.action r i a b (A.f (A.f x r) (A.f y r)) =
      A.f (A.action r i a b x) (A.action r i a b y) := by
  let l := L.laws i
  simpa only [Ops.action, l.R3, ← l.h_back, l.h_root] using l.F_join r a b x y

theorem act_fixed (i : D) (r a b x : M) :
    A.action r i a b (A.f x r) = A.action r i a b x :=
  ((L.laws i).h_back r a b x).symm

theorem act_right (i : D) (r a b x : M) :
    A.action r i a b (A.test r (some i) b x) = A.action r i a b x := by
  simpa only [Ops.test_some, Ops.action, ← (L.laws i).h_back] using (L.laws i).F_Kb r a b x

theorem act_left (i : D) (r a b x : M) :
    A.action r i a b (A.test r none a x) = A.action r i a b x := by
  simp only [Ops.test_none, Ops.action, ← (L.laws i).h_back, ← (L.laws i).reset_back]

end Paths
end KFOL.Owner.Several
