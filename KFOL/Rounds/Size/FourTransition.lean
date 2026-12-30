module

public import KFOL.Rounds.Size.FourVector

/-! # Checking congruence transitions

A row of a cycle specifies a set of residues, a factor to remove
locally, and the next set. If the quotient needs extra precision,
the check covers every lift to the larger modulus.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size.Four

def lifts (k : ℕ) :=
  (List.range k).flatMap fun a => (List.range k).flatMap fun b =>
    (List.range k).flatMap fun c => (List.range k).map fun d => Vector.mk a b c d

private theorem rem_in (v : Vector) {k : ℕ} (pos : 0 < k) : v.rem k ∈ lifts k := by
  simp only [lifts,List.mem_flatMap,List.mem_map,List.mem_range]
  exact ⟨_,Nat.mod_lt v.a pos,_,Nat.mod_lt v.b pos,_,Nat.mod_lt v.c pos,
    _,Nat.mod_lt v.d pos,rfl⟩

def passes (m n g k : ℕ) (pre post : List Vector) : Bool :=
  pre.all fun x => (lifts k).all fun l =>
    let y := (x.plus (l.scale m)).next.rem (g*n)
    decide (y.rem g = ⟨0,0,0,0⟩ ∧ y.divide g ∈ post)

variable {v : Vector} {m n g k : ℕ} {pre post : List Vector}

theorem transition (h : v.rem m ∈ pre) (pos : 0 < k) (size : g*n ∣ m*k)
    (ok : passes m n g k pre post = true) :
    ∃ w : Vector, w.scale g = v.next ∧ w.rem n ∈ post := by
  have test := List.all_eq_true.mp (List.all_eq_true.mp ok _ h) _ (rem_in (v.divide m) pos)
  simp only [v.lift_eq,decide_eq_true_eq] at test
  have eq : (v.rem (m*k)).next.rem (g*n) = v.next.rem (g*n) := by
    rw [← Vector.rem_rem _ size,Vector.next_rem,Vector.rem_rem _ size]
  rw [eq,Vector.rem_rem _ (dvd_mul_right _ _),Vector.rem_divide] at test
  exact ⟨v.next.divide g,v.next.exact_divide test.1,test.2⟩

def stable (m k : ℕ) (rows : List Vector) : Bool :=
  rows.all fun r => decide ((r.scale k).rem m ∈ rows)

theorem cancel_unit (h : (v.scale g).rem m ∈ pre)
    (inv : k*g ≡ 1 [MOD m]) (ok : stable m k pre = true) : v.rem m ∈ pre := by
  have test := of_decide_eq_true (List.all_eq_true.mp ok _ h)
  have eq : (v.scale (k*g)).rem m = v.rem m := by
    simp only [Vector.scale,Vector.rem,Vector.mk.injEq]
    simpa only [one_mul,Nat.ModEq] using And.intro (inv.mul_right v.a) (And.intro (inv.mul_right v.b)
      (And.intro (inv.mul_right v.c) (inv.mul_right v.d)))
  rw [Vector.scale_rem,Vector.scale_scale,eq] at test
  exact test

def primitive (p : ℕ) (rows : List Vector) : Bool :=
  rows.all fun r => decide (r.rem p ≠ ⟨0,0,0,0⟩)

theorem no_factor (h : v.rem m ∈ pre) {p : ℕ} (d : p ∣ m)
    (ok : primitive p pre = true) : v.rem p ≠ ⟨0,0,0,0⟩ := by
  have test := of_decide_eq_true (List.all_eq_true.mp ok _ h)
  rwa [Vector.rem_rem _ d] at test

end KFOL.Rounds.Game.Size.Four
