module

public import KFOL.Equational.Rooted.Lower

/-! # Why one equation cannot suffice in a regular signature

An algebra with a two-element semilattice inside it detects whether an
equation has just one variable. Any proposed single axiom must then
hold either in a constant algebra or in every projection algebra.
-/

@[expose] public section

namespace KFOL.Equational.Rooted

variable {σ : ℕ → Type*} {V M : Type*} [(language σ).Structure M]

/-- The only case of content preservation used below is one-variable terms. -/
def Only (j : V) : Term σ V → Prop
  | .var i => i = j
  | .func _ a => ∀ i, Only j (a i)

def Regular (σ : ℕ → Type*) (M : Type*) [(language σ).Structure M] :=
  ∀ e : Identity σ, e.Holds M → ∀ j, Only j e.lhs ↔ Only j e.rhs

theorem only_root (port : Port σ) (j : V) (t : Term σ V) (h : Only j t) :
    root port t = j := by
  induction t with
  | var => exact h
  | func f a ih => exact ih (port f) (h _)

@[instance_reducible] def zeroOps (σ : ℕ → Type*) : (language σ).Structure Bool where
  funMap _ _ := false
  RelMap f := nomatch f

theorem bare {T : Theory σ} (idem : Idem σ M) (basis : IsBasis M T) (f : Op σ) :
    ∃ e ∈ T, ∃ j, e.lhs = .var j ∨ e.rhs = .var j := by
  classical
  let _ := zeroOps σ
  by_contra no
  have eval (e : Identity σ) (he : e ∈ T) (t : Term σ (Fin e.arity))
      (ht : e.lhs = t ∨ e.rhs = t) (v : Fin e.arity → Bool) : t.realize v = false := by
    cases t with
    | var x => exact (no ⟨e,he,x,ht⟩).elim
    | func => rfl
  have model : Models T Bool := fun e he v =>
    (eval e he _ (.inl rfl) v).trans (eval e he _ (.inr rfl) v).symm
  have valid : (unit f).Holds M := (holds_unit _).mpr (idem f.2)
  have bad := (holds_unit _).mp ((basis.inVariety model).2 _ valid) true
  exact Bool.false_ne_true bad

@[instance_reducible] def projection (port : Port σ) : (language σ).Structure Bool where
  funMap f a := a (port f)
  RelMap f := nomatch f

theorem eval_projection (port : Port σ) (t : Term σ V) (v : V → Bool) :
    letI := projection port
    t.realize v = v (root port t) := by
  let _ := projection port
  induction t with
  | var => rfl
  | func f a ih => exact ih _

theorem projection_forced {P : Product σ} (law : P.Laws M)
    (other : Port σ) (all : letI := projection other
                          ∀ e : Identity σ, e.Holds M → e.Holds Bool) :
    ∀ {k} (f : σ k), other f = P.port f := by
  let _ := projection other
  have force {X : Type} [Fintype X] (s t : Term σ X) (ok : Valid M s t) :
      root other s = root other t := by
    classical
    have h := (holds_bind s t).mp (all _ ((holds_bind _ _).mpr ok))
    let v := fun j => decide (j = root other t)
    have e := h v
    rw [eval_projection,eval_projection] at e
    simpa [v] using e
  have right : root other P.term = true := by
    let x : Term σ Bool := .var false
    let y : Term σ Bool := .var true
    have he := force (P.times x (P.times y x)) (P.times y (P.times x x)) (by
      intro v
      simp only [Product.realize_times]
      exact law.commute _ _ _)
    cases h : root other P.term with
    | true => rfl
    | false =>
      simp only [Product.times,root_subst,h,Bool.false_eq_true,ite_false] at he
      exact Bool.false_ne_true he |>.elim
  intro k f
  let w : Term σ (Fin k) := .func f (fun j => .var j)
  let q : Term σ (Fin k) := .var (P.port f)
  have eq := force (P.times w q) w (by
    intro v
    rw [Product.realize_times]
    exact law.fixed f v)
  rw [Product.times,root_subst,right] at eq
  exact eq.symm

theorem two_le {T : Theory σ} {P : Product σ} (law : P.Laws M)
    (reg : Regular σ M) {k} (f : σ k) (arity : 2 ≤ k)
    (fin : T.Finite) (basis : IsBasis M T) : 2 ≤ T.ncard := by
  classical
  obtain ⟨e,he,j,side⟩ := bare law.idem basis ⟨k,f⟩
  have both : Only j e.lhs ∧ Only j e.rhs := by
    have iff := reg e (basis.models e he) j
    rcases side with hl | hr
    · have l : Only j e.lhs := by rw [hl]; rfl
      exact ⟨l,iff.mp l⟩
    · have r : Only j e.rhs := by rw [hr]; rfl
      exact ⟨iff.mpr r,r⟩
  obtain ⟨z,ne⟩ : ∃ z : Fin k, z ≠ P.port f := by
    let _ : Nontrivial (Fin k) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
    exact exists_ne _
  let other : Port σ := fun {n} g => if h : k = n then Fin.cast h z else P.port g
  let _ := projection other
  by_contra hn
  have model : Models T Bool := by
    intro a ha
    have eq : a = e := by
      by_contra bad
      have sub : ({a,e} : Set (Identity σ)) ⊆ T := Set.insert_subset ha (Set.singleton_subset_iff.mpr he)
      have := Set.ncard_le_ncard sub fin
      simp [bad] at this
      omega
    subst a
    intro v
    rw [eval_projection,eval_projection,only_root other j _ both.1,only_root other j _ both.2]
  have eq := projection_forced law other (basis.inVariety model).2 f
  exact ne (by simpa [other] using eq)

/-- Minimize over finite bases. The upper bound supplies one of exactly
the indicated size. -/
def Minimum (σ : ℕ → Type*) (M : Type*) [(language σ).Structure M] (n : ℕ) :=
  (∃ T : Theory σ, T.Finite ∧ IsBasis M T ∧ T.ncard = n) ∧
  ∀ T : Theory σ, T.Finite → IsBasis M T → n ≤ T.ncard

theorem minimum [Finite (Op σ)] {P : Product σ} (law : P.Laws M)
    (pres : Preserves P.port M) (fb : HasFiniteBasis σ M)
    (two : 2 ≤ Nat.card (Op σ) ∨ Regular σ M ∧ ∃ k, 2 ≤ k ∧ Nonempty (σ k)) :
    Minimum σ M (max 2 (Nat.card (Op σ))) := by
  have ne : Nonempty (Op σ) := by
    rcases two with h | ⟨_,k,_,⟨f⟩⟩
    · exact (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (Op σ))).1
    · exact ⟨⟨k,f⟩⟩
  have minimal : ∀ T : Theory σ, T.Finite → IsBasis M T → max 2 (Nat.card (Op σ)) ≤ T.ncard := by
    intro U fu basis
    have card := lower P.port law.idem pres fu basis
    refine max_le ?_ card
    rcases two with h | ⟨reg,k,arity,⟨f⟩⟩
    · exact h.trans card
    · exact two_le law reg f arity fu basis
  obtain ⟨U,fu,basis,size⟩ := upper law pres fb
  exact ⟨⟨U,fu,basis,le_antisymm size (minimal U fu basis)⟩,minimal⟩

end KFOL.Equational.Rooted
