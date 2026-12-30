module

public import KFOL.Equational.Completeness
public import KFOL.Equational.Locality
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fintype.Pi

/-! # Finite axiomatization up to a variable bound

For a finite algebra of finite signature, choose a term for each realizable
table. It suffices to give equations for variables and for one operation
applied to representatives. The equations never need a fresh variable.
-/

@[expose] public section

namespace KFOL.Equational.Tables

open FirstOrder

universe u v

variable (σ : ℕ → Type u) (M : Type v) [(language σ).Structure M] (n : ℕ)

def table (p : Term σ (Fin n)) : (Fin n → M) → M := fun v => p.realize v

abbrev Row := ↥(Set.range (table σ M n))

noncomputable def rep (x : Row σ M n) : Term σ (Fin n) := x.property.choose

noncomputable def normal (p : Term σ (Fin n)) : Term σ (Fin n) :=
  rep σ M n ⟨table σ M n p,p,rfl⟩

theorem correct (p : Term σ (Fin n)) (v : Fin n → M) :
    (normal σ M n p).realize v = p.realize v :=
  congrFun (show table σ M n (normal σ M n p) = table σ M n p from
    (show table σ M n p ∈ Set.range (table σ M n) from ⟨p,rfl⟩).choose_spec) v

theorem same {p q : Term σ (Fin n)} (h : ∀ v : Fin n → M, p.realize v = q.realize v) :
    normal σ M n p = normal σ M n q :=
  congrArg (rep σ M n) (Subtype.ext (funext h))

abbrev Task := Σ f : (Σ k, σ k), Fin f.1 → Row σ M n

noncomputable def node (z : Task σ M n) : Term σ (Fin n) :=
  .func z.1.2 (fun i => rep σ M n (z.2 i))

noncomputable def basic : Set (Term σ (Fin n)) :=
  Set.range Language.Term.var ∪ Set.range (node σ M n)

noncomputable def equation (t : Term σ (Fin n)) : Identity σ :=
  ⟨n,t,normal σ M n t⟩

noncomputable def theory : Theory σ :=
  ⋃ i : Fin (n + 1), equation σ M i.val '' basic σ M i.val

theorem finite [Finite (Σ k, σ k)] [Finite M] : (theory σ M n).Finite :=
  Set.finite_iUnion fun _ =>
    ((Set.finite_range _).union (Set.finite_range _)).image _

theorem bound : HasVariableBound (theory σ M n) n := by
  intro e he
  obtain ⟨i,_,_,rfl⟩ := Set.mem_iUnion.mp he
  exact (Finset.card_le_card (Finset.subset_univ _)).trans
    (by rw [Finset.card_univ,Fintype.card_fin]; exact Nat.le_of_lt_succ i.isLt)

theorem models : Models (theory σ M n) M := by
  intro e he v
  obtain ⟨i,x,_,rfl⟩ := Set.mem_iUnion.mp he
  exact (correct σ M _ x v).symm

variable {m : ℕ}

theorem reduce_basic (hm : m ≤ n) (x : Term σ (Fin m)) (hx : x ∈ basic σ M m) :
    Derives (theory σ M n) x (normal σ M m x) := by
  have h : equation σ M m x ∈ theory σ M n :=
    Set.mem_iUnion.mpr ⟨⟨m,Nat.lt_succ_of_le hm⟩, x, hx, rfl⟩
  simpa only [equation, subst_var] using
    Derives.of_mem _ h (fun j => (.var j : Term σ (Fin m)))

theorem normalize (hm : m ≤ n) (t : Term σ (Fin m)) :
    Derives (theory σ M n) t (normal σ M m t) := by
  induction t with
  | var j => exact reduce_basic σ M n hm _ (.inl ⟨j,rfl⟩)
  | @func k f args ih =>
    let xs := fun i => normal σ M m (args i)
    let z : Task σ M m := ⟨⟨k,f⟩, fun i => ⟨_,args i,rfl⟩⟩
    have hx : Language.Term.func f xs ∈ basic σ M m := .inr ⟨z,rfl⟩
    have he : normal σ M m (.func f xs) = normal σ M m (.func f args) := by
      apply same
      intro v
      simp only [Language.Term.realize, xs, correct]
    rw [← he]
    exact (Derives.func f args xs ih).trans (reduce_basic σ M n hm _ hx)

theorem derive (e : Identity σ) (hm : e.arity ≤ n) (valid : e.Holds M) :
    Derives (theory σ M n) e.lhs e.rhs := by
  apply (normalize σ M n hm e.lhs).trans
  rw [same σ M _ (p := e.lhs) (q := e.rhs) valid]
  exact (normalize σ M n hm e.rhs).symm

end KFOL.Equational.Tables
