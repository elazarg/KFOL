module

public import KFOL.Equational.Rooted.Combined

/-! # Recovering idempotence without paying for two separate laws

Precompose every argument of f with the diagonal of g and postcompose
g with the diagonal of f. The two modified diagonals are then the same.
-/

@[expose] public section

namespace KFOL.Equational.Rooted

variable {σ : ℕ → Type*} {M V : Type*} [(language σ).Structure M]

def diag (f : Op σ) (p : Term σ V) : Term σ V := .func f.2 (fun _ => p)

def d (f : Op σ) (x : M) : M := op f.2 (fun _ => x)

theorem realize_diag (f : Op σ) (p : Term σ V) (v : V → M) :
    (diag f p).realize v = d f (p.realize v) := rfl

def unit (f : Op σ) : Identity σ := ⟨1,diag f (.var 0),.var 0⟩

def double (f g : Op σ) : Identity σ := ⟨1,diag f (diag g (.var 0)),.var 0⟩

theorem holds_unit (f : Op σ) : (unit f).Holds M ↔ ∀ x : M, d f x = x :=
  ⟨fun h x => h (fun _ => x),fun h v => h (v (0 : Fin 1))⟩

theorem holds_double (f g : Op σ) :
    (double f g).Holds M ↔ ∀ x : M, d f (d g x) = x :=
  ⟨fun h x => h (fun _ => x),fun h v => h (v (0 : Fin 1))⟩

open scoped Classical in
noncomputable def modified (f g : Op σ) : Term σ V → Term σ V
  | .var x => .var x
  | @FirstOrder.Language.Term.func _ _ k h a =>
    if (⟨k,h⟩ : Op σ) = f then .func h (fun i => diag g (modified f g (a i)))
    else if (⟨k,h⟩ : Op σ) = g then diag f (.func h (fun i => modified f g (a i)))
    else .func h (fun i => modified f g (a i))

noncomputable def packed (f g : Op σ) (e : Identity σ) : Identity σ :=
  ⟨e.arity,diag f (modified f g e.lhs),modified f g e.rhs⟩

theorem modified_constant {f g : Op σ} (hd : (double f g).Holds M)
    (others : ∀ h, h ≠ f → h ≠ g → (unit h).Holds M) (x : M) (t : Term σ V) :
    (modified f g t).realize (fun _ => x) = x := by
  classical
  induction t with
  | var => rfl
  | @func k h a ih =>
    rw [modified]
    split_ifs with one two
    · simp only [FirstOrder.Language.Term.realize,diag,ih]
      have he := (holds_double _ _).mp hd x
      rw [← one] at he
      exact he
    · simp only [FirstOrder.Language.Term.realize,diag,ih]
      have he := (holds_double _ _).mp hd x
      rw [← two] at he
      exact he
    · simp only [FirstOrder.Language.Term.realize,ih]
      exact (holds_unit _).mp (others ⟨k,h⟩ one two) x

theorem modified_eq (idem : Idem σ M) (f g : Op σ) (v : V → M) (t : Term σ V) :
    (modified f g t).realize v = t.realize v := by
  classical
  have dd (h : Op σ) (x : M) : d h x = x := idem h.2 x
  induction t with
  | var => rfl
  | @func k h a ih =>
    rw [modified]
    split_ifs <;> simp only [realize_diag,FirstOrder.Language.Term.realize,ih,dd]

theorem holds_packed (idem : Idem σ M) (f g : Op σ) (e : Identity σ) :
    (packed f g e).Holds M ↔ e.Holds M := by
  have dd (x : M) : d f x = x := idem f.2 x
  have he (v : Fin e.arity → M) :
      (packed f g e).lhs.realize v = (packed f g e).rhs.realize v ↔
        e.lhs.realize v = e.rhs.realize v := by
    simp only [packed,realize_diag,modified_eq idem,dd]
  exact ⟨fun h v => (he v).mp (h v), fun h v => (he v).mpr (h v)⟩

theorem unpack {f g : Op σ} {e : Identity σ} (hd : (double f g).Holds M)
    (hp : (packed f g e).Holds M)
    (others : ∀ h, h ≠ f → h ≠ g → (unit h).Holds M) : Idem σ M ∧ e.Holds M := by
  have hf (x : M) : d f x = x := by
    have h : d f ((modified f g e.lhs).realize (fun _ => x)) =
        (modified f g e.rhs).realize (fun _ => x) := hp _
    rwa [modified_constant hd others,modified_constant hd others] at h
  have hg (x : M) : d g x = x := by rw [← hf (d g x), (holds_double _ _).mp hd]
  have idem : Idem σ M := by
    intro k h x
    change d (⟨k,h⟩ : Op σ) x = x
    by_cases eq : (⟨k,h⟩ : Op σ) = f
    · rw [eq,hf]
    by_cases ne : (⟨k,h⟩ : Op σ) = g
    · rw [ne,hg]
    exact (holds_unit _).mp (others _ eq ne) x
  exact ⟨idem,(holds_packed idem f g e).mp hp⟩

end KFOL.Equational.Rooted
