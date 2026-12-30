module

public import KFOL.Equational.Rooted.Chain
public import KFOL.Equational.Rooted.Factors

/-! # A single identity under idempotence -/

@[expose] public section

namespace KFOL.Equational.Rooted

universe u v w

variable {σ : ℕ → Type u} {M : Type v} [(language σ).Structure M]

/-- It suffices to recover a previous basis in models of the new axioms. -/
theorem replace_basis {T U : Theory σ} (basis : IsBasis M T) (ok : Models U M)
    (recover : ∀ (N : Type u) [(language σ).Structure N], Models U N → Models T N) :
    IsBasis M U := by
  intro e
  refine ⟨fun he => ?_,fun h => h.sound _ ok⟩
  apply derives_of_valid_in_models
  intro N _ _ hm
  exact ((basis e).mp he).sound N (recover N hm)

namespace Product

variable {P : Product σ} (F : P.Factors) (Y : P.Chain)

/-- The combined identity is A Y = (Y r)(B r). -/
noncomputable def combined : Identity σ :=
  let a : Term σ (F.V ⊕ Y.V) := F.left.relabel Sum.inl
  let b : Term σ (F.V ⊕ Y.V) := F.right.relabel Sum.inl
  let y := Y.term.relabel (Sum.inr : Y.V → F.V ⊕ Y.V)
  let r : Term σ (F.V ⊕ Y.V) := .var (Sum.inr Y.r)
  bind (P.times a y) (P.times (P.times y r) (P.times b r))

theorem holds_combined :
    (combined F Y).Holds M ↔
    ∀ (u : F.V → M) (v : Y.V → M), P.mul (F.left.realize u) (Y.term.realize v) =
      P.mul (P.mul (Y.term.realize v) (v Y.r)) (P.mul (F.right.realize u) (v Y.r)) := by
  unfold combined
  rw [holds_bind]
  constructor
  · intro h u v
    have hh := h (Sum.elim u v)
    simp only [realize_times, FirstOrder.Language.Term.realize_relabel,
      FirstOrder.Language.Term.realize_var] at hh
    exact hh
  · intro h w
    simp only [realize_times, FirstOrder.Language.Term.realize_relabel,
      FirstOrder.Language.Term.realize_var]
    exact h (w ∘ Sum.inl) (w ∘ Sum.inr)

theorem valid_combined (law : P.Laws M) (ok : Valid M F.left F.right) :
    (combined F Y).Holds M := by
  apply (holds_combined F Y).mpr
  intro u v
  have fixed := law.closure.term_fixed Y.term v
  rw [Y.rooted] at fixed
  rw [ok]
  simpa only [fixed] using law.swap (F.right.realize u) (Y.term.realize v) (v Y.r)

theorem calibrates (idem : Idem σ M) (h : (combined F Y).Holds M) :
    Y.Calibrates M := by
  intro v z
  simpa only [Idem.constant idem] using (holds_combined F Y).mp h (fun _ => z) v

theorem separates (law : P.Closure M) (h : (combined F Y).Holds M) :
    Valid M F.left F.right := by
  intro u
  have hl := law.term_fixed F.left u
  have hr := law.term_fixed F.right u
  rw [F.lhs] at hl
  rw [F.rhs] at hr
  have e := (holds_combined F Y).mp h u (fun _ => u F.s)
  rwa [Idem.constant law.idem,hl,hr,P.self law.idem,law.unit _ _ hr] at e

/-- Compress any finite set of valid equations into one. The compression
only presupposes idempotence of the symbols in the target model. -/
theorem combine [Finite (Op σ)] (law : P.Laws M) (pres : Preserves P.port M)
    {T : Theory σ} (fin : T.Finite) (ok : Models T M) :
    ∃ e : Identity σ, e.Holds M ∧
      ∀ (N : Type w) [(language σ).Structure N], Idem σ N → e.Holds N → Models T N := by
  classical
  let _ := Fintype.ofFinite (Op σ)
  let l := fin.toFinset.toList
  let ops := (Finset.univ : Finset (Op σ)).toList
  have mem (t : Identity σ) : t ∈ l ↔ t ∈ T := by simp [l]
  have all : ∀ f, f ∈ ops := by simp [ops]
  have valid : ∀ t ∈ l, t.Holds M := fun t ht => ok t ((mem t).mp ht)
  have roots : ∀ t ∈ l, root P.port t.lhs = root P.port t.rhs :=
    fun t ht => pres t (valid t ht)
  let F := Factors.build P l
  let Y := Chain.build P ops
  refine ⟨combined F Y,valid_combined F Y law (Factors.valid P l valid),?_⟩
  intro N _ idem he
  have close := Chain.closure ops all idem (calibrates F Y idem he)
  intro t ht
  exact Factors.unpack P l roots close (separates F Y close he) t ((mem t).mpr ht)

end Product
end KFOL.Equational.Rooted
