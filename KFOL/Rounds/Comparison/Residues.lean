module

public import KFOL.Rounds.Comparison.Stage
public import GameTheory.Math.Probability.Uniform
public import Mathlib.Algebra.Group.Fin.Basic

/-! # Compiling stochastic prizes into one simultaneous round

Each active player appends a residue to her move. The sum of the residues
selects a winner from the prize list of the joint move. At equilibrium every
player could independently refresh her own residue. Summing those guarantees
rules out any distortion of the winner law, even if a player's move and
residue are correlated. No extra player or round is needed.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Comparison
open GameTheory.Math.Probability
open GameTheory.Languages.Bridges.FOSGToEFG

universe u v w
variable {I : Type u} {R : Type v} {A : I → Type w} {m : ℕ} [NeZero m]

/-- The residue is chosen simultaneously with the original action. -/
abbrev Tagged (A : I → Type w) (m : ℕ) (i : I) := A i × Fin m

def forget (σ : Mix (Tagged A m)) : Mix A := fun i => (σ i).map Prod.fst

def refresh {X : Type*} (m : ℕ) [NeZero m] (μ : PMF X) : PMF (X × Fin m) :=
  μ.bind fun x => (uniformLaw (Fin m)).map (Prod.mk x)

@[simp] theorem refresh_fst {X : Type*} (m : ℕ) [NeZero m] (μ : PMF X) :
    (refresh m μ).map Prod.fst = μ := by
  rw [refresh, PMF.map_bind]
  simp only [PMF.map_comp, show ∀ x : X, (Prod.fst ∘ (Prod.mk x : Fin m → _)) =
    Function.const (Fin m) x from fun _ => rfl, PMF.map_const, PMF.bind_pure]

private theorem uniform_shift (t : Fin m) :
    (uniformLaw (Fin m)).map (Equiv.addLeft t) = uniformLaw (Fin m) := by
  ext y
  obtain ⟨x,rfl⟩ := (Equiv.addLeft t).surjective y
  rw [pmf_map_apply_of_injective _ (Equiv.addLeft t).injective]
  rfl

private theorem refresh_shift {X : Type*} (μ : PMF X) (t : Fin m) :
    (refresh m μ).map (fun v => (v.1, t + v.2)) = refresh m μ := by
  rw [refresh, PMF.map_bind]
  apply congrArg (PMF.bind μ)
  funext x
  rw [PMF.map_comp]
  exact (PMF.map_comp (Equiv.addLeft t) (uniformLaw (Fin m)) (Prod.mk x)).symm.trans
    (congrArg (PMF.map (Prod.mk x)) (uniform_shift t))

variable [Fintype I]

/-- A stochastic prize means a uniform draw from the cell's list. -/
def prize (f : ((i : I) → A i) → Fin m → R) (x : (i : I) → A i) : PMF R :=
  (uniformLaw (Fin m)).map (f x)

/-- A deterministic winner, using the sum in the finite cyclic group. -/
def select (f : ((i : I) → A i) → Fin m → R) (x : (i : I) → Tagged A m i) : R :=
  f (fun i => (x i).1) (∑ i, (x i).2)

variable (f : ((i : I) → A i) → Fin m → R)

theorem outcome_forget (σ : Mix (Tagged A m)) :
    outcome (prize f) (forget σ) =
      (independentProduct σ).bind fun x => prize f (fun i => (x i).1) := by
  unfold outcome forget
  rw [← independentProduct_map σ (fun _ => Prod.fst), PMF.bind_map]
  rfl

variable [DecidableEq I]

private def turn (i : I) (t : Fin m) (j : I) (v : Tagged A m j) : Tagged A m j :=
  (v.1, (if j = i then t else 0) + v.2)

private theorem turn_independent (σ : Mix (Tagged A m)) (i : I)
    (μ : PMF (A i)) (hi : σ i = refresh m μ) (t : Fin m) :
    (independentProduct σ).map (fun x j => turn i t j (x j)) = independentProduct σ := by
  rw [independentProduct_map σ (turn (A := A) i t)]
  apply congrArg independentProduct
  funext j
  by_cases h : j = i
  · subst j
    have he : turn (A := A) i t i = fun v => (v.1, t + v.2) := by
      funext v
      simp only [turn, ite_true]
    rw [he, hi, refresh_shift]
  · have he : turn (A := A) i t j = id := by
      funext v
      simp only [turn, h, ite_false, zero_add, Prod.mk.eta, id_eq]
    rw [he, PMF.map_id]

private theorem turn_select (x : (i : I) → Tagged A m i) (i : I) :
    (uniformLaw (Fin m)).map (fun t => select f (fun j => turn i t j (x j))) =
      prize f (fun j => (x j).1) := by
  have e (t : Fin m) : select f (fun j => turn i t j (x j)) =
      f (fun j => (x j).1) (Equiv.addLeft (∑ j, (x j).2) t) := by
    simp [turn, select, Finset.sum_add_distrib, add_comm t]
  simp_rw [e]
  rw [show (fun t => f (fun j => (x j).1) (Equiv.addLeft (∑ j, (x j).2) t)) =
    f (fun j => (x j).1) ∘ Equiv.addLeft (∑ j, (x j).2) from rfl,
    ← PMF.map_comp, uniform_shift]
  rfl

/-- A single uncorrelated uniform residue suffices for the exact law. -/
theorem outcome_refresh (σ : Mix (Tagged A m)) (i : I) (μ : PMF (A i))
    (hi : σ i = refresh m μ) :
    outcome (PMF.pure ∘ select f) σ = outcome (prize f) (forget σ) := by
  let p := independentProduct σ
  let u := uniformLaw (Fin m)
  let g (t : Fin m) (x : (j : I) → Tagged A m j) := PMF.pure (select f fun j => turn i t j (x j))
  have eq (t : Fin m) : p.bind (g t) = p.map (select f) :=
    (PMF.map_comp (fun (x : (j : I) → Tagged A m j) j => turn (A := A) i t j (x j)) p (select f)).symm.trans
      (congrArg (PMF.map (select f)) (turn_independent σ i μ hi t))
  rw [outcome_forget]
  calc
    _ = u.bind (fun t => p.bind (g t)) := by simp only [eq, PMF.bind_const]; rfl
    _ = p.bind (fun x => u.bind fun t => g t x) := PMF.bind_comm _ _ _
    _ = _ := congrArg (PMF.bind p) (funext fun x => turn_select f x i)

omit [Fintype I] [NeZero m] in
theorem forget_update (σ : Mix (Tagged A m)) (i : I) (τ : PMF (Tagged A m i)) :
    forget (Function.update σ i τ) = Function.update (forget σ) i (τ.map Prod.fst) := by
  funext j
  by_cases e : j = i
  · subst j
    simp only [forget, Function.update_self]
  simp only [forget, Function.update_of_ne e]

theorem against_refresh (σ : Mix (Tagged A m)) (i : I) (μ : PMF (A i)) :
    outcome (PMF.pure ∘ select f) (Function.update σ i (refresh m μ)) =
      outcome (prize f) (Function.update (forget σ) i μ) := by
  rw [outcome_refresh f _ i μ (Function.update_self _ _ _), forget_update, refresh_fst]

variable (owner : I ↪ R)

/-- Passive victory must be independent of the sum at each fixed slot tuple.
This condition is vacuous when all winners are active. -/
def PassiveFixed : Prop :=
  ∀ r, r ∉ Set.range owner → ∀ x a b, f x a = r → f x b = r

omit [DecidableEq I] in
theorem passive_weight (fixed : PassiveFixed f owner)
    (σ : Mix (Tagged A m)) (r : R) (hr : r ∉ Set.range owner) :
    weights (outcome (prize f) (forget σ)) r =
      weights (outcome (PMF.pure ∘ select f) σ) r := by
  rw [outcome_forget]
  unfold weights outcome
  rw [toReal_bind_apply, toReal_bind_apply]
  apply congrArg (expect (independentProduct σ))
  funext x
  let y (j : I) := (x j).1
  let s : Fin m := ∑ j, (x j).2
  change ((((uniformLaw (Fin m)).map (f y)) r).toReal) = ((PMF.pure (f y s)) r).toReal
  by_cases h : f y s = r
  · have he : f y = Function.const (Fin m) r := funext fun b => fixed r hr y s b h
    rw [he, PMF.map_const]
    rfl
  · have he (b : Fin m) : r ≠ f y b := fun hb => h (fixed r hr y b s hb.symm)
    simp [PMF.map_apply, he]

variable [Fintype R]

private theorem no_loss {p q : PMF R} (h : ∀ r, weights p r ≤ weights q r) : p = q := by
  apply weights_injective
  funext r
  refine (h r).antisymm ?_
  by_contra! bad
  have hs := Finset.sum_lt_sum (s := Finset.univ) (fun r _ => h r)
    ⟨r,Finset.mem_univ r,bad⟩
  have hp : ∑ i, weights p i = 1 := (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights p)).2
  have hq : ∑ i, weights q i = 1 := (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights q)).2
  rw [hp,hq] at hs
  exact lt_irrefl _ hs

/-- Every equilibrium of the deterministic game projects to an equilibrium
of the original game with exactly the same law. -/
theorem stable_forget (fixed : PassiveFixed f owner) (σ : Mix (Tagged A m))
    (h : Stable owner (PMF.pure ∘ select f) σ) :
    Stable owner (prize f) (forget σ) ∧
      outcome (prize f) (forget σ) = outcome (PMF.pure ∘ select f) σ := by
  have dev (i : I) (μ : PMF (A i)) := h i (refresh m μ)
  simp_rw [against_refresh] at dev
  have eq : outcome (prize f) (forget σ) = outcome (PMF.pure ∘ select f) σ := by
    apply no_loss
    intro r
    by_cases hr : r ∈ Set.range owner
    · obtain ⟨i,rfl⟩ := hr
      simpa only [Function.update_eq_self] using dev i (forget σ i)
    exact (passive_weight f owner fixed σ r hr).le
  exact ⟨fun i μ => by rw [eq]; exact dev i μ, eq⟩

variable [Nontrivial I]

omit [Fintype R] in
/-- Uniform independent residues lift every original equilibrium. An opponent
still randomizes uniformly after any one player's deviation. -/
theorem stable_refresh (σ : Mix A) (h : Stable owner (prize f) σ) :
    Stable owner (PMF.pure ∘ select f) (fun i => refresh m (σ i)) ∧
      outcome (PMF.pure ∘ select f) (fun i => refresh m (σ i)) = outcome (prize f) σ := by
  let τ (i : I) := refresh m (σ i)
  have he : forget τ = σ := funext fun i => refresh_fst _ _
  have ho : outcome (PMF.pure ∘ select f) τ = outcome (prize f) σ := by
    obtain ⟨i,j,_⟩ := exists_pair_ne I
    rw [outcome_refresh f τ i (σ i) rfl, he]
  refine ⟨?_,ho⟩
  intro i μ
  obtain ⟨j,hj⟩ := exists_ne i
  change weights (outcome _ (Function.update τ i μ)) _ ≤ weights (outcome _ τ) _
  rw [ho, outcome_refresh f _ j (σ j) (Function.update_of_ne hj μ τ),
    forget_update, he]
  exact h i _

theorem compilation_laws (fixed : PassiveFixed f owner) :
    laws owner (PMF.pure ∘ select f) = laws owner (prize f) := by
  ext q
  constructor
  · rintro ⟨σ,h,rfl⟩
    obtain ⟨hn,he⟩ := stable_forget f owner fixed σ h
    exact ⟨_,hn,he.symm⟩
  · rintro ⟨σ,h,rfl⟩
    obtain ⟨hn,he⟩ := stable_refresh f owner σ h
    exact ⟨_,hn,he.symm⟩

variable [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [DecidableEq R]

/-- A single deterministic round realizes precisely the original lottery
equilibria as winner distributions, in any serialization order. -/
theorem compiled_values (fixed : PassiveFixed f owner) (order : ExplicitOrder R) :
    (oneRound owner (select f)).sequentialValues order = laws owner (prize f) :=
  (oneRound_values owner (select f) order).trans (compilation_laws f owner fixed)

omit [DecidableEq I] [Fintype R] [Nontrivial I] [DecidableEq R] in
theorem compiled_size (i : I) :
    (oneRound owner (select f)).size (owner i) + 1 = Fintype.card (A i) * m := by
  change sizes owner (Tagged A m) (owner i) + 1 = _
  rw [sizes_active]
  simp [Tagged, Fintype.card_prod]

end KFOL.Rounds.Game.Comparison
