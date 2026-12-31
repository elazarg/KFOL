module

public import KFOL.Results.Certificates
public import KFOL.Results.Algebra
public import KFOL.Reset.Minimum
public import KFOL.Owner.Several.BareCount
public import KFOL.Results.Games
public import KFOL.Rounds.FullAbstraction
public import KFOL.Rounds.Comparison.Rational
public import KFOL.Rounds.Filtering.Witness
public import KFOL.Rounds.Filtering.Face
public import KFOL.Rounds.Filtering.TwoLaws
public import KFOL.Rounds.Filtering.RationalVertex
public import KFOL.Rounds.Filtering.WholeEdge
public import KFOL.Rounds.Filtering.FiniteLists
public import KFOL.Rounds.Geometry.Shear
public import KFOL.Rounds.Geometry.Transfer
public import KFOL.Rounds.Geometry.Ternary
public import KFOL.Rounds.Geometry.Cubic
public import KFOL.Rounds.Predicates.Converse
public import KFOL.Rounds.Size.Reconstruction
public import KFOL.Rounds.Size.Vertex
public import KFOL.Rounds.Size.GridLower
public import KFOL.Rounds.Size.DigitBounds
public import KFOL.Rounds.Size.BinaryExact
public import KFOL.Rounds.Size.FibonacciUpper
public import KFOL.Rounds.Size.FourLower
public import KFOL.Rounds.Packing
public import KFOL.Rounds.Public.Simplex
public import KFOL.Definitions.PaperGames
public import KFOL.Query.Compilation
public import KFOL.Query.Relations
public import KFOL.Query.ZeroExtension
public import KFOL.Algebra.ChoiceDuality
public import KFOL.Core.TernaryInterpolation
public import KFOL.Core.MinorantPatches
public import KFOL.Core.MinorantFivePatches
public import KFOL.Core.FivePointInterpolation
public import KFOL.Core.SourceCertificates
public import KFOL.Core.SourceReciprocity
public import KFOL.Core.LocalNormalForm
public import KFOL.Core.RightPhaseClosure
public import KFOL.Core.CodedPostingObstruction
public import KFOL.Core.ProfileEnvelope
public import KFOL.Core.ProfileRelations
public import KFOL.Core.ProfileBounds
public import KFOL.Core.WholeInputs
public import KFOL.Core.OmissionRelation
public import KFOL.Core.ReachableGuardScope
public import KFOL.Core.ProfileQueries
public import KFOL.Core.ProfileCompletion
public import KFOL.Core.ProfilePointObstruction
public import KFOL.Core.GhostElimination
public import KFOL.Core.CrownResiduals
public import KFOL.Core.Staircase
public import KFOL.Core.RainbowPersistence
public import KFOL.Core.ProfilePersistence
public import KFOL.Core.CyclicPersistence
public import KFOL.Core.CrownFullSyntax
public import KFOL.Core.AtomicObserver
public import KFOL.Core.IntervalMinorant
public import KFOL.Core.Hypergraphs
public import KFOL.Core.ExponentialCrown
public import KFOL.Core.BichainFiber
public import KFOL.Core.AtomicAmalgamation
public import KFOL.Complexity.AtomicWinCompleteness
public import KFOL.AtomicLogic.Unsorted
public import KFOL.Strategic.CoalitionMaps
public import KFOL.Representation.WinnerEquivalences
public import KFOL.Representation.OperatorMorphisms
public import KFOL.Representation.Recovery
public import KFOL.DependentSchedule.Results
public import KFOL.InfiniteGames.Adequacy
public import KFOL.InfiniteGames.Continuation
public import KFOL.Core.ProfileBudgets.Profiles
public import KFOL.Core.BichainSwitch
public import KFOL.Core.CompletionDepthChain
public import KFOL.Core.CompletionSuspension
public import KFOL.Core.LayerInterpolation
public import KFOL.Core.BichainCubeCuts
public import KFOL.Core.QuantifiedRecognition
public import KFOL.Complexity.ExplicitTableUniform
public import KFOL.Audit.Namespace

/-! # Audited report statements and mathematical proof ingredients

Implementation contracts (word codecs, machine states and intermediate
certificates) reside in the library. Every proof below names a library theorem.
-/

@[expose] public section
noncomputable section
namespace KFOL.Report
open FirstOrder WinnerSet Classical
universe u v w

/-- `dual:thm:complete`: literal mixed choice expresses every operation. -/
theorem literal_mixed_choice_functionally_complete {Role : Type u} {Var : Type v}
    [Fintype Role] [Fintype Var] (three : Fin 3 ↪ Role)
    (f : (Var → Set Role) → Set Role) : ChoiceDuality.Expressible f :=
  ChoiceDuality.functional_complete three f

/-- `game:prop:winner-count`: overlap and absorption exhaust the losses. -/
theorem winner_accounting {Role : Type u} {Var : Type v} [Finite Role]
    (t : Term Role Var) (ν : Var → WinnerSet Role) :
    (t.eval ν).val.ncard + t.overlapLoss ν + t.absorptionLoss ν = t.leafMass ν :=
  Results.Algebra.winner_accounting t ν

theorem winner_leaf_mass {Role : Type u} {Var : Type v} [Finite Role]
    (t : Term Role Var) (ν : Var → WinnerSet Role) :
    t.leafMass ν = t.choiceCount + 1 + t.inputExcess ν :=
  Results.Algebra.winner_leaf_mass t ν

theorem winner_budget_eq_iff {Role : Type u} {Var : Type v} [Finite Role]
    (t : Term Role Var) (ν : Var → WinnerSet Role) :
    (t.eval ν).val.ncard = t.leafMass ν ↔ t.DisjointChoices ν :=
  Results.Algebra.winner_budget_eq_iff t ν

theorem atomic_winner_budget {Role : Type u} {Var : Type v} [Finite Role]
    (t : Term Role Var) (ν : Var → WinnerSet Role) (atomic : ∀ x, (ν x).val.ncard = 1) :
    (t.eval ν).val.ncard ≤ min (Nat.card Role) (t.choiceCount + 1) :=
  Results.Algebra.atomic_winner_budget t ν atomic

theorem absorbing_winner_budget {Role : Type u} {Var : Type v} [Finite Role]
    (t : Term Role Var) (ν : Var → WinnerSet Role) :
    (t.eval ν).val.ncard + t.absorbingCount ν ≤ t.leafMass ν :=
  Results.Algebra.absorbing_winner_budget t ν

/-- `game:cor:ground-size`: the best value at each exact syntax size. -/
theorem public_sharp_winner_budget {Role : Type u} [Finite Role]
    (three : Fin 3 ↪ Role) (n : ℕ) :
    (∀ G : Strategic.Tree Role, G.choiceCount = n →
      (Strategic.value G).val.ncard ≤ min (Nat.card Role) (n + 1)) ∧
    ∃ G : Strategic.Tree Role, G.choiceCount = n ∧
      (Strategic.value G).val.ncard = min (Nat.card Role) (n + 1) :=
  Results.Games.public_sharp_winner_budget three n

theorem public_sharp_absorbing_budget {Role : Type u} [Finite Role]
    (three : Fin 3 ↪ Role) (n h : ℕ) (hn : h ≤ n) :
    (∀ G : Strategic.Tree Role, G.choiceCount = n → G.absorbingCount = h →
      (Strategic.value G).val.ncard ≤ min (Nat.card Role) (n + 1 - h)) ∧
    ∃ G : Strategic.Tree Role, G.choiceCount = n ∧ G.absorbingCount = h ∧
      (Strategic.value G).val.ncard = min (Nat.card Role) (n + 1 - h) :=
  Results.Games.public_sharp_absorbing_budget three n h hn


theorem core_source_reconstruction {Role : Type u} {Var : Type v}
    (three : Fin 3 ↪ Role) (t : Term Role Var) (ht : t.IsCore)
    (v : Var → WinnerSet Role) (k : Role) :
    k ∈ (t.eval v).val ↔ ∃ j, k ∈ (v j).val ∧
      k ∈ (t.eval (Core.Sources.probe three k j (Core.Sources.pattern k j v))).val :=
  Results.Algebra.core_source_reconstruction three t ht v k

theorem core_source_probe_count {Role : Type u} [Fintype Role]
    {Var : Type v} [Fintype Var] [DecidableEq Var] :
    Fintype.card (Core.Sources.ProbeIndex Role Var) =
      Fintype.card Var * Fintype.card Role ^ Fintype.card Var :=
  Results.Algebra.core_source_probe_count

theorem core_guard_synthesis {Role : Type u} {Var : Type v}
    (three : Fin 3 ↪ Role) {k : Role} {j : Var}
    (G : Finset (Core.Sources.Guard k j)) (hG : G.Nonempty) :
    ∃ t : Term Role Var, t.IsCore ∧ ∀ p : Core.Sources.Pattern k j,
      (k ∈ (t.eval (Core.Sources.probe three k j p)).val ↔
        ∃ g ∈ G, Core.Sources.Enabled g p) :=
  Results.Algebra.core_guard_synthesis three G hG

theorem core_binary_interpolation {Role : Type u} {Var : Type v}
    (f : (Var → WinnerSet Role) → WinnerSet Role) :
    Core.PairwiseInterpolable f ↔ Core.PreservesBinary f :=
  Results.Algebra.core_binary_interpolation f

theorem core_pairwise_obstruction {Role : Type u} (three : Fin 3 ↪ Role) :
    Core.PairwiseInterpolable (Core.pairwiseCounterexample three) ∧
    Core.PreservesBinary (Core.pairwiseCounterexample three) ∧
    (∀ v w : Fin 3 → WinnerSet Role, (∀ i, (v i).val ⊆ (w i).val) →
      (Core.pairwiseCounterexample three v).val ⊆ (Core.pairwiseCounterexample three w).val) ∧
    (∀ A, Core.pairwiseCounterexample three (fun _ => A) = A) ∧
    (∃ s : Term Role (Fin 3), s.IsCore ∧ ∀ v r,
      (Core.pairwiseCounterexample three v = WinnerSet.singleton r ↔
        s.eval v = WinnerSet.singleton r)) ∧
    ¬∃ t : Term Role (Fin 3), t.IsCore ∧ ∀ v, t.eval v = Core.pairwiseCounterexample three v :=
  Results.Algebra.core_pairwise_obstruction three

theorem core_local_normal_forms {Role : Type u} [Fintype Role]
    {Var : Type v} [Fintype Var] (three : Fin 3 ↪ Role)
    (f : (Var → WinnerSet Role) → WinnerSet Role) (hf : Core.LocallyInterpolable 3 f) :
    (∀ v k, k ∈ (f v).val ↔ ∃ j, k ∈ (v j).val ∧
      k ∈ (f (Core.Sources.probe three k j (Core.Sources.pattern k j v))).val) ∧
    Core.Sources.Canonical (Core.Sources.normalForm three f) ∧
    ∀ v, Core.Sources.meaning (Core.Sources.normalForm three f) v = (f v).val :=
  Core.Sources.local_normal_forms three f hf

theorem core_profile_maximum {Role : Type u} [Fintype Role]
    {Var : Type v} [Fintype Var] (three : Fin 3 ↪ Role)
    (t : Term Role Var) (ht : t.IsCore) :
    ∃ e : Term Role Var, e.IsCore ∧
      (∀ v r, e.eval v = WinnerSet.singleton r ↔ t.eval v = WinnerSet.singleton r) ∧
      (∀ v, (t.eval v).Ambiguous → (e.eval v).val = ⋃ j, (v j).val) ∧
      ∀ f : (Var → WinnerSet Role) → WinnerSet Role,
        (∀ v, (f v).val ⊆ ⋃ j, (v j).val) →
        (∀ v r, f v = WinnerSet.singleton r ↔ t.eval v = WinnerSet.singleton r) →
        ∀ v, (f v).val ⊆ (e.eval v).val :=
  Core.exists_profile_maximum three t ht

/-- Greatest completion of a singleton profile in a principal ideal. -/
theorem core_relative_profile_maximum {Role : Type u} {Var : Type v} [Fintype Role]
    (three : Fin 3 ↪ Role) (bound t : Term Role Var) (hb : bound.IsCore) (ht : t.IsCore)
    (hle : ∀ v, (t.eval v).val ⊆ (bound.eval v).val) :
    ∃ e : Term Role Var, e.IsCore ∧
      (∀ v r, e.eval v = WinnerSet.singleton r ↔ t.eval v = WinnerSet.singleton r) ∧
      (∀ v, (t.eval v).Ambiguous → e.eval v = bound.eval v) ∧
      ∀ f : (Var → WinnerSet Role) → WinnerSet Role,
        (∀ v, (f v).val ⊆ (bound.eval v).val) →
          ((∀ v, (f v).val ⊆ (e.eval v).val) ↔
           ∀ v r, t.eval v = WinnerSet.singleton r → f v = WinnerSet.singleton r) :=
  Core.relative_profile_maximum three bound t hb ht hle

open Core.Sources in
/-- Losing an isolated source makes the whole cofactor independent of that input. -/
theorem core_colored_cofactor_independence {Role : Type u} {Var : Type v}
    (three : Fin 3 ↪ Role) (t : Term Role Var) (ht : t.IsCore)
    (k : Role) (j : Var) (p : Pattern k j) :
    k ∉ (t.eval (probe three k j p)).val ↔
      ∀ v w : Var → WinnerSet Role, (∀ i, i ≠ j → v i = w i) →
        (∀ (i : {i // i ≠ j}) r, p i = .atom r → v i.val = WinnerSet.singleton r.val) →
        t.eval v = t.eval w :=
  probe_loss_iff_cofactor_independent three t ht k j p

/-- Exact depth at every layer of greatest completions, with free union. -/
theorem core_completion_depth_hierarchy {Role : Type u} [Fintype Role] [DecidableEq Role]
    (three : Fin 3 ↪ Role) (m : ℕ) :
    ∃ e : Core.CompletionDepth.Expr Role (Fin (m+1)), e.depth = m ∧
      ∀ f : Core.CompletionDepth.Expr Role (Fin (m+1)),
        (∀ v, f.eval v = e.eval v) → m ≤ f.depth :=
  Core.CompletionDepth.exact_depth three m

/-- A single residual works for all fixed menus with the given singleton statuses. -/
theorem core_completion_erasure {Role : Type u} [Fintype Role] [DecidableEq Role]
    {Var : Type v} {Fix : Type w} (three : Fin 3 ↪ Role)
    (e : Core.CompletionDepth.Expr Role (Var ⊕ Fix)) (status : Fix → Option Role) :
    ∃ z : Core.CompletionDepth.Residual Role Var, z.depth ≤ e.depth ∧
      ∀ w : Fix → WinnerSet Role, (∀ j r, w j = WinnerSet.singleton r ↔ status j = some r) →
        z.Represents (⋃ j, (w j).val) (fun v => e.eval (Sum.elim v w)) :=
  Core.CompletionDepth.Expr.exists_erasure three e status

/-- Suspension by two distinct singleton values increases least depth by one. -/
theorem core_completion_suspension {Role : Type u} [Fintype Role] [DecidableEq Role]
    {Var : Type v} (three : Fin 3 ↪ Role) (b c : Role) (hbc : b ≠ c)
    (f : (Var → WinnerSet Role) → WinnerSet Role) (d : ℕ) :
    Core.CompletionDepth.FeasibleAtDepth d (fun g => g = Core.CompletionDepth.suspension b c f) ↔
      ∃ h, h + 1 ≤ d ∧ Core.CompletionDepth.FeasibleAtDepth h (fun g => g = f) :=
  Core.CompletionDepth.suspension_atDepth three b c hbc f d

/-- Interpolation with arbitrary row bounds, singleton demands and one
optional positive at a prescribed completion depth. -/
theorem core_layer_interpolation {Role : Type u} [Fintype Role] [DecidableEq Role]
    {Row : Type v} [Fintype Row] [DecidableEq Row] {Var : Type w}
    (three : Fin 3 ↪ Role) (values : Row → Var → WinnerSet Role) (U : Row → Set Role)
    (d : ℕ) (N : Finset Row) (D : Finset (Row × Role)) (p : Option (Row × Role)) :
    Core.Interpolation.LayerFits values U d N D p ↔
      ∃ e : Core.CompletionDepth.Expr Role Var, e.depth ≤ d ∧
        Core.Interpolation.Fits N U D p (fun i => e.eval (values i)) :=
  Core.Interpolation.layerFits_iff_exists_expr three values U d N D p

/-- The complete table determines whether the operation has depth at most d. -/
theorem core_operation_at_depth {Role : Type u} [Fintype Role] [DecidableEq Role]
    {Var : Type v} [Fintype Var] (three : Fin 3 ↪ Role)
    (f : (Var → WinnerSet Role) → WinnerSet Role) (d : ℕ) :
    Core.Interpolation.RecognizesOperationAtDepth f d ↔
      ∃ e : Core.CompletionDepth.Expr Role Var, e.depth ≤ d ∧ e.eval = f :=
  Core.Interpolation.operationAtDepth_iff three f d

theorem core_profile_nonconvexity {Role : Type u} [Fintype Role] (three : Fin 3 ↪ Role) :
    ∃ s t : Term Role (Fin 3), s.IsCore ∧ t.IsCore ∧
      (∀ v r, s.eval v = WinnerSet.singleton r ↔ t.eval v = WinnerSet.singleton r) ∧
      (∀ v r, Core.threewiseCounterexample three v = WinnerSet.singleton r ↔
        t.eval v = WinnerSet.singleton r) ∧
      (∀ v, (s.eval v).val ⊆ (Core.threewiseCounterexample three v).val ∧
        (Core.threewiseCounterexample three v).val ⊆ (t.eval v).val) ∧
      ¬∃ u : Term Role (Fin 3), u.IsCore ∧ ∀ v, u.eval v = Core.threewiseCounterexample three v :=
  Core.profile_fiber_nonconvex three

theorem core_local_interpolation {Role : Type u} {Var : Type v} (n : ℕ)
    (f : (Var → WinnerSet Role) → WinnerSet Role) :
    Core.LocallyInterpolable n f ↔ Core.PreservesInvariants n f :=
  Core.locallyInterpolable_iff_preservesInvariants n f

theorem core_four_valuation_persistence {Role : Type u} {Var : Type v} (three : Fin 3 ↪ Role)
    (tag : Var → Fin 3) (t : Term Role Var) (ht : t.IsCore)
    (hB : three 2 ∉ (t.eval (fun x =>
      ![(WinnerSet.singleton (three 0)).union (WinnerSet.singleton (three 1)),
        WinnerSet.singleton (three 0),
        (WinnerSet.singleton (three 1)).union (WinnerSet.singleton (three 2))] (tag x))).val)
    (hC : three 0 ∉ (t.eval (fun x =>
      ![WinnerSet.singleton (three 0), WinnerSet.singleton (three 1),
        WinnerSet.singleton (three 2)] (tag x))).val)
    (hD : three 2 ∉ (t.eval (fun x =>
      ![WinnerSet.singleton (three 1), WinnerSet.singleton (three 2),
        WinnerSet.singleton (three 0)] (tag x))).val) :
    three 2 ∉ (t.eval (fun x =>
      ![(WinnerSet.singleton (three 0)).union (WinnerSet.singleton (three 2)),
        WinnerSet.singleton (three 1), WinnerSet.singleton (three 0)] (tag x))).val :=
  Core.four_valuation_persistence three tag t ht hB hC hD


theorem core_ternary_obstruction {Role : Type u} (three : Fin 3 ↪ Role) :
    Core.LocallyInterpolable 3 (Core.threewiseCounterexample three) ∧
    Core.PreservesInvariants 3 (Core.threewiseCounterexample three) ∧
    (∃ s : Term Role (Fin 3), s.IsCore ∧ ∀ v r,
      (Core.threewiseCounterexample three v = WinnerSet.singleton r ↔
        s.eval v = WinnerSet.singleton r)) ∧
    (∀ i : Fin 3, ∃ t : Term Role (Fin 3), t.IsCore ∧ ∀ v,
      WinnerSet.view (three i) (Core.threewiseCounterexample three v) =
        WinnerSet.view (three i) (t.eval v)) ∧
    ¬∃ t : Term Role (Fin 3), t.IsCore ∧ ∀ v, t.eval v = Core.threewiseCounterexample three v :=
  Core.Threewise.counterexample three

theorem core_three_local_without_minorant {Role : Type u} (three : Fin 3 ↪ Role) :
    ∃ f : (Fin 4 → WinnerSet Role) → WinnerSet Role,
      Core.LocallyInterpolable 3 f ∧ Core.PreservesInvariants 3 f ∧
        ¬∃ t : Term Role (Fin 4), t.IsCore ∧ ∀ v, (t.eval v).val ⊆ (f v).val :=
  Core.exists_three_local_without_core_minorant three

theorem core_four_local_without_minorant {Role : Type u} (three : Fin 3 ↪ Role) :
    ∃ f : (Fin 5 → WinnerSet Role) → WinnerSet Role,
      Core.LocallyInterpolable 4 f ∧ Core.PreservesInvariants 4 f ∧
        ¬∃ t : Term Role (Fin 5), t.IsCore ∧ ∀ v, (t.eval v).val ⊆ (f v).val :=
  Core.exists_four_local_without_core_minorant three

theorem core_five_local_profile_obstruction {Role : Type u} [Fintype Role]
    (three : Fin 3 ↪ Role) :
    ∃ s t : Term Role (Fin 5), ∃ f : (Fin 5 → WinnerSet Role) → WinnerSet Role,
      s.IsCore ∧ t.IsCore ∧ Core.LocallyInterpolable 5 f ∧ Core.PreservesInvariants 5 f ∧
      (∀ v r, s.eval v = singleton r ↔ t.eval v = singleton r) ∧
      (∀ v r, f v = singleton r ↔ s.eval v = singleton r) ∧
      (∀ v, (s.eval v).val ⊆ (f v).val ∧ (f v).val ⊆ (t.eval v).val) ∧
      ¬∃ u : Term Role (Fin 5), u.IsCore ∧ ∀ v, u.eval v = f v :=
  Core.exists_five_local_profile_fiber_nonconvex three

/-- `core:prop:bichain`: the three-owner quotient is the union-expanded bichain. -/
theorem observer_bichain :
    (∀ x y : Bichain.Value,
      Bichain.Value.viewEquiv (Bichain.Value.inf x y) = PlayerView.choice 1
        (Bichain.Value.viewEquiv x) (Bichain.Value.viewEquiv y)) ∧
    (∀ x y : Bichain.Value,
      Bichain.Value.viewEquiv (Bichain.Value.sup x y) = PlayerView.choice 2
        (Bichain.Value.viewEquiv x) (Bichain.Value.viewEquiv y)) ∧
    (∀ x y : Bichain.Value,
      Bichain.Value.viewEquiv (Bichain.Value.union x y) = PlayerView.choice 0
        (Bichain.Value.viewEquiv x) (Bichain.Value.viewEquiv y)) ∧
    ∀ x y : Bichain.Value,
      Bichain.Value.median x y .neutral = Bichain.Value.union x y :=
  Bichain.Value.observer_model

/-- A cut in the given cubes characterizes forced quietness and Boolean implication. -/
theorem bichain_cube_cuts {Var : Type v} {Row : Type w} [DecidableEq Row]
    (rows : Row → Var → Bichain.Value) (budget : Finset Row) (q : Bichain.CubeQuery Var) :
    Bichain.CubeCut rows budget q ↔ ∀ t : Bichain.Term Var, t.IsPure →
      (∀ z ∈ budget, t.eval (rows z) ≠ .possible) → ¬ q.Holds t :=
  Bichain.cubeCut_iff rows budget q

/-- `core:thm:quantified-cube-cuts`: a prenex formula is true exactly when a pure
term omits every mark of its rows and separates the two starting endpoints. -/
theorem quantified_cube_cuts (F : Bichain.Quantified.Formula) (hwf : F.WF) (α : ℕ → Bool) :
    Bichain.Quantified.sat F F.n 0 α ↔
      ∃ t : Bichain.Term (Bichain.Quantified.FLab F), t.IsPure ∧
        (∀ z ∈ Bichain.Quantified.allRows F,
          t.eval (Bichain.Quantified.rows F z) ≠ .possible) ∧
        (Bichain.Quantified.cell F (.br 0 (α 0)) (.relay 0)).Holds t :=
  Bichain.Quantified.sat_iff_separator F hwf α

/-- The source-probe presentation in `core:thm:explicit-table-pspace`:
agreement on every input, observer and partial coloring recognizes quantified truth. -/
theorem explicit_source_table_reduction {K : ℕ} (three : Fin 3 ↪ Fin K)
    (input : Core.ExplicitTableReduction.Input) :
    letI := Equational.coreStructure (Fin K)
    (∃ t : Core.ProfileBudgets.CoreTerm (Fin K) (Core.ExplicitTableReduction.Variables input),
      ∀ k j p, k ∈ (t.realize (Core.Sources.probe three k j p)).val ↔
        k ∈ (Core.ExplicitTableReduction.target three input (Core.Sources.probe three k j p)).val) ↔
      input ∈ Cslib.Complexity.TQBFCNF :=
  Core.ExplicitTableReduction.source_table_iff three input

/-- `core:thm:explicit-table-pspace`: completeness for the packed Boolean
table with n*K^n isolated-source observations. -/
theorem explicit_source_table_pspace_complete {K : ℕ} (three : Fin 3 ↪ Fin K) :
    Cslib.Complexity.PSPACEComplete Complexity.AddressedSourceOutput.sourceEncoding
      (Complexity.AddressedSourceOutput.language three) :=
  Complexity.TablePeelingSpace.source_complete three

/-- The packed source table is also PSPACE-complete with a binary owner count. -/
theorem uniform_source_table_pspace_complete :
    Cslib.Complexity.PSPACEComplete Complexity.ExplicitTableUniform.sourceEncoding
      Complexity.UniformSourceSpace.language :=
  Complexity.ExplicitTableUniform.source_complete

/-- `core:thm:row-recognition`: the capped baseline of a finite family of marked rows
is a core term operation exactly when a pure term omits every mark and separates the
endpoints. -/
theorem row_recognition {Role : Type u} (three : Fin 3 ↪ Role) {Z W : Type w} [Fintype Z]
    [DecidableEq Z] [Nontrivial Z] [Fintype W] (rows : Z → W → Bichain.Value)
    (X Y : W → Bool) (z₀ : Z) :
    (∃ t : Term Role (Recognition.Inp Z W), t.IsCore ∧
      ∀ v, t.eval v = Recognition.target three rows X Y z₀ v) ↔
      ∃ p : Bichain.Term W, p.IsPure ∧ (∀ z, p.eval (rows z) ≠ .possible) ∧
        p.eval (fun j => Bichain.Value.ofBool (X j)) = .c ∧
        p.eval (fun j => Bichain.Value.ofBool (Y j)) = .b :=
  Recognition.recognition_iff three rows X Y z₀

/-- `core:prop:row-losses`: the capped baseline is supplied by its inputs, each input
fails exactly on its listed losses, and an input has at most two losses besides
those of the rows marking it. -/
theorem row_losses {Role : Type u} (three : Fin 3 ↪ Role) {Z W : Type w} [Fintype Z]
    [DecidableEq Z] [Nontrivial Z] [Fintype W] (rows : Z → W → Bichain.Value)
    (X Y : W → Bool) (z₀ : Z) (hX : ∃ j, X j = true) :
    Core.Sources.LossSystem (Recognition.target three rows X Y z₀)
      (Recognition.losses three rows X Y) ∧
    ∀ j, (Recognition.losses three rows X Y j).length ≤ 2 + match j with
      | .inl _ => 0
      | .inr x => (Finset.univ.filter fun z : Z => Recognition.rowP rows z x = .possible).card :=
  ⟨Recognition.target_lossSystem three rows X Y z₀ hX,
    Recognition.length_losses_le three rows X Y⟩

/-- Losses determine the normal form: the prime guards are the minimal sets of
postings meeting every loss, they reconstruct the operation, and a prime guard
has at most one posting for each loss. The operation need not be a term operation. -/
theorem losses_prime_guards {Role : Type u} [Fintype Role] {Var : Type v} [Fintype Var]
    (three : Fin 3 ↪ Role) (f : (Var → WinnerSet Role) → WinnerSet Role)
    (zeros : Var → List (List (Var × Role))) (h : Core.Sources.LossSystem f zeros) :
    (∀ k j (g : Core.Sources.Guard k j), g ∈ Core.Sources.normalForm three f k j ↔
      Minimal (Core.Sources.MeetsAll (zeros j)) g) ∧
    (∀ v, Core.Sources.meaning (Core.Sources.normalForm three f) v = (f v).val) ∧
    ∀ k j (g : Core.Sources.Guard k j), g ∈ Core.Sources.normalForm three f k j →
      g.card ≤ (zeros j).length :=
  ⟨h.mem_normalForm_iff three, h.meaning_normalForm three, fun k j g hg =>
    Core.Sources.card_le_of_minimal_meetsAll _ g ((h.mem_normalForm_iff three k j g).1 hg)⟩

/-- `core:thm:quantified-recognition` on normal forms: a prenex formula is true exactly
when some core term has the prime guards of its operation, and these guards have at
most four postings each. -/
theorem quantified_normal_form {Role : Type u} [Fintype Role] (three : Fin 3 ↪ Role)
    (F : Bichain.Quantified.Formula) (hwf : F.WF) (α : ℕ → Bool) :
    (Bichain.Quantified.sat F F.n 0 α ↔
      ∃ t : Term Role (Bichain.Quantified.Input F), t.IsCore ∧
        Core.Sources.normalForm three (fun v => t.eval v) =
          Core.Sources.normalForm three (Bichain.Quantified.operation three F α)) ∧
    ∀ k j (g : Core.Sources.Guard k j),
      g ∈ Core.Sources.normalForm three (Bichain.Quantified.operation three F α) k j →
        g.card ≤ 4 :=
  ⟨Bichain.Quantified.sat_iff_normalForm three F α hwf,
    Bichain.Quantified.card_prime_guard_le three F α⟩

/-- `core:thm:bichain-fiber`: existence in the Boolean projection fiber. -/
theorem bichain_projection_fiber {Var : Type v} (t : Bichain.Term (Option Var))
    (ht : t.IsPure) :
    t.IsBooleanProjection ↔ ∃ g : Option (Bichain.Term Var), ∀ v,
      t.eval v = (Bichain.Term.optionalLift g).eval v :=
  Bichain.Term.isBooleanProjection_iff_recovery t ht

/-- Uniqueness in `core:thm:bichain-fiber`, including the additional zero trace. -/
theorem bichain_projection_fiber_unique {Var : Type v}
    (g h : Option (Bichain.Term Var)) :
    (∀ v, (Bichain.Term.optionalLift g).eval v = (Bichain.Term.optionalLift h).eval v) ↔
      g.map (fun t => t.eval) = h.map (fun t => t.eval) :=
  Bichain.Term.optionalLift_eq_iff g h

/-- `core:thm:atomic-observer`: a closed test on one atomic observer table. -/
theorem core_atomic_observer {Role : Type u} {Var : Type v} [Fintype Var]
    (three : Fin 3 ↪ Role) (h : Finset Var → Finset Var → Prop) :
    Core.AtomicObserver.Admissible h ↔ ∃ t : Term Role Var, t.IsCore ∧
      ∀ L U, L ⊆ U → (h L U ↔
        three 0 ∈ (t.eval (Core.AtomicObserver.values three L U)).val) :=
  Core.AtomicObserver.admissible_iff_embedding three h

/-- `core:prop:observer-amalgamation`: separate complete views need not glue. -/
theorem core_observer_amalgamation :
    ∃ F : (Fin 3 → WinnerSet (Fin 3)) → WinnerSet (Fin 3),
      (∀ v, (F v).val = Core.AtomicAmalgamation.raw v) ∧
      (∀ v r, F v = singleton r ↔ ∀ j, v j = singleton r) ∧
      (∀ r : Fin 3, ∃ t : Term (Fin 3) (Fin 3), t.IsCore ∧ ∀ v,
        WinnerSet.view r (F v) = WinnerSet.view r (t.eval v)) ∧
      ¬∃ t : Term (Fin 3) (Fin 3), t.IsCore ∧
        ∀ i, t.eval (Core.AtomicAmalgamation.atomicInput i) =
          F (Core.AtomicAmalgamation.atomicInput i) :=
  Core.AtomicAmalgamation.exists_amalgamation_failure

open Core.Intervals in
/-- `core:thm:interval-masks`: path closure recognizes full-menu interval masks. -/
theorem core_interval_masks {Role : Type u} {Var : Type v}
    [Fintype Role] [Fintype Var] [Nonempty Var] (three : Fin 3 ↪ Role)
    (selected : Set (Finset Var × Finset Var)) (proper : Proper selected) :
    Saturated selected ↔ ∃ t : Term Role Var, t.IsCore ∧ ∀ values,
      t.eval values = operation (three 1) (three 2) selected values :=
  saturated_iff_exists_term three selected proper

open Core.Intervals in
/-- `core:cor:interval-mask-interior`: saturation is greatest among all core minorants. -/
theorem core_interval_mask_minorant {Role : Type u} {Var : Type v}
    [Fintype Role] [Fintype Var] [Nonempty Var] (three : Fin 3 ↪ Role)
    (selected : Set (Finset Var × Finset Var)) (proper : Proper selected) :
    ∃ t : Term Role Var, t.IsCore ∧
      (∀ values, t.eval values = operation (three 1) (three 2) (saturation selected) values) ∧
      (∀ values, (t.eval values).val ⊆ (operation (three 1) (three 2) selected values).val) ∧
      ∀ s : Term Role Var, s.IsCore →
        (∀ values, (s.eval values).val ⊆ (operation (three 1) (three 2) selected values).val) →
        ∀ values, (s.eval values).val ⊆ (t.eval values).val :=
  exists_greatest_minorant three selected proper

open Core.Intervals in
/-- The owned-choice law of `core:cor:interval-mask-interior`, for every owner. -/
theorem core_interval_mask_choice {Role : Type u} {Var : Type v}
    [Fintype Var] [Nonempty Var] (b c r : Role) (distinct : b ≠ c)
    (selected other : Set (Finset Var × Finset Var))
    (proper : Proper selected) (other_proper : Proper other) (values : Var → WinnerSet Role) :
    WinnerSet.choice r (operation b c selected values) (operation b c other values) =
      operation b c (selected ∩ other) values :=
  choice_operation b c r distinct selected other proper other_proper values

open Core.Intervals in
/-- The greatest common core minorant in `core:cor:interval-mask-interior`. -/
theorem core_interval_mask_common_minorant {Role : Type u} {Var : Type v}
    [Fintype Role] [Fintype Var] [Nonempty Var] (three : Fin 3 ↪ Role)
    (selected other : Set (Finset Var × Finset Var))
    (proper : Proper selected) (other_proper : Proper other) :
    ∃ t : Term Role Var, t.IsCore ∧
      (∀ values, t.eval values =
        operation (three 1) (three 2) (saturation (selected ∪ other)) values) ∧
      (∀ values, (t.eval values).val ⊆ (operation (three 1) (three 2) selected values).val ∧
        (t.eval values).val ⊆ (operation (three 1) (three 2) other values).val) ∧
      ∀ s : Term Role Var, s.IsCore →
        (∀ values, (s.eval values).val ⊆ (operation (three 1) (three 2) selected values).val) →
        (∀ values, (s.eval values).val ⊆ (operation (three 1) (three 2) other values).val) →
        ∀ values, (s.eval values).val ⊆ (t.eval values).val :=
  exists_greatest_common_minorant three selected other proper other_proper

/-- `core:lem:cyclic-persistence`: cyclic derivatives cannot point in only one direction. -/
theorem core_cyclic_persistence {Role : Type u} {Var : Type v} [Finite Var]
    (three : Fin 3 ↪ Role) (next : Equiv.Perm Var) (i : Var) (hi : next i ≠ i)
    (t : Term Role Var) (ht : t.IsCore) :
    three 0 ∈ (t.eval (Core.Crown.positive three next i)).val →
      ∃ j, three 0 ∈ (t.eval (Core.Crown.negative three next j)).val :=
  Core.Crown.persistence three next i hi t ht

/-- `core:cor:full-not-finitely-related`: constants and role switches do not remove the obstruction. -/
theorem full_not_finitely_related {Role : Type u} [Fintype Role]
    (three : Fin 3 ↪ Role) (m : ℕ) :
    ∃ f : (Fin (m+3) → WinnerSet Role) → WinnerSet Role,
      Core.LocallyInterpolable m f ∧
        ¬∃ t : Term Role (Fin (m+3)), ∀ v, t.eval v = f v :=
  Core.Crown.exists_full_syntax_obstruction three m

theorem full_no_finite_relation_basis {Role : Type u} [Fintype Role]
    {Index : Type v} [Finite Index] (three : Fin 3 ↪ Role) (arity : Index → ℕ)
    (relations : ∀ i, Set (Fin (arity i) → WinnerSet Role))
    (hrelations : ∀ i, Core.InvariantRelation (arity i) (relations i)) :
    ∃ n : ℕ, ∃ f : (Fin n → WinnerSet Role) → WinnerSet Role,
      (∀ i, Core.PreservesRelation (relations i) f) ∧
        ¬∃ t : Term Role (Fin n), ∀ v, t.eval v = f v :=
  Core.Crown.exists_full_finite_family_obstruction three arity relations hrelations

/-- `core:cor:crown-residuals`: every proper neutral section of a crown is input union. -/
theorem core_crown_neutral_sections {Role : Type u} {Var : Type v} [Nonempty Var] [DecidableEq Var] (vertices : Fin 3 ↪ Var)
    (three : Fin 3 ↪ Role) (b c : Role) (next : Equiv.Perm Var)
    (selected : Set Var) (values : Var → WinnerSet Role) (j : Var) :
    {k | k ∈ (Core.Crown.operation b c next selected
      (Function.update values j (PlayerView.representative three k .impossible))).val} =
      ⋃ i, ⋃ (_ : i ≠ j), (values i).val :=
  Core.Crown.ghost_residual_eq_union vertices three b c next selected values j

/-- Simultaneous ambiguous inputs omitting an owner contribute none of that owner. -/
theorem core_crown_ambiguous_family {Role : Type u} {Var : Type v} [Nonempty Var] (vertices : Fin 3 ↪ Var)
    (b c : Role) (next : Equiv.Perm Var) (selected : Set Var)
    (values : Var → WinnerSet Role) (S : Set Var) (hne : S.Nonempty) (k : Role)
    (hamb : ∀ j ∈ S, (values j).Ambiguous)
    (hnot : ∀ j ∈ S, k ∉ (values j).val) :
    k ∈ (Core.Crown.operation b c next selected values).val ↔
      ∃ i, i ∉ S ∧ k ∈ (values i).val :=
  Core.Crown.membership_of_ambiguous_omitted_family vertices b c next selected values S hne k hamb hnot

/-- `core:thm:exponential-locality`: an exact exponential interpolation threshold. -/
theorem core_exponential_locality {Role : Type u} [Fintype Role]
    (three : Fin 3 ↪ Role) (d : ℕ) (hd : 2 ≤ d) :
    ∃ f : ((Fin d × Bool) → WinnerSet Role) → WinnerSet Role,
      Core.LocallyInterpolable (2 ^ d) f ∧
      ¬Core.LocallyInterpolable (2 ^ d + 1) f ∧
      (∀ A : WinnerSet Role, f (fun _ => A) = A) ∧
      ¬∃ t : Term Role (Fin d × Bool), ∀ values, t.eval values = f values :=
  Core.GrayCrown.exists_exponential_obstruction three d hd

theorem core_peeling_interpolation {Role : Type u} {Row : Type v} {Var : Type w}
    [Fintype Role] [Fintype Row] [DecidableEq Role] [DecidableEq Row]
    (three : Fin 3 ↪ Role) (values : Row → Var → WinnerSet Role) (U : Row → Set Role)
    (N : Finset Row) (D : Finset (Row × Role)) (p : Option (Row × Role)) :
    Core.Interpolation.Peels values U N D p ↔
      ∃ t : Term Role Var, t.IsCore ∧
        Core.Interpolation.Fits N U D p (fun i => t.eval (values i)) :=
  Core.Interpolation.peels_iff three values U N D p

/-- `core:thm:hypergraph-basis`: a complete relation schema with closed cut axioms. -/
theorem core_closed_hypergraph_basis {Role : Type u} {Row : Type v}
    [Fintype Role] [DecidableEq Role] [Fintype Row] [DecidableEq Row]
    (three : Fin 3 ↪ Role) (R : (Row → WinnerSet Role) → Prop) :
    (∀ r x y, R x → R y → R (fun i => WinnerSet.choice r (x i) (y i))) ↔
      ∃ D : Core.Hypergraphs.Diagram Row Role, D.Admissible ∧
        ∀ x : Row → Set Role,
          (∃ y : Row → WinnerSet Role, R y ∧ ∀ i, (y i).val = x i) ↔ D.Models x :=
  Core.Hypergraphs.choiceClosed_iff_hypergraphs three R

/-- The complete operation criterion in `core:thm:hypergraph-basis`. -/
theorem core_hypergraph_operations {Role : Type u} {Var : Type v}
    [Fintype Role] [DecidableEq Role] [Fintype Var]
    (three : Fin 3 ↪ Role) (f : (Var → WinnerSet Role) → WinnerSet Role) :
    (∃ t : Term Role Var, t.IsCore ∧ ∀ v, t.eval v = f v) ↔
      ∀ m (D : Core.Hypergraphs.Diagram (Fin m) Role), D.Admissible →
        ∀ values : Fin m → Var → WinnerSet Role,
          (∀ j, D.Models (fun i => (values i j).val)) →
            D.Models (fun i => (f (values i)).val) :=
  Core.Hypergraphs.operation_iff_hypergraphs three f

/-- `core:cor:hypergraph-guards`: complete global obstruction conditions. -/
theorem core_hypergraph_guards {Role : Type u} {Var : Type v}
    [Fintype Role] [DecidableEq Role] [Fintype Var] [DecidableEq Var]
    (three : Fin 3 ↪ Role)
    (G : ∀ (k : Role) (j : Var), Finset (Core.Sources.Guard k j)) :
    (∃ t : Term Role Var, t.IsCore ∧ Core.Sources.normalForm three (fun v => t.eval v) = G) ↔
      Core.Sources.Canonical G ∧
      (∃ q : Core.Sources.ProbeIndex Role Var, Core.Sources.coefficients G q.1 q.2.1 q.2.2) ∧
      ∀ q : Core.Sources.ProbeIndex Role Var, Core.Sources.coefficients G q.1 q.2.1 q.2.2 →
        ∀ D : Core.Hypergraphs.Diagram (Core.Sources.ProbeIndex Role Var) Role,
          D.Admissible → (∀ j, D.Models (fun z => (Core.Sources.probeAt three z j).val)) →
            ¬D.Supports (some (q,q.1))
              ((Core.Sources.negativeProbes G).image (fun z => (z,z.1))) :=
  Core.Sources.guard_table_iff_hypergraph_persistence three G

/-- `core:thm:profile-relations`: closed profile relations have restricted Horn theories. -/
theorem core_profile_relations {Index : Type u} {Role : Type v}
    [Fintype Index] [DecidableEq Index] [DecidableEq Role]
    (owner : Index → Role) (three : Fin 3 ↪ Role) (R : Set (Index → Bool)) :
    Core.ProfileRelations.ChoiceClosed owner R ↔
      ∃ T : Core.ProfileRelations.Theory owner,
        ∀ x, x ∈ R ↔ T.Models x :=
  Core.ProfileRelations.choiceClosed_iff_theory owner three R

theorem core_singleton_profiles {Role : Type u} [DecidableEq Role] [Fintype Role]
    {Var : Type v} [Fintype Var] (three : Fin 3 ↪ Role)
    (F : Role → (Var → Bool) → Bool) :
    (∃ t : Equational.Term (Equational.CoreSymbol Role) Var,
      ∀ i v, Core.profile i v t = F i v) ↔ Core.AdmissibleProfiles F :=
  Results.Algebra.core_singleton_profiles three F

/-- `core:thm:one-bound-profiles`: closed input conditions for one bound and rainbow demands. -/
theorem core_single_bound_profiles {Role : Type u} {Var : Type v} [DecidableEq Role]
    (J : Finset Role) (A : Role → Var → Bool) (values : Var → WinnerSet Role)
    (U : Set Role) :
    letI := Equational.coreStructure Role
    (∃ t : Equational.Term (Equational.CoreSymbol Role) Var,
      (∀ r ∈ J, Core.profile r (A r) t = true) ∧ (t.realize values).val ⊆ U) ↔
      (∃ j, ∀ r ∈ J, A r j = true) ∧
      ((∃ j, (∀ r ∈ J, A r j = true) ∧ (values j).val ⊆ U) ∨
        ∃ s ∈ J, s ∈ U ∧ ∃ j, values j = singleton s ∧
          ∀ r ∈ J, r ≠ s → A r j = true) :=
  Core.rainbow_budget_iff J A values U

/-- The projection or single-choice witness clause of `core:thm:one-bound-profiles`. -/
theorem core_single_bound_small_witness {Role : Type u} {Var : Type v} [DecidableEq Role]
    (J : Finset Role) (A : Role → Var → Bool) (values : Var → WinnerSet Role)
    (U : Set Role) :
    letI := Equational.coreStructure Role
    (∃ t : Equational.Term (Equational.CoreSymbol Role) Var,
      (∀ r ∈ J, Core.profile r (A r) t = true) ∧ (t.realize values).val ⊆ U) →
      (∃ j, (∀ r ∈ J, A r j = true) ∧ (values j).val ⊆ U) ∨
        ∃ s j l, (∀ r ∈ J,
          Core.profile r (A r) (Core.choiceTerm s (.var j) (.var l)) = true) ∧
          ((Core.choiceTerm s (.var j) (.var l)).realize values).val ⊆ U :=
  Core.rainbow_budget_small_witness J A values U

/-- The ownerwise positive/negative separation test used in `core:thm:bounded-profiles`. -/
theorem core_bounded_profile_pair {Role : Type u} {Var : Type v} [DecidableEq Role]
    (r : Role) (A B : Var → Bool) (values : Var → WinnerSet Role) (U : Set Role) :
    letI := Equational.coreStructure Role
    Core.ProfileBounds.PairSafe r A B values U ↔
      ∃ t : Equational.Term (Equational.CoreSymbol Role) Var,
        Core.profile r A t = true ∧ Core.profile r B t = false ∧
          (t.realize values).val ⊆ U :=
  Core.ProfileBounds.pairSafe_iff r A B values U

/-- `core:thm:bounded-query`: a requested winner adds two direct input tests. -/
theorem core_bounded_rainbow_query {Role : Type u} {Var : Type v} [DecidableEq Role]
    (J : Finset Role) (A : Role → Var → Bool) (values : Var → WinnerSet Role)
    (U : Set Role) (k : Role) :
    letI := Equational.coreStructure Role
    Core.ProfileBounds.QuerySafe J A values U k ↔
      ∃ t : Equational.Term (Equational.CoreSymbol Role) Var,
        (∀ r ∈ J, Core.profile r (A r) t = true) ∧
        (t.realize values).val ⊆ U ∧ k ∈ (t.realize values).val :=
  Core.ProfileBounds.querySafe_iff J A values U k

/-- `core:thm:bounded-profiles`: a closed criterion for all profiles and one output bound. -/
theorem core_bounded_profiles {Role : Type u} {Var : Type v}
    [DecidableEq Role] [Fintype Role] [Fintype Var] (three : Fin 3 ↪ Role)
    (Φ : Role → (Var → Bool) → Bool) (values : Var → WinnerSet Role) (U : Set Role) :
    letI := Equational.coreStructure Role
    Core.ProfileBounds.ProfileCondition Φ values U ↔
      ∃ t : Equational.Term (Equational.CoreSymbol Role) Var,
        (∀ r A, Core.profile r A t = Φ r A) ∧ (t.realize values).val ⊆ U :=
  Core.ProfileBounds.profileCondition_iff three Φ values U

/-- `core:thm:simultaneous-profile-budgets`: a single closure couples all rows. -/
theorem core_simultaneous_budget_profiles {Role : Type u} {Var : Type v} {Row : Type w}
    [DecidableEq Role] [Fintype Role] [Fintype Var] (three : Fin 3 ↪ Role)
    (budgets : Row → Core.ProfileBudgets.Budget Role Var) (owner : Role)
    (single : Core.ProfileBudgets.SingleAbsorber budgets owner)
    (Φ : Role → (Var → Bool) → Bool) :
    letI := Equational.coreStructure Role
    Core.ProfileBudgets.ProfileCondition budgets owner Φ ↔
      ∃ t : Equational.Term (Equational.CoreSymbol Role) Var,
        (∀ r A, Core.profile r A t = Φ r A) ∧ Core.ProfileBudgets.Satisfies budgets t :=
  Core.ProfileBudgets.profileCondition_iff three budgets owner single Φ

theorem core_simultaneous_budget_pair {Role : Type u} {Var : Type v} {Row : Type w}
    [DecidableEq Role] [Fintype Var]
    (budgets : Row → Core.ProfileBudgets.Budget Role Var) (owner : Role)
    (single : Core.ProfileBudgets.SingleAbsorber budgets owner) (q : Role) (A B : Var → Bool) :
    letI := Equational.coreStructure Role
    Core.ProfileBudgets.PairCondition budgets owner q A B ↔
      ∃ t : Equational.Term (Equational.CoreSymbol Role) Var,
        Core.profile q A t = true ∧ Core.profile q B t = false ∧
          Core.ProfileBudgets.Satisfies budgets t :=
  Core.ProfileBudgets.pairCondition_iff budgets owner single q A B

theorem core_simultaneous_budget_rainbow {Role : Type u} {Var : Type v} {Row : Type w}
    [DecidableEq Role] [Fintype Var]
    (budgets : Row → Core.ProfileBudgets.Budget Role Var) (owner : Role)
    (single : Core.ProfileBudgets.SingleAbsorber budgets owner)
    (owners : Finset Role) (A : Role → Var → Bool) :
    letI := Equational.coreStructure Role
    Core.ProfileBudgets.RainbowCondition budgets owner owners A ↔
      ∃ t : Equational.Term (Equational.CoreSymbol Role) Var,
        (∀ r ∈ owners, Core.profile r (A r) t = true) ∧ Core.ProfileBudgets.Satisfies budgets t :=
  Core.ProfileBudgets.rainbowCondition_iff budgets owner single owners A

/-- Removing the bound recovers exactly the original singleton-profile conditions. -/
theorem core_unbounded_profile_condition {Role : Type u} {Var : Type v} [Fintype Role]
    (Φ : Role → (Var → Bool) → Bool) (values : Var → WinnerSet Role) :
    Core.ProfileBounds.ProfileCondition Φ values Set.univ ↔ Core.AdmissibleProfiles Φ :=
  Core.ProfileBounds.profileCondition_univ_iff_admissibleProfiles Φ values

/-- `core:cor:profile-bound`: an output bound can couple individually realizable profiles. -/
theorem core_profile_bound_coupling :
    letI := Equational.coreStructure (Fin 3)
    ∃ (values : Fin 4 → WinnerSet (Fin 3))
      (P : Fin 3 → (Fin 4 → Bool) → Bool),
      Core.AdmissibleProfiles P ∧
      (∀ r, ∃ t : Equational.Term (Equational.CoreSymbol (Fin 3)) (Fin 4),
        (∀ E, Core.profile r E t = P r E) ∧ 1 ∉ (t.realize values).val) ∧
      ¬∃ t : Equational.Term (Equational.CoreSymbol (Fin 3)) (Fin 4),
        (∀ r E, Core.profile r E t = P r E) ∧ 1 ∉ (t.realize values).val :=
  Core.safe_profiles_not_ownerwise

/-- `core:thm:one-point-completion`: all profiles and one exact value have a closed test. -/
theorem core_exact_profile_point {Role : Type u} {Var : Type v}
    [DecidableEq Role] [Fintype Role] [Fintype Var] (three : Fin 3 ↪ Role)
    (Φ : Role → (Var → Bool) → Bool) (values : Var → WinnerSet Role)
    (target : WinnerSet Role) :
    letI := Equational.coreStructure Role
    Core.ProfileBounds.OnePointCondition Φ values target ↔
      ∃ t : Equational.Term (Equational.CoreSymbol Role) Var,
        (∀ r A, Core.profile r A t = Φ r A) ∧ t.realize values = target :=
  Core.ProfileBounds.onePointCondition_iff three Φ values target

/-- The `core:thm:five-local-profile` example passes every exact one-point profile test. -/
theorem core_pointwise_profile_obstruction {Role : Type u}
    [Fintype Role] [DecidableEq Role] (three : Fin 3 ↪ Role) :
    ∃ (Φ : Role → (Fin 5 → Bool) → Bool)
      (f : (Fin 5 → WinnerSet Role) → WinnerSet Role),
      Core.AdmissibleProfiles Φ ∧ Core.LocallyInterpolable 5 f ∧
      (∀ values, Core.ProfileBounds.OnePointCondition Φ values (f values)) ∧
      ¬∃ t : Term Role (Fin 5), t.IsCore ∧ ∀ values, t.eval values = f values :=
  Core.exists_pointwise_profile_obstruction three

/-- `core:thm:neutral-elimination`: deleting a neutral input leaves zero or a lower-arity core operation. -/
theorem core_neutral_elimination {Role : Type u} {Var : Type v} (three : Fin 3 ↪ Role)
    (t : Term Role (Option Var)) (ht : t.IsCore) :
    (∀ (v : Var → WinnerSet Role) (k : Role),
      k ∉ (t.eval (fun j =>
        j.elim (PlayerView.representative three k .impossible) v)).val) ∨
    ∃ g : Term Role Var, g.IsCore ∧ ∀ (v : Var → WinnerSet Role) (k : Role),
      k ∈ (g.eval v).val ↔ k ∈ (t.eval (fun j =>
        j.elim (PlayerView.representative three k .impossible) v)).val :=
  Core.core_residual_alternative three t ht

/-- An occurring remaining variable excludes the zero residual. -/
theorem core_nonempty_neutral_elimination {Role : Type u} {Var : Type v} [DecidableEq Var] (three : Fin 3 ↪ Role)
    (t : Term Role (Option Var)) (ht : t.IsCore)
    (hused : ∃ j, some j ∈ t.vars) :
    ∃ g : Term Role Var, g.IsCore ∧ ∀ (v : Var → WinnerSet Role) (k : Role),
      k ∈ (g.eval v).val ↔ k ∈ (t.eval (fun j =>
        j.elim (PlayerView.representative three k .impossible) v)).val :=
  Core.exists_core_residual three t ht hused

/-- `core:thm:projection-fiber`: the full projection-profile fiber is reset of the lower-arity core plus projection. -/
theorem core_projection_profile_fiber {Role : Type u} {Var : Type v} (three : Fin 3 ↪ Role)
    (t : Term Role (Option Var)) (ht : t.IsCore) :
    (∀ (v : Var → WinnerSet Role) (A : WinnerSet Role) (r : Role),
      t.eval (fun j => j.elim A v) = WinnerSet.singleton r ↔
        A = WinnerSet.singleton r) ↔
    ((∀ (v : Var → WinnerSet Role) (A : WinnerSet Role),
        t.eval (fun j => j.elim A v) = A) ∨
      ∃ g : Term Role Var, g.IsCore ∧
        ∀ (v : Var → WinnerSet Role) (A : WinnerSet Role),
          t.eval (fun j => j.elim A v) = (g.eval v).reset A) :=
  Core.projection_fiber_iff three t ht

/-- The lower-arity operation in the nonzero projection-profile fiber is unique. -/
theorem core_projection_profile_fiber_unique {Role : Type u} {Var : Type v} (three : Fin 3 ↪ Role)
    (g h : (Var → WinnerSet Role) → WinnerSet Role)
    (he : ∀ (v : Var → WinnerSet Role) (A : WinnerSet Role),
      (g v).reset A = (h v).reset A) : g = h :=
  Core.reset_lift_injective three g h he

/-- The nonzero reset fiber is disjoint from the distinguished projection. -/
theorem core_projection_profile_nontrivial {Role : Type u} {Var : Type v} (three : Fin 3 ↪ Role)
    (g : (Var → WinnerSet Role) → WinnerSet Role) :
    ¬∀ (v : Var → WinnerSet Role) (A : WinnerSet Role), (g v).reset A = A :=
  Core.reset_lift_ne_projection three g

/-- Every lower-arity core operation has a core reset lift at finite role sets. -/
theorem core_projection_profile_lift {Role : Type u} {Var : Type v} [Fintype Role] (three : Fin 3 ↪ Role)
    (g : Term Role Var) (hg : g.IsCore) :
    ∃ t : Term Role (Option Var), t.IsCore ∧
      ∀ (v : Var → WinnerSet Role) (A : WinnerSet Role),
        t.eval (fun j => j.elim A v) = (g.eval v).reset A :=
  Core.exists_core_reset_lift three g hg

/-- Every owned choice is pointwise union within this fiber. -/
theorem core_projection_profile_fiber_union {Role : Type u} {Var : Type v}
    (s t : Term Role (Option Var))
    (hs : ∀ (v : Var → WinnerSet Role) (A : WinnerSet Role) (r : Role),
      s.eval (fun j => j.elim A v) = WinnerSet.singleton r ↔ A = WinnerSet.singleton r)
    (ht : ∀ (v : Var → WinnerSet Role) (A : WinnerSet Role) (r : Role),
      t.eval (fun j => j.elim A v) = WinnerSet.singleton r ↔ A = WinnerSet.singleton r)
    (v : Var → WinnerSet Role) (A : WinnerSet Role) (r : Role) :
    WinnerSet.choice r (s.eval (fun j => j.elim A v)) (t.eval (fun j => j.elim A v)) =
      (s.eval (fun j => j.elim A v)).union (t.eval (fun j => j.elim A v)) :=
  Core.projection_fiber_choice_union s t hs ht v A r

/-- `core:prop:whole-inputs`: every winner has a whole input contained in the output. -/
theorem core_whole_input_provenance {Role : Type u} {Var : Type v}
    (t : Term Role Var) (ht : t.IsCore) (values : Var → WinnerSet Role)
    (k : Role) (hk : k ∈ (t.eval values).val) :
    ∃ j, k ∈ (values j).val ∧ (values j).val ⊆ (t.eval values).val :=
  Core.whole_input_provenance_of_isCore t ht values k hk

theorem core_output_is_input_union {Role : Type u} {Var : Type v}
    (t : Term Role Var) (ht : t.IsCore) (values : Var → WinnerSet Role) :
    (t.eval values).val =
      ⋃ j, ⋃ (_ : (values j).val ⊆ (t.eval values).val), (values j).val :=
  Core.eval_eq_iUnion_whole_inputs t ht values

/-- `core:prop:omission`: all inputs containing an omitted owner are irrelevant. -/
theorem core_omission_independence {Role : Type u} {Var : Type v}
    (a : Role) (t : Term Role Var) (ht : t.IsCore)
    (values changed : Var → WinnerSet Role)
    (agree : ∀ j, a ∉ (values j).val → changed j = values j)
    (habsent : a ∉ (t.eval values).val) : t.eval changed = t.eval values :=
  Core.omission_independence a t ht values changed agree habsent

/-- `core:thm:negative-budgets`: upper-bound feasibility has no bounded row test. -/
theorem core_negative_budget_obstructions {Role : Type u} (three : Fin 3 ↪ Role) (n : ℕ) :
    ∃ values : Fin n → Fin n → WinnerSet Role,
      (∀ i j, ∃ r : Fin 3, values i j = singleton (three r)) ∧
      (∀ S : Finset (Fin n), S ≠ Finset.univ →
        ∃ j : Fin n, ∀ i ∈ S, three 0 ∉ (values i j).val) ∧
      ¬∃ t : Term Role (Fin n), t.IsCore ∧
        ∀ i, three 0 ∉ (t.eval (values i)).val :=
  Core.Staircase.exists_atomic_irredundant_negative_budgets three n

theorem core_colored_graph_representation {Role : Type u} {Var : Type v} [Nonempty Role]
    (f : (Var → WinnerSet Role) → WinnerSet Role) :
    Core.ColoredGraph.Represents f ↔
      ∃ t : Term Role Var, t.IsCore ∧ ∀ v, t.eval v = f v :=
  Core.ColoredGraph.represents_iff f

theorem core_colored_graph_guards {Role : Type u} {Var : Type v}
    [Fintype Role] [Fintype Var] (three : Fin 3 ↪ Role)
    (G : ∀ (k : Role) (j : Var), Finset (Core.Sources.Guard k j)) :
    (∃ t : Term Role Var, t.IsCore ∧ Core.Sources.normalForm three (fun v => t.eval v) = G) ↔
      ∃ (n : ℕ) (H : Core.ColoredGraph.Graph Role (Fin n)) (label : Fin n → Var),
        0 < n ∧ H.NoRainbow ∧ H.NoAlternatingPath ∧ ∀ k j g,
          g ∈ G k j ↔ Core.Sources.Prime
            (fun p => H.Wins Set.univ label (Core.Sources.probe three k j p) k) g :=
  Core.ColoredGraph.guard_realization_iff three G

theorem core_three_valuation_persistence {Role : Type u} {Var : Type v} (a b c : Role)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (tag : Var → Fin 3) (t : Term Role Var) (ht : t.IsCore)
    (hf : t.eval (fun x => ![(WinnerSet.singleton a).union (WinnerSet.singleton b),
      WinnerSet.singleton b, WinnerSet.singleton b] (tag x)) = WinnerSet.singleton b)
    (hs : t.eval (fun x => ![WinnerSet.singleton b,
      (WinnerSet.singleton b).union (WinnerSet.singleton c),
      (WinnerSet.singleton a).union (WinnerSet.singleton b)] (tag x)) =
        (WinnerSet.singleton b).union (WinnerSet.singleton c)) :
    b ∈ (t.eval (fun x => ![WinnerSet.singleton a, WinnerSet.singleton b,
      WinnerSet.singleton c] (tag x))).val :=
  Results.Algebra.core_three_valuation_persistence a b c hab hac hbc tag t ht hf hs

theorem idempotency_certificates : ∀ {Role : Type u} [Fintype Role] (_three : Fin 3 ↪ Role),
    (∀ D : Set (WinnerSet Role), (∀ A ∈ D, WinnerSet.Ambiguous A) →
      ((∀ (n : ℕ) (t : Term Role (Fin n)),
        (∀ A ∈ D, t.eval (fun _ => A) = A) →
          ∀ A : WinnerSet Role, t.eval (fun _ => A) = A) ↔
        (∀ k, ∃ A ∈ D, k ∉ A.val) ∧
          (∀ a b, (∀ A ∈ D, a ∈ A.val ↔ b ∈ A.val) → a = b))) ∧
    (∀ D : Finset (WinnerSet Role),
      (∀ (n : ℕ) (t : Term Role (Fin n)),
        (∀ A ∈ D, t.eval (fun _ => A) = A) →
          ∀ A : WinnerSet Role, t.eval (fun _ => A) = A) →
      (if Fintype.card Role = 3 then 3 else Nat.clog 2 (Fintype.card Role + 1)) ≤ D.card) ∧
    (∃ D : Finset (WinnerSet Role), (∀ A ∈ D, WinnerSet.Ambiguous A) ∧
      (∀ (n : ℕ) (t : Term Role (Fin n)),
        (∀ A ∈ D, t.eval (fun _ => A) = A) →
          ∀ A : WinnerSet Role, t.eval (fun _ => A) = A) ∧
      D.card = if Fintype.card Role = 3 then 3 else Nat.clog 2 (Fintype.card Role + 1)) :=
  @KFOL.Results.idempotency_certificates

theorem reset_substitution : ∀ {Var : Type v} {Var' : Type w} [DecidableEq Var] [DecidableEq Var']
    (t : Reset.Term Var) (inner : Var → Reset.Term Var'),
    Reset.Term.root (t.subst inner) = (inner t.root).root ∧
    (∀ {Role : Type u} (valuation : Var' → WinnerSet Role),
      Reset.Term.eval (t.subst inner) valuation =
        t.eval (fun i => (inner i).eval valuation)) ∧
    (∀ j, Reset.Term.table (t.subst inner) j = Reset.Term.minimize
      (t.varFinset.biUnion (fun i => (t.table i).biUnion (fun A =>
        ((inner i).table j).image (fun C => A.image (fun k => (inner k).root) ∪ C))))) :=
  @KFOL.Results.reset_substitution

theorem reset_family_product : ∀ {Var : Type v} [DecidableEq Var] (s t : Reset.Term Var),
    (Reset.Term.step s t).feasible =
      {D : Finset Var | D = ∅ ∨ ∃ A ∈ s.feasible, ∃ C ∈ t.feasible,
        C.Nonempty ∧ D = A ∪ C} :=
  @KFOL.Results.reset_family_product

theorem core_variable_bound_obstruction : ∀ {Role : Type u} [DecidableEq Role] [Fintype Role]
    (_three : Fin 3 ↪ Role),
    letI := Equational.coreStructure Role
    letI := Core.Native.structureOf (Role := Role)
    Fintype.card (Core.Native Role) = Fintype.card Role + 2 ∧
    (∀ e : Equational.Identity (Equational.CoreSymbol Role),
      e.variableCount ≤ Fintype.card Role → e.Holds (WinnerSet Role) →
        e.Holds (Core.Native Role)) ∧
    (Core.exhaustionIdentity _three).Holds (WinnerSet Role) ∧
    ¬(Core.exhaustionIdentity _three).Holds (Core.Native Role) ∧
    (Core.exhaustionIdentity _three).variableCount = Fintype.card Role + 1 ∧
    ¬Equational.InVariety (Equational.CoreSymbol Role) (WinnerSet Role) (Core.Native Role) ∧
    (∀ T : Equational.Theory (Equational.CoreSymbol Role),
      (∀ e ∈ T, e.variableCount ≤ Fintype.card Role) → ¬Equational.IsBasis (WinnerSet Role) T) ∧
    (∀ T : Equational.Theory (Equational.CoreSymbol Role),
      Equational.IsBasis (WinnerSet Role) T → ∃ e ∈ T, Fintype.card Role + 1 ≤ e.variableCount) :=
  @KFOL.Results.core_variable_bound_obstruction

/-- `owner:thm:two-laws` for reset alone. -/
theorem reset_equation_minimum {Role : Type u} (three : Fin 3 ↪ Role) :
    letI := Reset.structureOf (WinnerSet.reset (Role := Role))
    Equational.Rooted.Minimum Reset.Symbol (WinnerSet Role) 2 :=
  Reset.minimum_count three

/-- `owner:thm:several` in the smaller language. -/
theorem guards_without_reset_variables {Role : Type u} {D : Type v}
    [Fintype D] [Nonempty D] [Fintype Role] (ι : D ↪ Role) (three : Fin 3 ↪ Role) :
    letI := Owner.Several.Bare.reduced (Owner.Several.players ι)
    let w := Owner.Several.width ι
    (∃ T : Equational.Theory (Owner.Several.Bare.Guard D),
      T.Finite ∧ Equational.IsBasis (WinnerSet Role) T ∧ Equational.HasVariableBound T w) ∧
    ∀ (T : Equational.Theory (Owner.Several.Bare.Guard D)) n, Equational.IsBasis (WinnerSet Role) T →
      Equational.HasVariableBound T n → w ≤ n :=
  Owner.Several.Bare.sharp ι three

theorem guards_without_reset_equations {Role : Type u} {D : Type v}
    [Fintype D] [Nonempty D] [Fintype Role] (ι : D ↪ Role) (three : Fin 3 ↪ Role) :
    letI := Owner.Several.Bare.reduced (Owner.Several.players ι)
    Equational.Rooted.Minimum (Owner.Several.Bare.Guard D) (WinnerSet Role)
      (max 2 (Fintype.card D)) :=
  Owner.Several.Bare.count ι three

open Equational Equational.Rooted in
/-- `owner:prop:minimum-general`. The extra condition is needed only
to sharpen the lower bound when there is one basic operation. -/
theorem rooted_equation_bounds {σ : ℕ → Type u} [Finite (Op σ)] [Nonempty (Op σ)]
    {M : Type v} [(language σ).Structure M] {P : Product σ} (law : P.Laws M)
    (pres : Preserves P.port M) (fb : HasFiniteBasis σ M) :
    (∃ T : Theory σ, T.Finite ∧ IsBasis M T ∧ T.ncard ≤ max 2 (Nat.card (Op σ))) ∧
    (∀ T : Theory σ, T.Finite → IsBasis M T → Nat.card (Op σ) ≤ T.ncard) ∧
    ((2 ≤ Nat.card (Op σ) ∨ Regular σ M ∧ ∃ k, 2 ≤ k ∧ Nonempty (σ k)) →
      Minimum σ M (max 2 (Nat.card (Op σ)))) :=
  ⟨Equational.Rooted.upper law pres fb,
    fun _ => Equational.Rooted.lower P.port law.idem pres,Equational.Rooted.minimum law pres fb⟩

/-- `owner:thm:no-four-variable-basis`: the concrete local obstruction. -/
theorem owner_four_variable_obstruction :
    letI := Owner.fourStructure (Role := Unit)
    Fintype.card Owner.FourVariableObstruction.Carrier = 6 ∧
    (∀ e : Equational.Identity (Owner.Symbol Unit), e.variableCount ≤ 4 →
      e.Holds Owner.Four → e.Holds Owner.FourVariableObstruction.Carrier) ∧
    Owner.FourVariableObstruction.actionBand.Holds Owner.Four ∧
    ¬Owner.FourVariableObstruction.actionBand.Holds Owner.FourVariableObstruction.Carrier ∧
    Owner.FourVariableObstruction.actionBand.variableCount = 5 :=
  Results.Algebra.owner_four_variable_obstruction

theorem core_typed_upper_clone_cover : ∀ {Role : Type u} [DecidableEq Role]
    {C : Type v} [(Equational.language (Equational.CoreSymbol Role)).Structure C]
    {P : Type w} [(Equational.language (Equational.CoreSymbol Role)).Structure P]
    (_three : Fin 3 ↪ Role)
    (hC : letI := Equational.coreStructure Role
      Equational.InVariety (Equational.CoreSymbol Role) (WinnerSet Role) C)
    (e : C)
    (_reflecting : ∀ (r : Role) (c : C),
      Core.join _three (Core.operation r e c) e = e → Core.join _three c e = e)
    (R : Set Role) (_proper : R ≠ Set.univ)
    (η : Core.ideal hC _three e →[Equational.language (Equational.CoreSymbol Role)]
      Core.Native.atomicRestriction R)
    (_typed : ∀ (c : Core.ideal hC _three e) (r : Role),
      (η c).val = Core.Native.atom r ↔ Core.operation r e c.val ≠ e)
    (_hP : letI := Equational.coreStructure Role
      Equational.InVariety (Equational.CoreSymbol Role) (WinnerSet Role) P)
    (q : P →[Equational.language (Equational.CoreSymbol Role)] C)
    (_onto : Function.Surjective q)
    (label : P →[Equational.language (Equational.CoreSymbol Role)] Core.Native.atomicRestriction R)
    (_compatible : ∀ (u : P) (hu : Core.join _three (q u) e = e), label u = η ⟨q u, hu⟩),
    letI := Equational.coreStructure Role
    letI := Core.upperStructure (Role := Role) e
    Equational.InVariety (Equational.CoreSymbol Role) (WinnerSet Role) (Option C) :=
  @KFOL.Results.core_typed_upper_clone_cover

theorem public_equilibrium_strategic_form : ∀ {Role : Type u} [DecidableEq Role]
    {g : Strategic.Tree Role} (p : Strategic.Profile g),
    (Strategic.IsNash p ↔ GameTheory.IsNash (Strategic.gameForm g)
      (Strategic.winningPreference Role) (fun _ => p)) ∧
    (Strategic.IsSubgamePerfect p ↔
      ∀ {h : Strategic.Tree Role} (q : Strategic.Profile h), Strategic.Restriction p q →
        GameTheory.IsNash (Strategic.gameForm h) (Strategic.winningPreference Role) (fun _ => q)) :=
  @KFOL.Results.public_equilibrium_strategic_form

theorem public_term_interpretation : ∀ {Role : Type u} {Var : Type v}
    (components : Var → Strategic.Tree Role) (t : Term Role Var),
    Strategic.value (Strategic.compile components t) =
      t.eval (fun x => Strategic.value (components x)) :=
  @KFOL.Results.public_term_interpretation

theorem native_nonfinite_basis : ∀ {Role : Type u} [DecidableEq Role] [Finite Role]
    (_three : Fin 3 ↪ Role),
    letI := Core.Native.structureOf (Role := Role)
    (∀ (d : ℕ) (T : Equational.Theory (Equational.CoreSymbol Role)),
      (∀ e ∈ T, e.variableCount ≤ d) →
        ¬(∀ e : Equational.Identity (Equational.CoreSymbol Role),
          e.Holds (Core.Native Role) ↔ Equational.Derives T e.lhs e.rhs)) ∧
    (∀ T : Equational.Theory (Equational.CoreSymbol Role), T.Finite →
      ¬(∀ e : Equational.Identity (Equational.CoreSymbol Role),
        e.Holds (Core.Native Role) ↔ Equational.Derives T e.lhs e.rhs)) :=
  @KFOL.Results.native_nonfinite_basis

theorem round_protocol_foundations : ∀ {Role : Type u} [Fintype Role] [DecidableEq Role]
    (game : Rounds.Game Role)
    (order : GameTheory.Languages.Bridges.FOSGToEFG.ExplicitOrder Role),
    Finite game.execution.History ∧ Finite (game.serialized order).execution.History ∧
    game.information.PerfectRecall ∧ (game.serialized order).information.DecisionRecall ∧
    (∀ p : Rounds.Game.Position game, game.execution.Reachable p) ∧
    (∀ h : game.execution.History, game.information.IsSubgameRoot h) ∧
    (∃ bound, 0 < bound ∧ game.execution.BoundedHorizon bound) ∧
    (∃ bound, 0 < bound ∧ (game.serialized order).execution.BoundedHorizon bound) ∧
    (∀ payoff : Role → (game.serialized order).execution.History → ℝ,
      ∃ assessment : (game.serialized order).information.BehavioralAssessment,
        assessment.IsSequentialEquilibrium
          (game.serial_decision_recall order).decisionInformationAntichain
          (game.serial_well_founded_histories order) payoff) :=
  @KFOL.Results.round_protocol_foundations

theorem round_profile_consistency : ∀ {Role : Type u} [DecidableEq Role] [Finite Role]
    (game : Rounds.Game Role)
    (order : GameTheory.Languages.Bridges.FOSGToEFG.ExplicitOrder Role)
    (strategy : (i : Role) → (game.serialized order).information.BehavioralPolicy i),
    ∃ assessment : (game.serialized order).information.BehavioralAssessment,
      assessment.strategy = strategy ∧
      assessment.IsSequentiallyConsistent
        (game.serial_decision_recall order).decisionInformationAntichain ∧
      ∀ (h : game.execution.History) (ht : ¬ game.execution.terminal h.state) (i : Role),
        assessment.belief i (game.serialSite order h ht i) =
          game.productBelief order strategy h ht i :=
  @KFOL.Results.round_profile_consistency

theorem round_product_beliefs : ∀ {Role : Type u} [DecidableEq Role] [Finite Role]
    (game : Rounds.Game Role)
    (order : GameTheory.Languages.Bridges.FOSGToEFG.ExplicitOrder Role)
    (assessment : (game.serialized order).information.BehavioralAssessment)
    (_consistent : assessment.IsSequentiallyConsistent
      (game.serial_decision_recall order).decisionInformationAntichain),
    ∀ (h : game.execution.History) (ht : ¬ game.execution.terminal h.state) (i : Role),
      assessment.belief i (game.serialSite order h ht i) =
        game.productBelief order assessment.strategy h ht i :=
  @KFOL.Results.round_product_beliefs

theorem scalar_parallel_laws : (∀ x : ℝ, 0*x/(0+x) = 0 ∧ x*0/(x+0) = 0) ∧
    (∀ x y : ℝ, x*y/(x+y) = y*x/(y+x)) ∧
    (∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      (x*y/(x+y))*z/(x*y/(x+y)+z) = x*(y*z/(y+z))/(x+y*z/(y+z))) ∧
    (∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x ≤ y → x*z/(x+z) ≤ y*z/(y+z)) ∧
    (∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      x*(min y z)/(x+min y z) = min (x*y/(x+y)) (x*z/(x+z)) ∧
      x*(max y z)/(x+max y z) = max (x*y/(x+y)) (x*z/(x+z))) :=
  @KFOL.Results.scalar_parallel_laws

theorem scalar_rational_values : ∀ {Role : Type u} [Fintype Role] [DecidableEq Role]
    (a b : Role) (_hab : a ≠ b)
    (order : GameTheory.Languages.Bridges.FOSGToEFG.ExplicitOrder Role),
    (∀ term : Rounds.Game.ScalarTerm,
      (term.game a b).sequentialValues order =
        {Rounds.Game.Scalar.distribution a b (term.rate:ℝ) term.rate_nonneg_real term.rate_le_one_real}) ∧
    ({q : ℚ | ∃ term : Rounds.Game.ScalarTerm, term.UnaryGenerated ∧ term.rate = q} = Set.Icc 0 1) ∧
    (∀ (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1), ∃ term : Rounds.Game.ScalarTerm,
      term.UnaryGenerated ∧ (term.game a b).sequentialValues order =
        {Rounds.Game.Scalar.distribution a b (q:ℝ) (by exact_mod_cast h0) (by exact_mod_cast h1)}) :=
  @KFOL.Results.scalar_rational_values

section
open Rounds.Game GameTheory.Languages.Bridges.FOSGToEFG
variable {Role : Type u} [Fintype Role] [DecidableEq Role]

/-- Compactness in the real coordinates of actual SE winner laws. -/
theorem disclosed_compact (G : Rounds.Game Role) (order : ExplicitOrder Role) :
    IsCompact (Rounds.Game.weights '' G.sequentialValues order) :=
  Rounds.Game.compact_sequentialValues G order

/-- Arbitrary menus in the compared games. A single simultaneous pair
on the unique path to the component suffices. -/
theorem disclosed_pair_experiments (K : 3 ≤ Fintype.card Role) (order : ExplicitOrder Role)
    (G H : Rounds.Game Role) (o : Role) :
    G.sequentialValues order ⊆ H.sequentialValues order ↔
      ∀ E : Rounds.Game Role → Rounds.Game Role, PairGate.Experiment E →
        o ∈ possibleWinners ((E G).sequentialValues order) →
        o ∈ possibleWinners ((E H).sequentialValues order) :=
  Rounds.Game.sequentialValues_subset_iff_pair_experiments K order G H o

/-- Even repeated uses with only public choices above them cannot
distinguish a simplex from its boundary, for any observer. -/
theorem disclosed_public_insufficient (K : 3 ≤ Fintype.card Role) (order : ExplicitOrder Role) :
    ∃ g h : Strategic.Tree Role,
      (publicTree g).sequentialValues order = Set.univ ∧
      (publicTree h).sequentialValues order = {p | ∃ i, Rounds.Game.weights p i = 0} ∧
      (publicTree g).sequentialValues order ≠ (publicTree h).sequentialValues order ∧
      ∀ F : Rounds.Game Role → Rounds.Game Role, Rounds.Game.Public.Tests F →
        possibleWinners ((F (publicTree g)).sequentialValues order) =
          possibleWinners ((F (publicTree h)).sequentialValues order) :=
  Rounds.Game.Public.public_insufficient order K

/-- The observational preorder in the Boolean round language. -/
theorem disclosed_observation_order (K : 3 ≤ Fintype.card Role) (order : ExplicitOrder Role)
    (G H : Rounds.Game Role) (o : Role) :
    G.sequentialValues order ⊆ H.sequentialValues order ↔
      ∀ C : Rounds.Game.Context Role, C.BooleanMenus →
        o ∈ possibleWinners ((C.fill G).sequentialValues order) →
        o ∈ possibleWinners ((C.fill H).sequentialValues order) :=
  Rounds.Game.sequentialValues_subset_iff_boolean K order G H o

/-- Full abstraction for one observer without a two-role restriction. -/
theorem disclosed_full_abstraction (K : 3 ≤ Fintype.card Role) (order : ExplicitOrder Role)
    (G H : Rounds.Game Role) (o : Role) :
    G.sequentialValues order = H.sequentialValues order ↔
      ∀ C : Rounds.Game.Context Role, C.BooleanMenus →
        (o ∈ possibleWinners ((C.fill G).sequentialValues order) ↔
        o ∈ possibleWinners ((C.fill H).sequentialValues order)) :=
  Rounds.Game.sequentialValues_eq_iff_boolean K order G H o

/-- One question about a prescribed law, including point masses. -/
theorem disclosed_exact_point (order : ExplicitOrder Role) (K : 3 ≤ Fintype.card Role)
    (o : Role) (p : PMF Role) (t : Role → ℚ) (law : ∀ a, Rounds.Game.weights p a = (t a : ℝ)) :
    ∃ E : Rounds.Game Role → Rounds.Game Role, PairGate.Experiment E ∧ ∀ G : Rounds.Game Role,
      o ∈ possibleWinners ((E G).sequentialValues order) ↔ p ∈ G.sequentialValues order :=
  PairGate.exact_point order K o p t law

theorem disclosed_list_length (n : ℕ) :
    Fintype.card (Sym Role n) = (Fintype.card Role + n - 1).choose n :=
  Precision.list_length Role n

/-- The decoder returns exactly the laws indexed by affirmative answers. -/
theorem disclosed_reconstruction (order : ExplicitOrder Role) (o : Role)
    (K : 3 ≤ Fintype.card Role) (n D : ℕ)
    (hd : n + Fintype.card Role = D + 1)
    (big : (2 * Fintype.card Role + 1) * Fintype.card Role < n) :
    ∃ (E : Sym Role n → Rounds.Game Role → Rounds.Game Role) (q : Sym Role n → PMF Role),
      (∀ s, PairGate.Experiment (E s)) ∧
      ∀ G : Rounds.Game Role, Precision.Tracks ((Fintype.card Role : ℝ) / D)
        (G.sequentialValues order) (q '' {s | Precision.yes order o (E s) G}) :=
  Precision.reconstruct order o K n D hd big

/-- Every subset is realized, separated in distance, and recoverable bit by bit. -/
theorem disclosed_packing (order : ExplicitOrder Role) (K : 3 ≤ Fintype.card Role) (n : ℕ)
    {ε : ℝ} (fine : 2 * ε < 1 / (3 * (n : ℝ) + 4)) :
    ∃ F : Finset (Sym Role n) → Rounds.Game Role, (∀ S, PairGate.small (F S)) ∧
      (∀ o : Role, ∃ E : Sym Role n → Rounds.Game Role → Rounds.Game Role,
        (∀ s, PairGate.Experiment (E s)) ∧ ∀ s S, Precision.yes order o (E s) (F S) ↔ s ∈ S) ∧
      ∀ S T B, Precision.Tracks ε ((F S).sequentialValues order) B →
        Precision.Tracks ε ((F T).sequentialValues order) B → S = T :=
  Precision.packing order K n fine

theorem disclosed_query_lower (order : ExplicitOrder Role) (K : 3 ≤ Fintype.card Role) (n : ℕ)
    {ε : ℝ} (fine : 2 * ε < 1 / (3 * (n : ℝ) + 4)) (b : ℕ)
    (transcript : Rounds.Game Role → Fin b → Bool) (decode : (Fin b → Bool) → Set (PMF Role))
    (correct : ∀ G, PairGate.small G →
      Precision.Tracks ε (G.sequentialValues order) (decode (transcript G))) :
    (Fintype.card Role + n - 1).choose n ≤ b :=
  Precision.queries order K n fine b transcript decode correct

theorem disclosed_randomized_lower (order : ExplicitOrder Role) (K : 3 ≤ Fintype.card Role)
    (n : ℕ) {ε : ℝ} (fine : 2 * ε < 1 / (3 * (n : ℝ) + 4)) (b : ℕ)
    {Seed : Type v} [Fintype Seed] (μ : PMF Seed)
    (transcript : Seed → Rounds.Game Role → Fin b → Bool)
    (decode : Seed → (Fin b → Bool) → Set (PMF Role))
    (correct : ∀ G, PairGate.small G → 1/2 < Precision.success order μ ε transcript decode G) :
    (Fintype.card Role + n - 1).choose n ≤ b :=
  Precision.randomized order K n fine b μ transcript decode correct

end

theorem pair_game_boolean_full_abstraction : ∀ {Role : Type u} [Fintype Role] [DecidableEq Role]
    (a b c : Role) (_hab : a ≠ b) (_hac : a ≠ c) (_hbc : b ≠ c)
    (left right : Rounds.Game Role) (_hleft : left.UsesOnly a b) (_hright : right.UsesOnly a b)
    (order : GameTheory.Languages.Bridges.FOSGToEFG.ExplicitOrder Role),
    Countable {probe : Rounds.Game.ScalarTerm // probe.UnaryGenerated} ∧
    (left.sequentialValues order = right.sequentialValues order ↔
      ∀ context : Rounds.Game.Context Role, context.BooleanMenus →
        (c ∈ Rounds.Game.possibleWinners ((context.fill left).sequentialValues order) ↔
         c ∈ Rounds.Game.possibleWinners ((context.fill right).sequentialValues order))) ∧
    (left.sequentialValues order = right.sequentialValues order ↔
      ∀ context : Rounds.Game.Context Role, context.BooleanMenus →
        Rounds.Game.possibleWinners ((context.fill left).sequentialValues order) =
          Rounds.Game.possibleWinners ((context.fill right).sequentialValues order)) ∧
    (left.sequentialValues order = right.sequentialValues order ↔
      ∀ probe : Rounds.Game.ScalarTerm, probe.UnaryGenerated →
        (c ∈ Rounds.Game.possibleWinners
          ((Rounds.Game.publicChoice a left (probe.game a c)).sequentialValues order) ↔
         c ∈ Rounds.Game.possibleWinners
          ((Rounds.Game.publicChoice a right (probe.game a c)).sequentialValues order))) :=
  @KFOL.Results.pair_game_boolean_full_abstraction

theorem boolean_threshold_state_lower_bound : ∀ {Role : Type u} [Fintype Role] [DecidableEq Role]
    (a b c : Role) (_hab : a ≠ b) (_hac : a ≠ c) (_hbc : b ≠ c)
    (order : GameTheory.Languages.Bridges.FOSGToEFG.ExplicitOrder Role)
    (N : ℕ) {Summary : Type v} [Fintype Summary] (code : Fin (N+1) → Summary)
    (_adequate : ∀ n k, code n = code k → ∀ m : Fin N,
      (c ∈ Rounds.Game.possibleWinners
        ((Rounds.Game.threshold a b c n.val (m.val+1)).sequentialValues order) ↔
       c ∈ Rounds.Game.possibleWinners
        ((Rounds.Game.threshold a b c k.val (m.val+1)).sequentialValues order))),
    Function.Injective code ∧ N+1 ≤ Fintype.card Summary :=
  @KFOL.Results.boolean_threshold_state_lower_bound

theorem scalar_rational_observation_order : ∀ {Role : Type u} [Fintype Role] [DecidableEq Role]
    (a b c : Role) (_hab : a ≠ b) (_hac : a ≠ c) (_hbc : b ≠ c)
    (left right : Rounds.Game Role)
    (order : GameTheory.Languages.Bridges.FOSGToEFG.ExplicitOrder Role)
    (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (_hleft : left.sequentialValues order = {Rounds.Game.Scalar.distribution a b x hx0 hx1})
    (_hright : right.sequentialValues order = {Rounds.Game.Scalar.distribution a b y hy0 hy1}),
    x ≤ y ↔ ∀ probe : Rounds.Game.ScalarTerm, probe.UnaryGenerated → probe.rate < 1 →
      (c ∈ Rounds.Game.possibleWinners
        ((Rounds.Game.publicChoice a right (probe.game a c)).sequentialValues order) →
       c ∈ Rounds.Game.possibleWinners
        ((Rounds.Game.publicChoice a left (probe.game a c)).sequentialValues order)) :=
  @KFOL.Results.scalar_rational_observation_order

open GameTheory GameTheory.Math.Probability Rounds.Game Rounds.Game.Scalar in
theorem scalar_diagonal_security : ∀ {Role : Type u} [DecidableEq Role] [Fintype Role] (a b : Role) (_hab : a ≠ b) (x y : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (_hs : 0 < x+y),
    ∃ (row : PMF (Fin (binarySizes a b a+1)))
      (col : PMF (Fin (binarySizes a b b+1))),
      (row 0).toReal = y/(x+y) ∧
      (col 0).toReal = y/(x+y) ∧
      ∀ profile : (i : Role) → PMF (Fin (binarySizes a b i+1)),
        ((stageForm (binarySizes a b) (diagonalTable a b
          (distribution a b x hx0 hx1) (distribution a b y hy0 hy1))).mixed.play
            (Profile.update (sig := {Strategy := fun i => PMF (Fin (binarySizes a b i+1)),Outcome := Role})
              profile a row) a).toReal = x*y/(x+y) ∧
        ((stageForm (binarySizes a b) (diagonalTable a b
          (distribution a b x hx0 hx1) (distribution a b y hy0 hy1))).mixed.play
            (Profile.update (sig := {Strategy := fun i => PMF (Fin (binarySizes a b i+1)),Outcome := Role})
              profile b col) a).toReal = x*y/(x+y) :=
  @KFOL.Results.scalar_diagonal_security

theorem public_choice_small_support : ∀ {Role : Type u} {Index : Type v}
    [Fintype Role] [Nontrivial Role] [Nonempty Index]
    (owner : Role) (branches : Index → Strategic.Tree Role),
    ∃ (S : Finset Index) (_ : S.Nonempty) (term : Term Role S),
      S.card ≤ Fintype.card Role - 1 ∧ term.IsCore ∧
      Strategic.possibleWinners (Strategic.compile (fun i : S => branches i.val) term) =
        Strategic.FiniteChoice.possibleWinners owner branches :=
  @KFOL.Results.public_choice_small_support

theorem public_choice_support_sharp : ∀ {Role : Type u} [Fintype Role] [DecidableEq Role]
    (owner : Role),
    Strategic.FiniteChoice.possibleWinners owner
      (fun i : {r : Role // r ≠ owner} => Strategic.Tree.leaf i.val) = {r | r ≠ owner} ∧
    ∀ (S : Finset Role) (_hS : S.Nonempty), owner ∉ S →
      Strategic.FiniteChoice.possibleWinners owner (fun i : S => Strategic.Tree.leaf i.val) =
        {r | r ≠ owner} →
      S = Finset.univ.erase owner ∧ S.card = Fintype.card Role - 1 :=
  @KFOL.Results.public_choice_support_sharp

theorem reset_circuit_exponential_tables : ∀ (n : ℕ),
    ∃ (equation : Circuit.Equation Reset.Symbol (Bool ⊕ (ℕ × Bool)))
      (term : Reset.Term (Bool ⊕ (ℕ × Bool))),
      equation.WellFormed ∧ equation.gates.length = 6*n+3 ∧
      Circuit.operationCount equation.gates = 4*n+1 ∧
      Circuit.edgeCount equation.gates = 8*n+2 ∧
      equation.unfold = some (term,term) ∧ 2^n ≤ (term.table (.inl true)).card :=
  @KFOL.Results.reset_circuit_exponential_tables

theorem reset_circuit_tree_succinctness : ∀ (n : ℕ),
    ∃ (equation : Circuit.Equation Reset.Symbol (Bool ⊕ (ℕ × Bool)))
      (term : Reset.Term (Bool ⊕ (ℕ × Bool))),
      equation.WellFormed ∧ equation.gates.length = 6*n+3 ∧
      equation.gates.countP (fun gate => match gate with | .input _ => true | .func _ _ => false) = 2*n+2 ∧
      Circuit.operationCount equation.gates = 4*n+1 ∧
      Circuit.edgeCount equation.gates = 8*n+2 ∧
      equation.unfold = some (term,term) ∧
      (term.table (.inl true)).card = 2^n ∧
      (∀ A ∈ term.table (.inl true), A.card = n+1) ∧
      term.occurrences (.inl true) = 2^n ∧
      ∀ (Role : Type u) (_three : Fin 3 ↪ Role) (other : Reset.Term (Bool ⊕ (ℕ × Bool))),
        (∀ valuation : (Bool ⊕ (ℕ × Bool)) → WinnerSet Role,
          other.eval valuation = term.eval valuation) →
        2^n ≤ other.occurrences (.inl true) ∧
          2^n+1 ≤ other.leafCount ∧ 2^(n+1)+1 ≤ other.size :=
  @KFOL.Results.reset_circuit_tree_succinctness

theorem well_founded_quantifier_fold {Role : Type u} [Fintype Role] [Nontrivial Role]
    (G : Strategic.QuantifiedTree.{u,v} Role) :
    ∃ (pruned : Strategic.QuantifiedTree.{u,v} Role) (binary : Strategic.Tree Role)
      (pruning : Strategic.QuantifiedTree.Prunes (Fintype.card Role-1) G pruned),
      pruning.PreservesValues ∧ (∃ depth, Strategic.QuantifiedTree.DepthLE depth pruned) ∧
      Strategic.QuantifiedTree.Compiles pruned binary ∧
      Strategic.possibleWinners binary = Strategic.QuantifiedTree.possibleWinners G :=
  Results.Games.well_founded_quantifier_fold G

theorem serial_order_independence {Role : Type u} [Fintype Role] [DecidableEq Role]
    (G : Rounds.Game Role) (order : GameTheory.Languages.Bridges.FOSGToEFG.ExplicitOrder Role) :
    G.value = G.sequentialValues order :=
  Results.Games.value_eq_serial G order

theorem reset_circuit_reduction : ∀ {Role : Type u} (_three : Fin 3 ↪ Role)
    (formula : Reductions.CNF),
    (Circuit.ResetCNF.equation formula).WellFormed ∧
    (Circuit.ResetCNF.equation formula).gates.length =
      7 * (Reductions.ResetUnion.support formula).length + 2 * formula.flatten.length + 3 ∧
    Circuit.operationCount (Circuit.ResetCNF.equation formula).gates =
      5 * (Reductions.ResetUnion.support formula).length + 2 * formula.flatten.length + 1 ∧
    (let _ := Reset.structureOf (WinnerSet.reset (Role := Role))
     (Circuit.ResetCNF.equation formula).Holds (WinnerSet Role) ↔ ¬Reductions.Satisfiable formula) :=
  @KFOL.Results.reset_circuit_reduction

theorem reset_circuit_generator : ∀ {Role : Type u} {Var : Type v}
    (three : Fin 3 ↪ Role) (equation : Circuit.Equation Reset.Symbol Var),
    let _ := Reset.structureOf (WinnerSet.reset (Role := Role))
    equation.Holds (WinnerSet Role) ↔ equation.WellFormed ∧
      ∀ valuation : Var → WinnerSet Role,
        (∀ j, ∃ stage : Fin 3, valuation j = Reset.chainValue three stage) →
        ∃ value, equation.eval valuation = some (value,value) :=
  @KFOL.Results.reset_circuit_generator

open Classical in
theorem arbitrary_public_quantifier : ∀ {Role : Type u}
    (owner : Role) (Action : Type v) (nonempty : Nonempty Action)
    (next : Action → Strategic.QuantifiedTree.{u,v} Role),
    Strategic.QuantifiedTree.possibleWinners (.node owner Action nonempty next) =
      if ∃ a, Strategic.QuantifiedTree.possibleWinners (next a) = {owner} then {owner}
      else {player | ∃ a, player ∈ Strategic.QuantifiedTree.possibleWinners (next a)} :=
  @KFOL.Results.arbitrary_public_quantifier

theorem reset_table_size {Var : Type v} [DecidableEq Var] (t : Reset.Term Var) :
    (∀ j, (t.table j).card ≤ t.occurrences j) ∧
    (∑ j ∈ t.varFinset, (t.table j).card) ≤ t.leafCount ∧
    t.size + 1 = 2 * t.leafCount :=
  Results.Algebra.reset_table_size t

theorem two_player_forcing_coordinates : ∀ {Role : Type u} (labels : Fin 2 ≃ Role),
    Function.Injective (TwoPlayers.forcingCoordinates labels) ∧
    (∀ A B : WinnerSet Role,
      TwoPlayers.forcingCoordinates labels (WinnerSet.choice (labels 0) A B) =
        ((TwoPlayers.forcingCoordinates labels A).1 || (TwoPlayers.forcingCoordinates labels B).1,
         (TwoPlayers.forcingCoordinates labels A).2 && (TwoPlayers.forcingCoordinates labels B).2)) ∧
    (∀ A B : WinnerSet Role,
      TwoPlayers.forcingCoordinates labels (WinnerSet.choice (labels 1) A B) =
        ((TwoPlayers.forcingCoordinates labels A).1 && (TwoPlayers.forcingCoordinates labels B).1,
         (TwoPlayers.forcingCoordinates labels A).2 || (TwoPlayers.forcingCoordinates labels B).2)) ∧
    (∀ A : WinnerSet Role,
      TwoPlayers.forcingCoordinates labels (WinnerSet.rename (Equiv.swap (labels 0) (labels 1)) A) =
        ((TwoPlayers.forcingCoordinates labels A).2,(TwoPlayers.forcingCoordinates labels A).1)) ∧
    (∀ p : Bool × Bool, (∃ A, TwoPlayers.forcingCoordinates labels A = p) ↔
      ¬(p.1 = true ∧ p.2 = true)) :=
  @KFOL.Results.two_player_forcing_coordinates

/-! ## Guarded navigation queries and their expressive boundaries -/

theorem public_query_compilation {Role : Type u} {Var : Type v} [DecidableEq Role]
    (t : Term Role Var) (ht : t.IsPublic) :
    (∀ (valuation : Var → WinnerSet Role) (node : Query.Node valuation),
      (Query.compile t ht).Holds (Query.document valuation) .root node ↔
        ∃ r ∈ (t.eval valuation).val, node = .role r) ∧
    (Query.compile t ht).size ≤ 12 * t.size ^ 2 :=
  Query.public_compilation t ht

theorem public_query_equivalence {Role : Type u} {Var : Type v} [DecidableEq Role]
    (s t : Term Role Var) (hs : s.IsPublic) (ht : t.IsPublic) :
    (∀ (valuation : Var → WinnerSet Role) (node : Query.Node valuation),
      (Query.compile s hs).Holds (Query.document valuation) .root node ↔
        (Query.compile t ht).Holds (Query.document valuation) .root node) ↔ s.Equivalent t :=
  Query.compile_equivalence s t hs ht

theorem finite_powerset_relational_representation {α : Type u} [Finite α] (mul : Set α → Set α → Set α)
    (assoc : ∀ A B C, mul (mul A B) C = mul A (mul B C))
    (add_left : ∀ A B C, mul (A ∪ B) C = mul A C ∪ mul B C)
    (add_right : ∀ A B C, mul A (B ∪ C) = mul A B ∪ mul A C)
    (zero_left : ∀ A, mul ∅ A = ∅) (zero_right : ∀ A, mul A ∅ = ∅) :
    Function.Injective (Relational.regularRelation mul) ∧
    Relational.regularRelation mul ∅ = (fun _ _ => False) ∧
    (∀ A B, Relational.regularRelation mul (A ∪ B) = fun x y =>
      Relational.regularRelation mul A x y ∨ Relational.regularRelation mul B x y) ∧
    ∀ A B, Relational.regularRelation mul (mul A B) =
      Relation.Comp (Relational.regularRelation mul A) (Relational.regularRelation mul B) :=
  Relational.finite_powerset_representation mul assoc add_left add_right zero_left zero_right

theorem owned_choice_zero_extension {Role : Type u} (owner : Role) :
    (∀ A B : WinnerSet Role, choiceWithZero owner A.val B.val = (choice owner A B).val) ∧
    (∀ A B C, choiceWithZero owner (choiceWithZero owner A B) C =
      choiceWithZero owner A (choiceWithZero owner B C)) ∧
    (∀ A B, choiceWithZero owner A B = choiceWithZero owner B A) ∧
    (∀ A, choiceWithZero owner A A = A) ∧
    (∀ A B C, choiceWithZero owner (A ∪ B) C =
      choiceWithZero owner A C ∪ choiceWithZero owner B C) ∧
    (∀ A B C, choiceWithZero owner A (B ∪ C) =
      choiceWithZero owner A B ∪ choiceWithZero owner A C) ∧
    (∀ A, choiceWithZero owner ∅ A = ∅) ∧
    ∀ A, choiceWithZero owner A ∅ = ∅ :=
  WinnerSet.choiceWithZero_laws owner

theorem owned_choice_zero_representation {Role : Type u} (owner : Role) :
    Function.Injective (Relational.regularRelation (choiceWithZero owner)) ∧
    Relational.regularRelation (choiceWithZero owner) ∅ = (fun _ _ => False) ∧
    (∀ A B, Relational.regularRelation (choiceWithZero owner) (A ∪ B) = fun x y =>
      Relational.regularRelation (choiceWithZero owner) A x y ∨
      Relational.regularRelation (choiceWithZero owner) B x y) ∧
    ∀ A B, Relational.regularRelation (choiceWithZero owner) (choiceWithZero owner A B) =
      Relation.Comp (Relational.regularRelation (choiceWithZero owner) A)
        (Relational.regularRelation (choiceWithZero owner) B) :=
  WinnerSet.choiceWithZero_representation owner

theorem owned_choice_relational_representation {Role : Type u} (owner : Role) :
    Function.Injective (Query.relation owner) ∧
    (∀ A B : WinnerSet Role, Query.relation owner (A.union B) =
      fun x y => Query.relation owner A x y ∨ Query.relation owner B x y) ∧
    ∀ A B : WinnerSet Role, Query.relation owner (WinnerSet.choice owner A B) =
      Relation.Comp (Query.relation owner A) (Query.relation owner B) :=
  Query.relational_representation owner

theorem reset_no_relational_representation {Role : Type u}
    (a b c : Role) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (Node : Type v) :
    ¬∃ encode : WinnerSet Role → Node → Node → Prop, Function.Injective encode ∧
      (∀ A B, encode (A.union B) = fun x y => encode A x y ∨ encode B x y) ∧
      ∀ A B, encode (A.reset B) = Relation.Comp (encode A) (encode B) :=
  Query.no_reset_relational_representation a b c hab hac hbc Node

theorem intersection_not_definable {Role : Type u} (three : Fin 3 ↪ Role) :
    ¬∃ t : Term Role (Fin 2), ∀ valuation : Fin 2 → WinnerSet Role,
      ((valuation 0).val ∩ (valuation 1).val).Nonempty →
        (t.eval valuation).val = (valuation 0).val ∩ (valuation 1).val :=
  Query.no_intersection three

theorem expanded_variety_envelope {Role : Type u} (three : Fin 3 ↪ Role) (M : Type v)
    [(Equational.language (Equational.CoreSymbol Role)).Structure M] [Nonempty M] :
    let _ := Equational.coreStructure Role
    let _ := Equational.publicStructure Role
    let _ := Equational.fullStructure Role
    let _ := Envelope.structureOf (Role := Role) (M := M)
    let _ := Envelope.publicStructureOf (Role := Role) (M := M)
    (Equational.InVariety (Equational.CoreSymbol Role) (WinnerSet Role) M ↔
      Equational.InVariety (Equational.PublicSymbol Role) (WinnerSet Role) (Envelope.Carrier Role M)) ∧
    (Equational.InVariety (Equational.CoreSymbol Role) (WinnerSet Role) M ↔
      Equational.InVariety (Equational.FullSymbol Role) (WinnerSet Role) (Envelope.Carrier Role M)) :=
  Results.Algebra.expanded_variety_envelope three M

theorem permutation_envelope_cardinality {Role : Type u} [DecidableEq Role] [Fintype Role]
    (M : Type v) [Fintype M] :
    Fintype.card (Envelope.Carrier Role M) =
      1 + (Fintype.card Role).factorial * Fintype.card M :=
  Results.Algebra.permutation_envelope_cardinality M

/-! ## Canonical Boolean extensions and cofactor obstructions -/

theorem canonical_stable_separating_source {Var : Type u} [Fintype Var] [DecidableEq Var]
    (f : (Var → Bool) → Bool) (realized : Bichain.HasCanonicalRealizer f) :
    ∀ A B, f A = true → f B = false → ∃ j, A j = true ∧ B j = false ∧
      ∀ lower upper, lower ≤ upper → lower ≤ B → A ≤ upper →
        Bichain.Essential f lower upper j :=
  Bichain.HasCanonicalRealizer.stableSeparatingSource realized

theorem canonical_cofactor_obstruction :
    Monotone Bichain.squareSwitch ∧ ¬ Bichain.HasCanonicalRealizer Bichain.squareSwitch ∧
      ∀ j bit, ∃ t : Bichain.Term (Fin 5), t.IsReadOnce ∧
        ∀ v, t.eval v = Bichain.canonicalExtension
          (Bichain.booleanCofactor Bichain.squareSwitch j bit) v :=
  Bichain.squareSwitch_cofactor_obstruction

theorem read_once_canonical_extension {Var : Type u} [Fintype Var] [DecidableEq Var]
    (t : Bichain.Term Var) (readOnce : t.IsReadOnce) (f : (Var → Bool) → Bool)
    (boolean : ∀ a, t.eval (fun i => Bichain.Value.ofBool (a i)) = Bichain.Value.ofBool (f a)) :
    ∀ v, t.eval v = Bichain.canonicalExtension f v :=
  Bichain.Term.IsReadOnce.canonical readOnce f boolean

/-! ## Atomic input logic and coalescing roles -/

theorem atomic_possible_win_np_complete {K : ℕ} (two : 2 ≤ K) (winner : Fin K) :
    Cslib.Complexity.NPComplete Turing.MultiTapeTM.encBits
      (Problems.atomicPossibleWinLanguage K winner) :=
  Complexity.AtomicWin.language_npComplete_of_two two winner

theorem public_atomic_possible_win_p {K : ℕ} (winner : Fin K) :
    Problems.publicAtomicPossibleWinLanguage K winner ∈
      Cslib.Complexity.P Turing.MultiTapeTM.encBits :=
  Complexity.AtomicWin.public_language_mem_P winner

theorem public_atomic_possible_win_test {Role : Type u} {Var : Type v}
    {term : Term Role Var} (publicOnly : term.IsPublic) (winner : Role) :
    term.AtomicPossibleWin winner ↔
      winner ∈ (term.eval (fun _ => WinnerSet.singleton winner)).val :=
  publicOnly.atomicPossibleWin_iff winner

theorem atomic_sorted_calculus {Role : Type u} [Finite Role] :
    (Set.range (@AtomicLogic.basis Role)).Finite ∧
      ∀ (n : ℕ) (s t : Term Role (Fin n)),
        AtomicLogic.Valid s t ↔ AtomicLogic.Derives
          (AtomicLogic.WinnerTerm.ofNative s) (AtomicLogic.WinnerTerm.ofNative t) :=
  AtomicLogic.finite_sorted_presentation

theorem atomic_no_unsorted_basis {Role : Type u} [Fintype Role] (three : Fin 3 ↪ Role) :
    ¬ ∃ theory : Equational.Theory (Equational.FullSymbol Role),
      ∀ (n : ℕ) (s t : Term Role (Fin n)),
        AtomicLogic.Valid s t ↔ Equational.Derives theory
          (Equational.Full.encode s) (Equational.Full.encode t) :=
  AtomicLogic.no_unsorted_equational_presentation three

theorem atomic_sorted_substitution {Role : Type u} {n m : ℕ}
    {s t : Term Role (Fin n)}
    (proof : AtomicLogic.Derives (AtomicLogic.WinnerTerm.ofNative s)
      (AtomicLogic.WinnerTerm.ofNative t))
    (replacement : Fin n → Term Role (Fin m))
    (atomic : ∀ x, (replacement x).AtomPreserving) :
    AtomicLogic.Derives (AtomicLogic.WinnerTerm.ofNative (s.subst replacement))
      (AtomicLogic.WinnerTerm.ofNative (t.subst replacement)) :=
  AtomicLogic.derives_subst_atom_preserving proof replacement atomic

theorem coalition_direct_image {Role : Type u} {Team : Type v} (f : Role → Team) :
    CoalitionMaps.Intertwines f (CoalitionMaps.image f) ↔
      Function.Injective f ∨ (∃ q, ∀ r, f r = q) :=
  CoalitionMaps.image_intertwines_iff f

theorem coalition_singleton_team {Role : Type u} {Team : Type v}
    (f : Role → Team) (c : Role) (q : Team)
    (different : f c ≠ q) (others : ∀ r, r ≠ c → f r = q) (G : Strategic.Tree Role) :
    Strategic.value (G.mapRoles f) =
      if Strategic.value G = WinnerSet.singleton c then WinnerSet.singleton (f c)
        else WinnerSet.singleton q :=
  CoalitionMaps.value_mapRoles_singletonBlock f c q different others G

theorem coalition_winner_upper_bound {Role : Type u} {Team : Type v}
    (f : Role → Team) (G : Strategic.Tree Role) :
    (Strategic.value (G.mapRoles f)).val ⊆ (CoalitionMaps.image f (Strategic.value G)).val :=
  CoalitionMaps.value_mapRoles_subset_image f G

/-! ## Ideal representation of arbitrary winner-variety models -/

attribute [local instance] Equational.coreStructure Equational.publicStructure
  Equational.fullStructure

/-- `olv:thm:ideal-representation`: recovery in the original core signature. -/
theorem core_ideal_representation {Role : Type u} {M : Type v}
    [(Equational.language (Equational.CoreSymbol Role)).Structure M]
    (hM : Equational.InVariety (Equational.CoreSymbol Role) (WinnerSet Role) M)
    (three : Fin 3 ↪ Role) :
    letI := Core.modelSemilattice hM three
    IsCompactlyGenerated (IdealDuality.Ideals M) ∧ Nontrivial (IdealDuality.Ideals M) ∧
      (letI := IdealDuality.coreFrameStructure hM three
       Nonempty (M ≃[Equational.language (Equational.CoreSymbol Role)]
         IdealDuality.PositiveCompact (IdealDuality.Ideals M))) :=
  IdealDuality.core_variety_representation hM three

theorem public_ideal_representation {Role : Type u} {M : Type v}
    [(Equational.language (Equational.PublicSymbol Role)).Structure M]
    (hM : Equational.InVariety (Equational.PublicSymbol Role) (WinnerSet Role) M)
    (three : Fin 3 ↪ Role) :
    letI := (IdealDuality.coreToPublic Role).reduct M
    letI := Core.modelSemilattice (IdealDuality.public_core_inVariety hM) three
    IsCompactlyGenerated (IdealDuality.Ideals M) ∧ Nontrivial (IdealDuality.Ideals M) ∧
      (letI := IdealDuality.publicFrameStructure hM three
       Nonempty (M ≃[Equational.language (Equational.PublicSymbol Role)]
         IdealDuality.PositiveCompact (IdealDuality.Ideals M))) :=
  IdealDuality.public_variety_representation hM three

theorem full_ideal_representation {Role : Type u} {M : Type v}
    [(Equational.language (Equational.FullSymbol Role)).Structure M]
    (hM : Equational.InVariety (Equational.FullSymbol Role) (WinnerSet Role) M)
    (three : Fin 3 ↪ Role) :
    letI := (IdealDuality.coreToFull Role).reduct M
    letI := Core.modelSemilattice (IdealDuality.full_core_inVariety hM) three
    IsCompactlyGenerated (IdealDuality.Ideals M) ∧ Nontrivial (IdealDuality.Ideals M) ∧
      (letI := IdealDuality.fullFrameStructure hM three
       Nonempty (M ≃[Equational.language (Equational.FullSymbol Role)]
         IdealDuality.PositiveCompact (IdealDuality.Ideals M))) :=
  IdealDuality.full_variety_representation hM three

theorem ideal_carrier_recovery (A : Type u) [SemilatticeSup A] :
    Nonempty (A ≃o IdealDuality.PositiveCompact (IdealDuality.Ideals A)) :=
  IdealDuality.carrier_recovery A

theorem ideal_lattice_recovery (L : Type u) [CompleteLattice L] [IsCompactlyGenerated L] :
    Nonempty (L ≃o IdealDuality.Ideals (IdealDuality.PositiveCompact L)) :=
  IdealDuality.frame_recovery L

theorem ideal_homomorphism_recovery (A : Type u) (B : Type v)
    [SemilatticeSup A] [SemilatticeSup B] :
    (∀ f : SupHom A B, IdealDuality.recoverHom (IdealDuality.comap f) = f) ∧
      (∀ g : IdealDuality.IdealMap (IdealDuality.Ideals B) (IdealDuality.Ideals A),
        IdealDuality.comap (IdealDuality.recoverHom g) = g) :=
  IdealDuality.hom_recovery A B

theorem ideal_cooperation_recovery {L : Type u} [CompleteLattice L]
    (δ : IdealDuality.IdealMap L
      (IdealDuality.BiIdeal (IdealDuality.PositiveCompact L) (IdealDuality.PositiveCompact L)))
    (x : L) :
    IdealDuality.BiIdeal.operation (IdealDuality.reconstruct δ) (IdealDuality.compactIdeal x) =
      δ x :=
  IdealDuality.cooperation_reconstruct δ x

theorem ideal_operator_homomorphisms {A : Type u} {B : Type v}
    [SemilatticeSup A] [SemilatticeSup B]
    (f : SupHom A B) (m : SupHom A (SupHom A A)) (n : SupHom B (SupHom B B)) :
    (∀ a b, f (m a b) = n (f a) (f b)) ↔
      ∀ J : IdealDuality.Ideals B,
        IdealDuality.BiIdeal.operation m (IdealDuality.comap f J) =
          IdealDuality.BiIdeal.preimage f f (IdealDuality.BiIdeal.operation n J) :=
  IdealDuality.preserves_operation_iff_diagram f m n

/-! ## Value-dependent schedules and private boundaries -/

theorem dependent_unbounded_execution {Role : Type u} (alice bob carol : Role) :
    WellFounded (DependentSchedule.Script.Child.{u,v} (Role := Role)) ∧
    (∀ n, ¬DependentSchedule.Script.DepthLE n
      (DependentSchedule.Script.unbounded alice bob carol)) ∧
    ∀ n, DependentSchedule.Script.traceLength
      (DependentSchedule.Script.unbounded alice bob carol)
      ((DependentSchedule.Script.unbounded alice bob carol).runFull
        (DependentSchedule.Script.unboundedStrategies alice bob carol n)).1 = n + 1 :=
  DependentSchedule.Results.wellFounded_with_unbounded alice bob carol

open DependentSchedule in
theorem dependent_private_connection {View : Type u} {Answer : View → Type v}
    {Result : Type w} {NextResult : Type*} {Role : Type*}
    (G : ViewArena View Answer Result)
    (next : Result → ViewArena View Answer NextResult) :
    Nonempty ((ViewArena.graft G next).Policies ≃
      Views.GluingData Answer G.legalViews (ViewArena.suffixViews G next)) ∧
    (∀ policy : (ViewArena.graft G next).Policies,
      (ViewArena.graft G next).run policy =
        (next (G.run (ViewArena.firstPolicy G next policy))).run
          (ViewArena.secondPolicy G next policy
            (G.run (ViewArena.firstPolicy G next policy))
            (ViewArena.run_exits G (ViewArena.firstPolicy G next policy)))) ∧
    ∀ (owner : View → Role) (player : Role)
      (source target : (ViewArena.graft G next).Policies),
      Views.Deviation owner player source target ↔
        Views.Deviation owner player (ViewArena.firstPolicy G next source)
          (ViewArena.firstPolicy G next target) ∧
        Views.Deviation owner player (ViewArena.remainingPolicy G next source)
          (ViewArena.remainingPolicy G next target) :=
  DependentSchedule.Results.private_connection G next

open DependentSchedule in
theorem dependent_graft_associativity {View : Type u} {Answer : View → Type v}
    {Result : Type w} {Middle Last : Type*}
    (G : ViewArena View Answer Result) (next : Result → ViewArena View Answer Middle)
    (last : Middle → ViewArena View Answer Last) :
    ViewArena.graft (ViewArena.graft G next) last =
      ViewArena.graft G (fun result => ViewArena.graft (next result) last) :=
  ViewArena.graft_assoc G next last

open DependentSchedule in
theorem dependent_graft_identity {View : Type u} {Answer : View → Type v} {Result : Type w}
    (G : ViewArena View Answer Result) : ViewArena.graft G ViewArena.done = G :=
  ViewArena.graft_done G

/-! ## Infinite public plays and objective-sensitive fixed points -/

theorem infinite_buchi_path {State : Type u} (step : State → State → Prop)
    (allowed visits : Set State) (inside : visits ⊆ allowed) (state : State) :
    state ∈ InfiniteGames.buchi step allowed visits ↔
      InfiniteGames.BuchiRun step allowed visits state :=
  InfiniteGames.mem_buchi_iff inside

theorem infinite_subgame_perfection {Role : Type u} {Move : Type v} {n : ℕ}
    (G : InfiniteGames.PriorityGame Role Move n)
    (σ : InfiniteGames.Profile Move) (h : List Move) :
    G.IsSubgamePerfect σ h ↔ h ∈ G.equilibriumRegion σ :=
  G.isSubgamePerfect_iff_equilibriumRegion σ h

theorem infinite_possible_winners {Role : Type u} {Move : Type v} {n : ℕ}
    (G : InfiniteGames.PriorityGame Role Move n) (h : List Move) :
    G.possibleWinners h = G.fixedpointPossibleWinners h :=
  G.possibleWinners_eq_fixedpointPossibleWinners h

theorem infinite_public_grafting {Role : Type u} (owner : Role)
    (G : InfiniteGames.PublicGrafting.Continuation.{u,v} Role)
    (H : InfiniteGames.PublicGrafting.Continuation.{u,w} Role) :
    InfiniteGames.PublicGrafting.possibleWinners owner G H =
      InfiniteGames.PublicGrafting.strictChoice owner G.possibleWinners H.possibleWinners :=
  InfiniteGames.PublicGrafting.possibleWinners_eq_strictChoice owner

theorem infinite_priority_grafting {Role : Type u} {Move Move' : Type v} {n m : ℕ}
    (G : InfiniteGames.PriorityGame Role Move n) (H : InfiniteGames.PriorityGame Role Move' m)
    (owner : Role) :
    InfiniteGames.PublicGrafting.possibleWinners owner G.asContinuation H.asContinuation =
      InfiniteGames.PublicGrafting.strictChoice owner (G.possibleWinners [])
        (H.possibleWinners []) :=
  G.graft_possibleWinners_eq_strictChoice H owner

theorem infinite_nonempty_choice {Role : Type u} (owner : Role) (S T : WinnerSet Role) :
    InfiniteGames.PublicGrafting.strictChoice owner S.val T.val =
      (WinnerSet.choice owner S T).val :=
  InfiniteGames.PublicGrafting.strictChoice_winnerSet owner S T

/-! ## Sealed rounds: distribution sets and the scalar fragment -/

open Rounds.Game in
theorem public_nonidempotence {Role : Type u} [Fintype Role] [DecidableEq Role]
    (a b c : Role) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    midpointLaw (PMF.pure a) (PMF.pure c) ∉ (Public.nonconvexTree a b c).value ∧
    midpointLaw (PMF.pure a) (PMF.pure c) ∈
      (publicChoice b (Public.nonconvexTree a b c) (Public.nonconvexTree a b c)).value :=
  Results.Games.public_nonidempotence a b c hab hac hbc

open Rounds.Game in
theorem constant_sum_value {Role : Type u} [Fintype Role] [DecidableEq Role]
    (a b : Role) (hab : a ≠ b) (G : Rounds.Game Role) (uses : G.UsesOnly a b) :
    ∃ x : ℝ, G.HasScalarValue a b x :=
  Results.Games.constant_sum_value a b hab G uses

open Rounds.Game in
theorem scalar_diagonal_values {Role : Type u} [Fintype Role] [DecidableEq Role]
    (a b : Role) (hab : a ≠ b) (G H : Rounds.Game Role) (x y : ℝ)
    (hx : G.HasScalarValue a b x) (hy : H.HasScalarValue a b y) :
    (diagonal a b G H).HasScalarValue a b (Scalar.parallel x y) :=
  Results.Games.diagonal_value a b hab G H x y hx hy

open Rounds.Game in
theorem reciprocal_values {Role : Type u} [Fintype Role] [DecidableEq Role]
    (a b : Role) (hab : a ≠ b) (n : ℕ) :
    (reciprocal a b n).HasScalarValue a b (1/((n:ℝ)+1)) :=
  Results.Games.reciprocal_values a b hab n

open Rounds.Game in
theorem scalar_contextual_equivalence {Role : Type u} [Fintype Role] [DecidableEq Role]
    (a b c : Role) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (G H : ScalarTerm) :
    (G.rate = H.rate ↔ SameContextualWinners (G.game a b) (H.game a b)) ∧
    (G.rate = H.rate ↔ ContextuallyEquivalent c (G.game a b) (H.game a b)) :=
  Results.Games.scalar_full_abstraction a b c hab hac hbc G H

/-! ## One-round comparison of quadratic projections -/

section
open Rounds.Game Rounds.Game.Comparison GameTheory.Languages.Bridges.FOSGToEFG
variable {R : Type v} {V W E F : Type u} {owner : Seat ↪ R} [Fintype V]

/-- Rational coefficients can be cleared without changing any projected point. -/
theorem rational_projection (Q : E → RationalQuadratic V) (a b : V) (labels : Outside owner ↪ V)
    (hb : ∀ r, labels r ≠ b) :
    (RationalQuadratic.presentation Q a b labels hb).presented =
      {x | ∃ z, (Slot.InCube z ∧ ∀ e, (Q e).eval z = 0) ∧ x = (z a, z b, fun r => z (labels r))} :=
  RationalQuadratic.presented Q a b labels hb

variable [Fintype R] [DecidableEq R] [DecidableEq V] [Fintype E] (P : Presentation owner V E)

/-- All laws of the compiled deterministic round, including the exceptional law. -/
theorem quadratic_round_laws (order : ExplicitOrder R) :
    P.game.sequentialValues order = P.image :=
  P.values order

/-- The challenge admits a positive row share exactly on feasible systems. -/
theorem quadratic_round_victory (order : ExplicitOrder R) :
    owner Seat.row ∈ possibleWinners (P.game.sequentialValues order) ↔
      ∃ z, Solution P.equations z :=
  P.possible order

variable [Fintype W] [DecidableEq W] [Fintype F] (D : Presentation owner W F)

/-- Padding permits presentations with different hidden variables, even for empty projections. -/
theorem quadratic_projection_implication (order : ExplicitOrder R) (o : R) :
    (∀ C : Context R, C.BooleanMenus →
      o ∈ possibleWinners ((C.fill (P.extend (Function.Embedding.inl (β := W))).game).sequentialValues order) →
      o ∈ possibleWinners ((C.fill (D.extend (Function.Embedding.inr (α := V))).game).sequentialValues order)) ↔
        P.presented ⊆ D.presented :=
  P.padded_implication D order o

/-- One observer with Boolean contexts detects equality of the projections. -/
theorem quadratic_projection_equivalence (order : ExplicitOrder R) (o : R) :
    (∀ C : Context R, C.BooleanMenus →
      (o ∈ possibleWinners ((C.fill (P.extend (Function.Embedding.inl (β := W))).game).sequentialValues order) ↔
       o ∈ possibleWinners ((C.fill (D.extend (Function.Embedding.inr (α := V))).game).sequentialValues order))) ↔
        P.presented = D.presented :=
  P.padded_equivalence D order o

end

/-! ## Changes of coordinates, transfers and a cubic curve -/

section
open Rounds.Geometry Rounds.Geometry.Shear

/-- Indifference applies two fractional linear maps separately. -/
theorem disclosed_reversible_step {a b : Step} {x y u v : ℝ} (ha : a.Up x) (hb : b.Down y) :
    Attains a b x y u v ↔ u = a.F x ∧ v = b.F y :=
  Shear.step ha hb

/-- Changing partners restores the first share and modifies the second. -/
theorem disclosed_six_steps (f s t b c d : Step) (x y : ℝ)
    (hf : f.Up x) (hs : s.Down (f.F x)) (ht : t.Down (f.F x))
    (hb : b.Down y) (hc : c.Down (1 - s.F (f.F x) - y))
    (hd : d.Down (y + s.F (f.F x) - t.F (f.F x))) :
    run f s t b c d (x,y) = (x,y + s.F (f.F x) - t.F (f.F x)) :=
  Shear.restore_six f s t b c d x y hf hs ht hb hc hd

/-- The increment has one prescribed pole. -/
theorem disclosed_shear_pole (b h x p s : ℝ) (scale : h ≠ 0) (dom : x ≠ b)
    (off : b ≠ p) (reg : x ≠ p) :
    let Δ := 3*h^2/(b-p)
    let z := (start b h).F x
    (finish b h Δ s).F z - (finish b h Δ 0).F z =
      s*(1-(b-p)/(3*h) + (b-p)^2/(3*h)/(x-p)) :=
  Shear.pole b h x p s scale dom off reg

end

section
open Rounds.Geometry Rounds.Geometry.Transfer

/-- Guard inequalities force agreement on one box and one distinguished probability. -/
theorem disclosed_transfer_guards {α β x y h μ L δ : ℝ}
    (a : 0 < α) (a' : α ≤ 1) (b : 0 < β) (b' : β ≤ 1)
    (rate : 0 < μ) (minL : μ ≤ L) (maxL : L ≤ 3*μ) (bonus : 0 < δ)
    (left : μ*(y-1/2) + (1-β)/β*δ ≤ h)
    (right : h ≤ μ*(x-1/2) - (1-α)/α*δ)
    (row : -L*y ≤ h) (col : h ≤ -L*x) :
    α = 1 ∧ β = 1 ∧ x = y ∧ h = μ*(x-1/2) ∧ h = -L*x ∧ 1/8 ≤ x ∧ x ≤ 1/4 :=
  Transfer.guards a a' b b' rate minL maxL bonus left right row col

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The row block and its balancing column test one bilinear equation. -/
theorem disclosed_block_balance (x : I → ℝ) (y : J → ℝ) (T : I → J → ℝ)
    {d : ℝ} (h : ℝ) (mass : ∑ i, x i = d) (pos : 0 < d) :
    (∃ w, Balances x y T d h w) ↔ form x y T = 0 :=
  Transfer.balance_iff x y T h mass pos

/-- One remaining row offsets the column imbalances. -/
theorem disclosed_remaining_row {B : Type*} [Fintype B] (x : B → I → ℝ) (y : J → ℝ)
    (T : B → I → J → ℝ) {r : ℝ} (h : ℝ) (mass : ∑ j, y j = r) (pos : 0 < r)
    (zero : ∀ b, form (x b) y (T b) = 0) :
    ∃ w : J → ℝ, (∀ j, (∑ b, ∑ i, x b i * T b i j) + r*w j = h) ∧
                  (∑ j, y j * w j) = h :=
  Transfer.remaining_row x y T h mass pos zero

end

section
open Rounds.Geometry Rounds.Geometry.Ternary Polynomial
variable {a b s t u v : ℝ}

/-- Under the ordering hypothesis the filtered three-by-three table requires equality. -/
theorem disclosed_ternary_test (ha : 3 < a) (hb : 3 < b) (hs : 3 < s) (ht : 3 < t)
    (order : a ≤ s → b ≤ t → a = s ∧ b = t) (cap : u+v ≤ 4) :
    Attains a b s t u v ↔ a = s ∧ b = t ∧ u = H a ∧ v = H b :=
  Ternary.test ha hb hs ht order cap

variable {p q m n : ℝ[X]}

/-- A rational parametrization of the cubic has constant first coordinate. -/
theorem disclosed_cubic_obstruction (cop : IsCoprime p q) (reduced : IsCoprime m n)
    (den : n ≠ 0) (curve : m^2 * (q * (p+2*q)) = n^2 * (p * (2*p+q))) :
    p.natDegree = 0 ∧ q.natDegree = 0 :=
  Cubic.obstruction cop reduced den curve

end

/-! ## Filtered games and independent occurrences -/

section
open Rounds.Game Rounds.Game.Filtering Rounds.Game.Filtering.Grid
open GameTheory.Languages.Bridges.FOSGToEFG
variable {R : Type u} [DecidableEq R] [Fintype R] {n : ℕ}
variable (order : ExplicitOrder R) {i j k : R} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)

/-- A list of rational laws on the same support needs only binary pairs and public decisions. -/
theorem disclosed_finite_face (K : 3 ≤ Fintype.card R) (S : Finset (R → ℚ)) (ne : S.Nonempty)
    (nonneg : ∀ q ∈ S, ∀ x, 0 ≤ q x) (total : ∀ q ∈ S, ∑ x, q x = 1)
    (common : ∀ p ∈ S, ∀ q ∈ S, ∀ x, 0 < p x → 0 < q x) :
    ∃ G : Rounds.Game R, PairGate.small G ∧
      ∀ w, w ∈ G.sequentialValues order ↔ ∃ q ∈ S, ∀ x, weights w x = (q x : ℝ) :=
  in_face order K S ne nonneg total common

/-- A single common positive coordinate suffices, with no restriction on the other supports. -/
theorem disclosed_finite_positive (K : 3 ≤ Fintype.card R) {S : Set (PMF R)} {r : R}
    (finite : S.Finite) (ne : S.Nonempty) (rat : ∀ p ∈ S, RationalLaw p)
    (positive : ∀ p ∈ S, 0 < weights p r) :
    ∃ G : Rounds.Game R, PairGate.small G ∧ G.sequentialValues order = S :=
  finite_common_positive order K finite ne rat positive

/-- A pair game has a rational law, chosen to be a vertex only when forced. -/
theorem disclosed_rational_witness (K : 2 ≤ Fintype.card R) {G : Rounds.Game R}
    (two : Vertices.TwoActive G) :
    ∃ p ∈ G.sequentialValues order, RationalLaw p ∧
      ∀ w, p = PMF.pure w → G.sequentialValues order = {PMF.pure w} :=
  Vertices.rational_witness order K two

/-- Both endpoints of an edge force that entire edge if no one else can win. -/
theorem disclosed_whole_edge {G : Rounds.Game R} {w z : R}
    (two : Vertices.TwoActive G) (wz : w ≠ z)
    (first : PMF.pure w ∈ G.sequentialValues order)
    (second : PMF.pure z ∈ G.sequentialValues order)
    (edge : G.sequentialValues order ⊆ Public.segment (PMF.pure w) (PMF.pure z)) :
    G.sequentialValues order = Public.segment (PMF.pure w) (PMF.pure z) :=
  Vertices.whole_edge order two wz first second edge

/-- If every law is a vertex, two active players per round force a unique law. -/
theorem disclosed_vertex_rigidity (K : 2 ≤ Fintype.card R) {G : Rounds.Game R}
    (two : Vertices.TwoActive G) (pure : Vertices.Pure (G.sequentialValues order)) :
    ∃ x, G.sequentialValues order = {PMF.pure x} :=
  Vertices.singleton order K two pure

/-- Two distinct certain winners force a line segment from at least one of them. -/
theorem disclosed_vertex_segment {G : Rounds.Game R} {w z : R}
    (two : Vertices.TwoActive G) (wz : w ≠ z)
    (first : PMF.pure w ∈ G.sequentialValues order)
    (second : PMF.pure z ∈ G.sequentialValues order) :
    Vertices.StartsSegment (G.sequentialValues order) (PMF.pure w) ∨
    Vertices.StartsSegment (G.sequentialValues order) (PMF.pure z) :=
  Vertices.segment order two wz first second

/-- In particular even a finite list of additional laws cannot accommodate two vertices. -/
theorem disclosed_finite_vertices {G : Rounds.Game R}
    (two : Vertices.TwoActive G) (finite : (G.sequentialValues order).Finite) :
    {w : R | PMF.pure w ∈ G.sequentialValues order}.Subsingleton :=
  Vertices.finite_vertices order two finite

/-- Two distinct rational laws can occur alone exactly when one is a nonvertex. -/
theorem disclosed_two_laws (K : 3 ≤ Fintype.card R) {p q : PMF R} (diff : p ≠ q)
    (hp : RationalLaw p) (hq : RationalLaw q) :
    (∃ G : Rounds.Game R, Vertices.TwoActive G ∧ G.sequentialValues order = {p,q}) ↔
      (∀ x, p ≠ PMF.pure x) ∨ (∀ x, q ≠ PMF.pure x) :=
  two_laws_iff order K diff hp hq

include ij ik jk

/-- All winner shares, including those of players who do not coordinate. -/
theorem disclosed_subset_sums (S : Finset (Sym R n)) (w : PMF R) :
    w ∈ (original order i j k S).sequentialValues order ↔
      ∃ T ⊆ S, weights w = formula i j k (law order i j) T :=
  (original_represents order ij ik jk S).formula_iff ik jk (positive order ij) w

/-- Filtering removes all mixed selections without disturbing any single ticket. -/
theorem disclosed_filtered_values (S : Finset (Sym R n)) :
    (family order i j k S).sequentialValues order =
      insert (fallback order i k n).law (law order i j '' (S : Set (Sym R n))) :=
  family_values order ij ik jk S

/-- A sufficiently accurate common reconstruction forces equal sets of grid points. -/
theorem disclosed_filtered_identification {ε : ℝ} {S T : Finset (Sym R n)} {B : Set (PMF R)}
    (fine : 2 * ε < 1 / (3 * (n : ℝ) + 4))
    (hs : Precision.Tracks ε ((family order i j k S).sequentialValues order) B)
    (ht : Precision.Tracks ε ((family order i j k T).sequentialValues order) B) : S = T :=
  tracks_unique order ij ik jk fine hs ht

/-- At most one selected ticket per occurrence suffices even off the equilibrium path. -/
theorem disclosed_witness_bound (C : Context R) (o : R) {S : Finset (Sym R n)}
    (h : yes order i j k C o S) :
    ∃ T ⊆ S, T.card ≤ occurrences C ∧ yes order i j k C o T :=
  yes_witness order ij ik jk C o h

/-- Deleting one ticket can change the answer for at most this many tickets. -/
theorem disclosed_deletions (C : Context R) (o : R) (S : Finset (Sym R n)) :
    (critical order i j k C o S).card ≤ occurrences C :=
  critical_card_le order ij ik jk C o S

end

open Rounds.Game Rounds.Game.Predicates GameTheory.Languages.Bridges.FOSGToEFG in
/-- An experiment asks a rational semialgebraic question about independently selected
laws. Each labelled occurrence can be supplied by a different game. -/
theorem disclosed_semialgebraic_test {R H : Type u} [Fintype R] [Fintype H]
    [DecidableEq R] [Nonempty H] {S : (H × R → ℝ) → Prop}
    (h : Predicates.Semialgebraic S) (K : 3 ≤ Fintype.card R) (o : R) :
    ∃ C : OneRoundContext R H, ∀ (G : H → Rounds.Game R) (order : ExplicitOrder R),
      o ∈ possibleWinners ((C.fill G).sequentialValues order) ↔
        ∃ q : H → PMF R, (∀ h, q h ∈ (G h).sequentialValues order) ∧ S (coordinates q) :=
  h.realize K o

open Rounds.Game Rounds.Game.Predicates GameTheory.Languages.Bridges.FOSGToEFG in
/-- Exact characterization via finite cube projections. No quantifier elimination is required. -/
theorem disclosed_projected_questions {R H : Type u} [Fintype R] [Fintype H] [DecidableEq R]
    [Nonempty H] (K : 3 ≤ Fintype.card R) (o : R) (F : (H → Rounds.Game R) → Prop) :
    (∃ C : Template R H, C.once ∧ ∀ (G : H → Rounds.Game R) (order : ExplicitOrder R),
      F G ↔ o ∈ possibleWinners ((C.fill G).sequentialValues order)) ↔
    ∃ S : (H × R → ℝ) → Prop, Projected S ∧ ∀ (G : H → Rounds.Game R) (order : ExplicitOrder R),
      F G ↔ ∃ q : H → PMF R, (∀ h, q h ∈ (G h).sequentialValues order) ∧ S (coordinates q) :=
  expressible_iff K o F

section LotterySize

open Rounds.Game Rounds.Game.PairGate Rounds.Game.Size
open GameTheory.Math.Probability GameTheory.Languages.Bridges.FOSGToEFG
variable {R : Type u} [Fintype R] [DecidableEq R] {i j w : R} {m a : ℕ}

/-- Short trees realize rational lotteries away from the vertices, with a reciprocal surcharge near a vertex. -/
theorem disclosed_rational_lottery (order : ExplicitOrder R) (K : 0 < Fintype.card R) :
    ∃ C : ℕ, ∀ (q h : ℕ) (p : R → ℝ) (w : R), 0 < q → q ≤ 4^h →
      (∀ x, OnGrid q (p x)) → (∀ i, 0 ≤ p i) → ∑ x, p x = 1 →
      (∀ i, p i ≤ p w) → p w < 1 →
      Forces order (C*(h+1) + 4*⌊1/(1-p w)⌋₊) p :=
  Rounds.Game.Size.Vertex.rational order K

/-- Exact number of pairs needed to force a share of n/(n+1). -/
theorem disclosed_vertex_cost (order : ExplicitOrder R) {i w : R} (iw : i ≠ w) (n : ℕ) :
    IsLeast {m : ℕ | ∃ G : Rounds.Game R, small G ∧ pairs G = m ∧
      ∀ p ∈ G.sequentialValues order, weights p w = 1-1/((n:ℝ)+1)} n :=
  Rounds.Game.Size.vertex_cost order iw n

/-- One point in a grid slice needs both the counting and the vertex costs. -/
theorem disclosed_grid_lower (order : ExplicitOrder R)
    (ij : i ≠ j) (iw : i ≠ w) (jw : j ≠ w) (pa : 0 < a) (le : 2*a ≤ m)
    (n : ℕ) (many :
      (Fintype.card R + Fintype.card R * Fintype.card R + 1)^(4*n+1) < a+1) :
    ∃ p : PMF R, (∀ x, OnGrid m (weights p x)) ∧ (∀ x, weights p x ≤ weights p w) ∧
      weights p w = 1-(a:ℝ)/m ∧ ∀ G : Rounds.Game R, small G → G.sequentialValues order = {p} →
        n < pairs G ∧ m ≤ a*(pairs G+1) :=
  Rounds.Game.Size.grid_lower order ij iw jw pa le n many

/-- Short one-use experiments for small-slack coordinate thresholds. -/
theorem disclosed_short_threshold (order : ExplicitOrder R) (K : 3 ≤ Fintype.card R) :
    ∃ C : ℕ, ∀ (q h : ℕ) (t : R → ℝ) (o : R), 0 < q → q ≤ 4^h →
      (∀ x, OnGrid q (t x)) → (∀ x, 0 ≤ t x) → ∑ x, t x ≤ 1 →
      (∃ x, 2*(1-∑ y, t y) < t x) → Tests order o t (C*(h+1)) :=
  Rounds.Game.Size.short_threshold order K

/-- A rational law can be tested with logarithmic cost, even near a vertex. -/
theorem disclosed_short_membership (order : ExplicitOrder R) (K : 3 ≤ Fintype.card R) :
    ∃ C : ℕ, ∀ (q h : ℕ) (p : PMF R) (o : R), 0 < q → q ≤ 4^h →
      (∀ x, OnGrid q (weights p x)) →
      ∃ E : Rounds.Game R → Rounds.Game R, Experiment E ∧ (∀ x, nodes (E (.leaf x)) ≤ C*(h+1)) ∧
        ∀ G, o ∈ possibleWinners ((E G).sequentialValues order) ↔ p ∈ G.sequentialValues order :=
  Rounds.Game.Size.short_membership order K

/-- Reconstruction by short one-use experiments, with equal-slack estimates. -/
theorem disclosed_reconstruct (order : ExplicitOrder R) (K : 3 ≤ Fintype.card R) :
    ∃ C : ℕ, ∀ (n D h : ℕ) (o : R), n + Fintype.card R = D+1 →
      2*(Fintype.card R-1)*Fintype.card R < n → D ≤ 4^h →
      ∃ (E : Sym R n → Rounds.Game R → Rounds.Game R) (q : Sym R n → PMF R),
        (∀ s, Experiment (E s)) ∧
        (∀ s x, nodes (E s (.leaf x)) ≤ C*(h+1)) ∧
        (∀ s i, weights (q s) i =
          Allocation.floor s D i + slack (Allocation.floor s D) / Fintype.card R) ∧
        ∀ G : Rounds.Game R, Precision.Tracks (Allocation.error (Fintype.card R) D)
          (G.sequentialValues order) (q '' {s | Precision.yes order o (E s) G}) :=
  Rounds.Game.Size.reconstruct order K

/-- A common denominator bound for any forced law. -/
theorem disclosed_forced_denominator (order : ExplicitOrder R) {G : Rounds.Game R} {p : PMF R} (hg : small G)
    (unique : G.sequentialValues order = {p}) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^(digitBound R (pairs G)) ∧ ∀ i, OnGrid d (weights p i) :=
  Rounds.Game.Size.forced_denominator order hg unique

/-- Consecutive Fibonacci numbers give linearly many bits using two players. -/
theorem disclosed_two_digit_lower (ij : i ≠ j) (n : ℕ) :
    ∃ G : Rounds.Game R, ∃ p, small G ∧ pairs G = n ∧ nodes G = 4*n+1 ∧
      (∀ order : ExplicitOrder R, G.sequentialValues order = {p}) ∧
      Lowest (weights p i) (Nat.fib (n+2)) ∧ 2^(n/2) ≤ Nat.fib (n+2) :=
  Rounds.Game.Size.two_digit_lower ij n

/-- The exact maximum reduced denominator with two players. -/
theorem disclosed_two_digit_exact (order : ExplicitOrder R) (card : Fintype.card R ≤ 2)
    {i j : R} (ij : i ≠ j) (n : ℕ) :
    IsGreatest {d : ℕ | ∃ G : Rounds.Game R, ∃ p, small G ∧ pairs G ≤ n ∧
      G.sequentialValues order = {p} ∧ Lowest (weights p i) d} (Nat.fib (n+2)) :=
  Rounds.Game.Size.two_digit_exact order card ij n

/-- Three players suffice for a Fibonacci number of bits. -/
theorem disclosed_three_digit_lower (ij : i ≠ j) (iw : i ≠ w) (jw : j ≠ w) (n : ℕ) (np : 0 < n) :
    ∃ G : Rounds.Game R, ∃ p D, small G ∧ pairs G = n ∧ nodes G = 4*n+1 ∧
      (∀ order : ExplicitOrder R, G.sequentialValues order = {p}) ∧
      Lowest (weights p i) D ∧ 2^Nat.fib n ≤ D ∧
      (2 ≤ n → 1/9 ≤ weights p i ∧ 1/9 ≤ weights p j ∧ 1/9 ≤ weights p w) ∧
      ∀ k, k ≠ i → k ≠ j → k ≠ w → weights p k = 0 :=
  Rounds.Game.Size.three_digit_lower ij iw jw n np

/-- Matching exponential rate for at most three players. -/
theorem disclosed_three_forced_denominator (order : ExplicitOrder R) {G : Rounds.Game R} {p : PMF R}
    (card : Fintype.card R ≤ 3) (hg : small G) (unique : G.sequentialValues order = {p}) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^(Nat.fib (pairs G+4)-3) ∧ ∀ i, OnGrid d (weights p i) :=
  Rounds.Game.Size.three_forced_denominator order card hg unique

/-- Four players can double the number of bits per simultaneous pair, up to a fixed shift. -/
theorem disclosed_four_digit_lower {i j k l : R}
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ∃ C : ℕ, ∀ n : ℕ, ∃ G : Rounds.Game R, ∃ p, small G ∧
      pairs G = C+n ∧ nodes G = 4*(C+n)+1 ∧
      (∀ order : ExplicitOrder R, G.sequentialValues order = {p}) ∧
      (∀ x, x = i ∨ x = j ∨ x = k ∨ x = l → 1/100 ≤ weights p x) ∧
      ∃ x, (x = i ∨ x = j ∨ x = k ∨ x = l) ∧
        ∃ d, Lowest (weights p x) d ∧ 2^(2^n) ≤ d :=
  Rounds.Game.Size.four_digit_lower ij ik il jk jl kl

end LotterySize

end KFOL.Report

#audit_namespace KFOL.Report
