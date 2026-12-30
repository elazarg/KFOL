module

import all KFOL.Algebra
import all KFOL.Core.AtomicBasis.Basis
import all KFOL.Definitions.Reductions
import all KFOL.Reductions.RawPairs
import all KFOL.Reductions.Colouring
import all KFOL.Algorithms.GuardWords
import all KFOL.Algorithms.SupportIndex
import all KFOL.Algorithms.ResetEquation
import all KFOL.Algorithms.FullTermCode
import all KFOL.Reductions.RawSubsignature
import all KFOL.Reductions.Circuits
import all KFOL.Owner.ObservationCompilation
import all KFOL.Reset.Realizability.Records
import all KFOL.Reset.Minimum
import all KFOL.Reductions.Circuits.LargeTables.Succinctness
import all KFOL.Algebra.ChoiceSupport
import all KFOL.Definitions.PaperAlgebra
import all KFOL.Query.Compilation
import all KFOL.Query.Relations
import all KFOL.Query.ZeroExtension
import all KFOL.Algebra.FullBasis.NonfiniteBasis
import all KFOL.Owner.FourVariableObstruction
import all KFOL.Owner.Basis.Exchange
import all KFOL.Owner.Basis.Minimum
import all KFOL.Owner.Basis.Nine
import all KFOL.Owner.Basis.NineLaws
import all KFOL.Owner.Basis.Seven
import all KFOL.Owner.Basis.Ten
import all KFOL.Owner.Basis.TenLaws
import all KFOL.Owner.Basis.Two
import all KFOL.Owner.Basis.TwoLaws
import all KFOL.Owner.Several.Actions
import all KFOL.Owner.Several.Bare
import all KFOL.Owner.Several.BareBasis
import all KFOL.Owner.Several.BareCount
import all KFOL.Owner.Several.Basis
import all KFOL.Owner.Several.Count
import all KFOL.Owner.Several.Cut
import all KFOL.Owner.Several.Five
import all KFOL.Owner.Several.Labels
import all KFOL.Owner.Several.Local
import all KFOL.Owner.Several.Lower
import all KFOL.Owner.Several.Marked
import all KFOL.Owner.Several.Maximal
import all KFOL.Owner.Several.Model
import all KFOL.Owner.Several.Neutral
import all KFOL.Owner.Several.Observer
import all KFOL.Owner.Several.Omitted
import all KFOL.Owner.Several.Picture
import all KFOL.Owner.Several.Separation
import all KFOL.Owner.Several.Tokens
import all KFOL.Owner.Several.Transfer
import all KFOL.Owner.Several.Tree
import all KFOL.Owner.Several.Witness
import all KFOL.Equational.FiniteTables
import all KFOL.Equational.Rooted.Basic
import all KFOL.Equational.Rooted.Chain
import all KFOL.Equational.Rooted.Combined
import all KFOL.Equational.Rooted.Diagonals
import all KFOL.Equational.Rooted.Factors
import all KFOL.Equational.Rooted.Lower
import all KFOL.Equational.Rooted.Single
import all KFOL.Equational.Rooted.Upper
import all KFOL.Algebra.AtomicDecision
import all KFOL.Algebra.CoalitionMapsImages
import all KFOL.AtomicLogic.Unsorted
import all KFOL.Representation.WinnerEquivalences
import all KFOL.Representation.OperatorMorphisms
import all KFOL.Representation.Recovery
import all KFOL.Core.ProfileBudgets.Profiles
import all KFOL.Core.BichainSwitch
import all KFOL.Core.BichainCubeCuts
import all KFOL.Core.BichainQuantified
import all KFOL.Core.BichainRecognition
import all KFOL.Core.QuantifiedRecognition
import all KFOL.Definitions.QuantifiedRecognition
import all KFOL.Definitions.CoreLosses
import all KFOL.Core.SourceLosses
import all KFOL.Core.RowLosses
import all KFOL.Core.CompletionDepthChain
import all KFOL.Core.CompletionSuspension
import all KFOL.Core.AddressedGuards
import all KFOL.Core.AlternatingReachability
import all KFOL.Core.ProfileSourceFiber
import all KFOL.Core.SingleSourceCompletion
import all KFOL.Core.PassiveProfileBounds
import all KFOL.Core.AcyclicSourceQueries
import all KFOL.Core.MonochromaticLosses
import all KFOL.Core.MonochromeLossLift
import all KFOL.Core.BlockerCovers
import all KFOL.Core.CompulsoryPruning
import all KFOL.Core.PruningContextRows
import all KFOL.Core.PruningContextProduct
import all KFOL.Core.PruningModules
import all KFOL.Core.PruningExclusion
import all KFOL.Core.SupportModules
import all KFOL.Core.GraphPruning
import all KFOL.Core.BipartitePruning
import all KFOL.Core.IncidencePruning
import all KFOL.Core.EdgeSupportPruning
import all KFOL.Core.NonrectangularPruning
import all KFOL.Core.RainbowWinnerLift
import all KFOL.Core.MonochromaticHeadCuts
import all KFOL.Core.CodedPostingObstruction
import all KFOL.Core.MonochromaticCutObstruction
import all KFOL.Core.SinglePostingObstruction
import all KFOL.Core.PurePostingPaths
import all KFOL.Core.ProfileCutObstruction
import all KFOL.Core.AnchoredPostingObstruction
import all KFOL.Core.SourceReciprocity
import all KFOL.Core.FacetPosting
import all KFOL.Core.ProfilePruning
import all KFOL.Core.SquareSourceObstruction
import all KFOL.Core.OfferLattice
import all KFOL.Core.DecreasingPaths
import all KFOL.Core.TransversalContexts
import all KFOL.Core.LayerInterpolation
import all KFOL.Core.GuardConsensus
import all KFOL.Core.OwnerFoldClosure
import all KFOL.Core.SpineThinning
import all KFOL.Core.RightPhaseClosure
import all KFOL.Core.IntervalMinorant
meta import Lean.Elab.Command

/-! # Independent algebra and representation import boundary

Build this module separately from Paper and the machine proofs. Inspect the
compiled transitive module list, so an indirect library dependency cannot
silently couple pure semantics to game or machine definitions.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let forbidden := #[`GameTheory, `GameTheoryComplexity, `FixedPointTheorems,
    `Complexitylib, `Complexity, `Cslib, `KFOL.Strategic, `KFOL.Rounds,
    `KFOL.Definitions.Strategic, `KFOL.Definitions.Rounds, `KFOL.Complexity]
  for moduleName in env.header.moduleNames do
    for forbiddenRoot in forbidden do
      if forbiddenRoot.isPrefixOf moduleName then
        throwError "Algebra audit: forbidden transitive import {moduleName}"
