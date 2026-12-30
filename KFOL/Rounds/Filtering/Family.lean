module

public import KFOL.Rounds.Filtering.Stage

/-! # Exact equilibrium sets for finite families of tickets

Each law obtained from the constructed game corresponds to a subset of the
selected tickets. Conversely every subset occurs. The proof works for
arbitrary positive diagonal laws and any number of passive players.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering

open GameTheory.Math.Probability PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

universe u v
variable {R : Type u} {I : Type v}
variable {i j k : R} {p : I → PMF R} {S : Finset I} {A : Set (PMF R)}

/-- The coordinates of the law associated with one subset. -/
def vector (i j k : R) (p : I → PMF R) (T : Finset I) : R → ℝ :=
  ∑ t ∈ T, transform i j k (p t)

/-- An exact description allowing two subsets to yield the same law. -/
structure Represents (i j k : R) (p : I → PMF R) (S : Finset I) (A : Set (PMF R)) : Prop where
  sound : ∀ w ∈ A, Eligible i j k w ∧ ∃ T ⊆ S, transform i j k w = vector i j k p T
  complete : ∀ T ⊆ S, ∃ w ∈ A, transform i j k w = vector i j k p T

namespace Represents

variable (spec : Represents i j k p S A)
include spec

theorem mem_iff (ik : i ≠ k) (jk : j ≠ k) (w : PMF R) :
    w ∈ A ↔ Eligible i j k w ∧ ∃ T ⊆ S, transform i j k w = vector i j k p T := by
  refine ⟨spec.sound w, ?_⟩
  rintro ⟨hw,T,hT,eq⟩
  obtain ⟨q,hq,eq'⟩ := spec.complete T hT
  exact (transform_injective ik jk hw (spec.sound q hq).1 (eq.trans eq'.symm)).symm ▸ hq

theorem mismatch (ik : i ≠ k) (jk : j ≠ k) : PMF.pure k ∈ A := by
  exact (spec.mem_iff ik jk _).mpr ⟨.inl rfl, ∅, Finset.empty_subset _, by simp [vector]⟩

theorem ticket (ik : i ≠ k) (jk : j ≠ k) {t : I} (ht : t ∈ S)
    (h : Positive i j (p t)) : p t ∈ A := by
  exact (spec.mem_iff ik jk _).mpr
    ⟨.inr h, {t}, Finset.singleton_subset_iff.mpr ht, by simp [vector]⟩

theorem mono (ik : i ≠ k) (jk : j ≠ k) {S' : Finset I} {B : Set (PMF R)}
    (other : Represents i j k p S' B) (ss : S ⊆ S') : A ⊆ B := by
  intro w hw
  obtain ⟨ok,T,hT,eq⟩ := spec.sound w hw
  exact (other.mem_iff ik jk w).mpr ⟨ok,T,Finset.Subset.trans hT ss,eq⟩

end Represents

variable [DecidableEq R]

/-- The old game is played on 00 and one new ticket on 11. -/
def game (i j k : R) (tickets : I → Game R) : List I → Game R
  | [] => .leaf k
  | t :: ts => gate i j (game i j k tickets ts) (.leaf k) (.leaf k) (tickets t)

theorem game_small {tickets : I → Game R} (smallT : ∀ t, small (tickets t)) (ts : List I) :
    small (game i j k tickets ts) := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact small_gate i j ih trivial trivial (smallT t)

variable [Fintype R] (order : ExplicitOrder R)

private theorem step [DecidableEq I] (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {G H : Game R} {a : I} (new : a ∉ S) (pos : Positive i j (p a))
    (spec : Represents i j k p S (G.sequentialValues order))
    (ticket : H.sequentialValues order = {p a}) :
    Represents i j k p (insert a S)
      ((gate i j G (.leaf k) (.leaf k) H).sequentialValues order) := by
  have stage (w : PMF R) :
      w ∈ (gate i j G (.leaf k) (.leaf k) H).sequentialValues order ↔
      ∃ q ∈ G.sequentialValues order, Outcome ij k q (p a) w :=
    gate_values i j ij G (.leaf k) (.leaf k) H order _ _ _
      (sequentialValues_leaf k order) (sequentialValues_leaf k order) ticket w
  constructor
  · intro w hw
    obtain ⟨q,hq,he⟩ := (stage w).mp hw
    obtain ⟨ok,T,hT,eq⟩ := spec.sound q hq
    rcases alternatives ik jk ok pos he with rfl | rfl | ⟨posW,sum⟩
    · exact ⟨ok,T,Finset.Subset.trans hT (Finset.subset_insert _ _),eq⟩
    · exact ⟨.inr pos,{a},Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),
        by simp [vector]⟩
    · have fresh : a ∉ T := fun ht => new (hT ht)
      refine ⟨.inr posW,insert a T,Finset.insert_subset_insert a hT,?_⟩
      rw [sum,eq,vector,vector,Finset.sum_insert fresh,add_comm]
  · intro T hT
    by_cases ha : a ∈ T
    · have sub : T.erase a ⊆ S := by
        intro x hx
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hx
        exact (Finset.mem_insert.mp (hT mem)).resolve_left ne
      obtain ⟨q,hq,eq⟩ := spec.complete _ sub
      obtain ⟨w,he,_,sum⟩ := combine ij ik jk (spec.sound q hq).1 pos
      refine ⟨w,(stage w).mpr ⟨q,hq,he⟩,?_⟩
      rw [sum,eq,vector,vector,add_comm,Finset.add_sum_erase T (fun t => transform i j k (p t)) ha]
    · have sub : T ⊆ S := by
        intro x hx
        exact (Finset.mem_insert.mp (hT hx)).resolve_left (fun e => ha (e ▸ hx))
      obtain ⟨w,hw,eq⟩ := spec.complete T sub
      exact ⟨w,(stage w).mpr ⟨w,hw,first ij ik jk _ _⟩,eq⟩

/-- Exact for every distinct ordering of the tickets. -/
theorem represents [DecidableEq I] (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {tickets : I → Game R} (lottery : ∀ t, (tickets t).sequentialValues order = {p t})
    (pos : ∀ t, Positive i j (p t)) {ts : List I} (distinct : ts.Nodup) :
    Represents i j k p ts.toFinset ((game i j k tickets ts).sequentialValues order) := by
  induction ts with
  | nil =>
    rw [game,sequentialValues_leaf,List.toFinset_nil]
    constructor
    · rintro w rfl
      exact ⟨.inl rfl, ∅, Finset.empty_subset _, by simp [vector]⟩
    · intro T ht
      have te : T = ∅ := Finset.Subset.antisymm ht (Finset.empty_subset _)
      exact ⟨PMF.pure k,rfl,by simp [te,vector]⟩
  | cons a ts ih =>
    obtain ⟨new,nd⟩ := List.nodup_cons.mp distinct
    rw [game,List.toFinset_cons]
    exact step order ij ik jk (by simpa using new) (pos a) (ih nd) (lottery a)

/-- An exact version of the coordination construction on a finite set. -/
theorem encode (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (tickets : ∀ t, ∃ H : Game R, small H ∧ H.sequentialValues order = {p t})
    (pos : ∀ t, Positive i j (p t)) (S : Finset I) :
    ∃ G : Game R, small G ∧ Represents i j k p S (G.sequentialValues order) := by
  classical
  choose H smallH law using tickets
  refine ⟨game i j k H S.toList,game_small smallH _,?_⟩
  simpa using represents order ij ik jk law pos S.nodup_toList

end KFOL.Rounds.Game.Filtering
