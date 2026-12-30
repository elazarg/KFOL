module

public import KFOL.Rounds.Comparison.Residues
public import KFOL.Rounds.Comparison.Signed

/-! # Fixed-denominator lotteries

An integer grid suffices to produce the prize lists for residue compilation.
The only additional condition is that a passive player's positive chance of
winning a pure cell must be one.
-/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.Comparison
open GameTheory.Math.Probability
open GameTheory.Languages.Bridges.FOSGToEFG

universe u v w
variable {I : Type u} {R : Type v} {A : I → Type w} {m : ℕ}

def Grid (m : ℕ) (x : ℝ) : Prop := ∃ z : ℤ, x * m = z

namespace Grid

theorem zero (m : ℕ) : Grid m 0 := ⟨0,by simp⟩
theorem one (m : ℕ) : Grid m 1 := ⟨m,by simp⟩

theorem add {x y : ℝ} (hx : Grid m x) (hy : Grid m y) : Grid m (x + y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a+b, by rw [add_mul, ha, hb, Int.cast_add]⟩

theorem sub {x y : ℝ} (hx : Grid m x) (hy : Grid m y) : Grid m (x - y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a-b, by rw [sub_mul, ha, hb, Int.cast_sub]⟩

theorem count {x : ℝ} (h : Grid m x) (hx : 0 ≤ x) : ∃ n : ℕ, x * m = n := by
  obtain ⟨z,hz⟩ := h
  have hn : 0 ≤ (z : ℝ) := hz ▸ mul_nonneg hx (Nat.cast_nonneg _)
  have h' : 0 ≤ z := by exact_mod_cast hn
  exact ⟨z.toNat, by rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg h']⟩

end Grid

structure Ticket (owner : I ↪ R) (m : ℕ) (q : PMF R) : Prop where
  grid : ∀ r, Grid m (weights q r)
  passive : ∀ r, r ∉ Set.range owner → r ∈ q.support → q = PMF.pure r

variable {owner : I ↪ R}

theorem Ticket.pure (owner : I ↪ R) (m : ℕ) (r : R) : Ticket owner m (PMF.pure r) := by
  classical
  constructor
  · intro s
    by_cases h : s = r
    · subst s
      simpa only [weights, PMF.pure_apply, ite_true, ENNReal.toReal_one] using Grid.one m
    · simpa [weights, PMF.pure_apply, h, Ne.symm h] using Grid.zero m
  · simp

variable [NeZero m] [Fintype R]

theorem Ticket.list {q : PMF R} (hq : Ticket owner m q) :
    ∃ f : Fin m → R, (uniformLaw (Fin m)).map f = q := by
  classical
  choose n hn using fun r => (hq.grid r).count ENNReal.toReal_nonneg
  have total : (∑ r, n r) = m := by
    have hs : (∑ r, weights q r) = 1 :=
      (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights q)).2
    have he : (∑ r, (n r : ℝ)) = m := by simp only [← hn, ← Finset.sum_mul, hs, one_mul]
    exact_mod_cast he
  have hc : Fintype.card ((r : R) × Fin (n r)) = m := by
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin] using total
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => (e i).1, weights_injective ?_⟩
  funext r
  let δ : R → ℝ := fun x => if x = r then 1 else 0
  have hi (p : PMF R) : weights p r = expect p δ := by simp [weights, δ, expect_eq_sum]
  rw [hi, expect_map, expect_uniformFin, div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne m) : (m : ℝ) ≠ 0), hn]
  exact (e.sum_comp (fun x => δ x.1)).trans (by
    rw [Fintype.sum_sigma]
    simp [δ])

theorem prize_list (p : ((i : I) → A i) → PMF R) (h : ∀ x, Ticket owner m (p x)) :
    ∃ f : ((i : I) → A i) → Fin m → R, prize f = p ∧ PassiveFixed f owner := by
  choose f hf using fun x => (h x).list
  have mem (x) (a : Fin m) : f x a ∈ (p x).support := by
    rw [← hf, PMF.mem_support_map_iff]
    exact ⟨a,by simp [PMF.mem_support_iff, uniformLaw_apply],rfl⟩
  refine ⟨f,funext hf,?_⟩
  intro r hr x a b he
  have ha := mem x a
  rw [he] at ha
  have hb := mem x b
  simpa only [(h x).passive r hr ha, PMF.support_pure, Set.mem_singleton_iff] using hb

variable [Fintype I] [DecidableEq I] [Nontrivial I] [DecidableEq R]
variable [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- Any such lottery stage has an exact deterministic realization in one round. -/
theorem realize (p : ((i : I) → A i) → PMF R) (h : ∀ x, Ticket owner m (p x)) :
    ∃ f : ((i : I) → A i) → Fin m → R, ∀ order : ExplicitOrder R,
      (oneRound owner (select f)).sequentialValues order = laws owner p := by
  obtain ⟨f,rfl,hf⟩ := prize_list p h
  exact ⟨f,compiled_values f owner hf⟩

variable {X Y T : Type w} [Fintype X] [Fintype Y] [Fintype T]
variable [Nonempty X] [Nonempty Y] [Nonempty T]
variable {cast : Seat ↪ R} {p : Table X Y T R}
variable {a : Y → ℝ} {b : X → ℝ} {F : T → X → Y → ℝ} {c : ℝ} {bad : PMF R}

/-- Signed tests with integer-grid prizes compile without another active player. -/
theorem Signed.realize (S : Signed cast p a b F c bad)
    (h : ∀ x y t, Ticket cast m (p x y t)) :
    ∃ f : Triple X (Column Y) (Audit T) → Fin m → R, ∀ order : ExplicitOrder R,
      (oneRound cast (select f)).sequentialValues order =
        insert bad {q | ∃ μ ν, Feasible b F c μ ν ∧ q = reading p μ ν} := by
  rw [← S.laws_eq]
  exact Comparison.realize (stage p) (fun x => h (x Seat.row) (x Seat.col) (x Seat.judge))

end KFOL.Rounds.Game.Comparison
