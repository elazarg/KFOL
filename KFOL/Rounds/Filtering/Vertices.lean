module

public import KFOL.Rounds.Filtering.Lines
public import KFOL.Rounds.PairLotteries

/-! # Vertex-only equilibrium sets with at most two active players per round

The players and menu sizes can change from one round to another. If every
equilibrium law is a certain victory, all equilibria have the same winner.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering.Vertices
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} {s : R → ℕ} {i j : R}

/-- At every round, at most two players have more than one action. -/
def TwoActive : Game R → Prop
  | .leaf _ => True
  | .round sizes next => (∃ a b, ∀ x, x ≠ a → x ≠ b → sizes x = 0) ∧
      ∀ c, TwoActive (next c)

theorem of_small {G : Game R} (h : PairGate.small G) : TwoActive G := by
  induction G with
  | leaf => trivial
  | round _ _ ih => exact ⟨h.2.1,fun c => ih c (h.2.2 c)⟩

/-- Every member of this law set is a vertex of the simplex. -/
def Pure (A : Set (PMF R)) : Prop := ∀ q ∈ A, ∃ w, q = PMF.pure w

variable [DecidableEq R] [Fintype R]
variable {p q : Cell s → PMF R} {μ ν : Plan s}
variable {A : Cell s → Set (PMF R)}

/-- A table with only vertex outcomes has a collection of cells
whose common winner remains certain under arbitrary changes elsewhere. -/
theorem pinned (pair : Pair s i j) (only : Only p) :
    ∃ D : Set (Cell s), ∃ w, (∀ c ∈ D, p c = PMF.pure w) ∧
      ∀ q : Cell s → PMF R, (∀ c ∈ D, q c = p c) → ∀ ν, Best q ν → play q ν = PMF.pure w := by
  rcases classify pair only with ⟨a,ha⟩ | ⟨b,hb⟩ | ⟨w,hw⟩
  · refine ⟨{c | c i = a},i,ha,fun q agree ν best => ?_⟩
    have win : Wins q i := ⟨a,fun c eq => (agree c eq).trans (ha c eq)⟩
    exact win.law best
  · refine ⟨{c | c j = b},j,hb,fun q agree ν best => ?_⟩
    have win : Wins q j := ⟨b,fun c eq => (agree c eq).trans (hb c eq)⟩
    exact win.law best
  · refine ⟨Set.univ,w,fun c _ => hw c,fun q agree ν _ => ?_⟩
    exact supported_pure (fun c _ => (agree c trivial).trans (hw c))

private theorem same_table (pair : Pair s i j) (only : Only p)
    (left : Best p μ) (right : Best p ν) : play p μ = play p ν := by
  obtain ⟨_,_,_,stable⟩ := pinned pair only
  exact (stable p (fun _ _ => rfl) μ left).trans (stable p (fun _ _ => rfl) ν right).symm

/-- If a single cell could change the answer, every legal choice at that
cell would itself have to be a certain win. -/
private theorem change (pair : Pair s i j)
    (only : ∀ f, (∀ c, f c ∈ A c) → Only f)
    (unique : ∀ c, Pure (A c) → (A c).Subsingleton)
    (hp : ∀ c, p c ∈ A c) (hq : ∀ c, q c ∈ A c)
    (left : Best p μ) (right : Best q ν)
    (a : Cell s) (same : ∀ c, c ≠ a → p c = q c) : play p μ = play q ν := by
  classical
  by_contra diff
  have pure : Pure (A a) := by
    intro r hr
    let f := Function.update p a r
    have hf (c) : f c ∈ A c := by
      by_cases e : c = a
      · subst c; simpa [f] using hr
      simpa [f,e] using hp c
    obtain ⟨D,w,hd,stable⟩ := pinned pair (only f hf)
    by_cases inside : a ∈ D
    · exact ⟨w,by simpa [f] using hd a inside⟩
    have ne (c) (hc : c ∈ D) : c ≠ a := fun e => inside (e ▸ hc)
    have eq (c) (hc : c ∈ D) : p c = f c := (Function.update_of_ne (ne c hc) _ _).symm
    have eq' (c) (hc : c ∈ D) : q c = f c := (same c (ne c hc)).symm.trans (eq c hc)
    exact False.elim (diff ((stable p eq μ left).trans (stable q eq' ν right).symm))
  have equal : p = q := by
    funext c
    by_cases e : c = a
    · subst c; exact unique a pure (hp a) (hq a)
    exact same c e
  subst q
  exact diff (same_table pair (only p hp) left right)

private theorem compare (pair : Pair s i j)
    (only : ∀ f, (∀ c, f c ∈ A c) → Only f)
    (unique : ∀ c, Pure (A c) → (A c).Subsingleton)
    (hp : ∀ c, p c ∈ A c) (hq : ∀ c, q c ∈ A c)
    (left : Best p μ) (right : Best q ν)
    (S : Finset (Cell s)) (same : ∀ c ∉ S, p c = q c) : play p μ = play q ν := by
  classical
  induction S using Finset.induction_on generalizing p μ with
  | empty =>
    have equal : p = q := funext fun c => same c (Finset.notMem_empty _)
    subst q
    exact same_table pair (only p hp) left right
  | insert a S _ ih =>
    let f := Function.update p a (q a)
    have hf (c) : f c ∈ A c := by
      by_cases e : c = a
      · subst c; simpa [f] using hq a
      simpa [f,e] using hp c
    obtain ⟨σ,reg⟩ := regular_exists f
    refine (change pair only unique hp hf left reg.best a
      (fun _ ne => (Function.update_of_ne ne _ _).symm)).trans (ih hf reg.best ?_)
    intro c hc
    by_cases e : c = a
    · subst c; simp [f]
    rw [show f c = p c from Function.update_of_ne e _ _]
    exact same c (by simp [e,hc])

theorem round_unique (pair : Pair s i j)
    (unique : ∀ c, Pure (A c) → (A c).Subsingleton)
    (pure : Pure (roundOperator s A)) : (roundOperator s A).Subsingleton := by
  have only (f : Cell s → PMF R) (hf : ∀ c, f c ∈ A c) : Only f := by
    intro μ hμ
    exact pure _ ⟨f,hf,μ,(best_iff _ _).mpr hμ,rfl⟩
  rintro _ ⟨p,hp,μ,hn,rfl⟩ _ ⟨q,hq,ν,hm,rfl⟩
  change play p μ = play q ν
  let _ : Fintype (Cell s) := inferInstanceAs (Fintype ((x : R) → Fin (s x + 1)))
  exact compare (μ := μ) (ν := ν) pair only unique hp hq ((best_iff p μ).mp hn)
    ((best_iff q ν).mp hm) Finset.univ (fun c h => (h (Finset.mem_univ c)).elim)

variable (order : ExplicitOrder R)

/-- The active players may differ from round to round, and the menus have
no size bound. -/
theorem unique (K : 2 ≤ Fintype.card R) {G : Game R} (two : TwoActive G)
    (pure : Pure (G.sequentialValues order)) : (G.sequentialValues order).Subsingleton := by
  induction G with
  | leaf w => rw [sequentialValues_leaf]; exact Set.subsingleton_singleton
  | round sizes next ih =>
    obtain ⟨⟨a,b,rest⟩,sub⟩ := two
    have pair : ∃ x y, Pair sizes x y := by
      by_cases ne : a = b
      · subst b
        obtain ⟨y,hy⟩ := Fintype.exists_ne_of_one_lt_card K a
        exact ⟨a,y,hy.symm,fun x h _ => rest x h h⟩
      exact ⟨a,b,ne,rest⟩
    obtain ⟨x,y,hxy⟩ := pair
    rw [sequentialValues_round] at pure ⊢
    exact round_unique hxy (fun c => ih c (sub c)) pure

/-- If every equilibrium law is a vertex, one player wins for sure at
every equilibrium. -/
theorem singleton (K : 2 ≤ Fintype.card R) {G : Game R} (two : TwoActive G)
    (pure : Pure (G.sequentialValues order)) :
    ∃ x, G.sequentialValues order = {PMF.pure x} := by
  obtain ⟨p,hp⟩ := G.sequentialValues_nonempty order
  obtain ⟨x,rfl⟩ := pure p hp
  exact ⟨x,Set.Subset.antisymm (fun _ h => unique order K two pure h hp)
    (Set.singleton_subset_iff.mpr hp)⟩

/-- Even two distinct vertices cannot be the entire outcome set. -/
theorem no_two_vertices (ij : i ≠ j) {G : Game R} (two : TwoActive G) :
    G.sequentialValues order ≠ {PMF.pure i,PMF.pure j} := by
  intro eq
  have K : 2 ≤ Fintype.card R := Fintype.one_lt_card_iff.mpr ⟨i,j,ij⟩
  have pure : Pure (G.sequentialValues order) := by
    rw [eq]
    rintro _ (rfl|rfl)
    · exact ⟨i,rfl⟩
    · exact ⟨j,rfl⟩
  have sub := unique order K two pure
  rw [eq] at sub
  have same : PMF.pure i = PMF.pure j := sub (.inl rfl) (.inr rfl)
  have h := congrArg (fun p : PMF R => p i) same
  simp [ij] at h

end KFOL.Rounds.Game.Filtering.Vertices
