module

public import KFOL.Rounds.PairLotteries
public import KFOL.Rounds.Scalar.BooleanInfinite

/-! # Constructing a one-hole experiment with a single simultaneous pair -/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.PairGate
open GameTheory.Math.Probability Scalar
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {Role : Type u} [DecidableEq Role]

/-- Explicit one-hole grammar. In the base constructor only the two named
players can choose nonzero actions, so there is exactly one all-stay tuple.
All further constructors have just one active player on the path. -/
inductive Experiment : (Game Role → Game Role) → Prop where
  | start (i j : Role) (ne : i ≠ j) {L R B : Game Role}
      (hl : small L) (hr : small R) (hb : small B) :
      Experiment (fun G => gate i j G L R B)
  | extend (x : Role) {F : Game Role → Game Role} {V : Game Role}
      (hf : Experiment F) (hv : small V) : Experiment (fun G => publicChoice x (F G) V)

omit [DecidableEq Role] in
theorem boolean {G : Game Role} (h : small G) : G.BooleanMenus := by
  induction G with
  | leaf => trivial
  | round sizes next ih => exact ⟨h.1, fun a => ih a (h.2.2 a)⟩

theorem Experiment.context {F : Game Role → Game Role} (h : Experiment F) :
    ∃ C : Context Role, C.BooleanMenus ∧ ∀ G, C.fill G = F G := by
  induction h with
  | @start i j _ L R B hl hr hb =>
    refine ⟨.round (binarySizes i j) (fun a =>
      if (a i).val = 0 then if (a j).val = 0 then .hole else closedContext R
      else if (a j).val = 0 then closedContext L else closedContext B), ?_, ?_⟩
    · refine ⟨fun x => by simp [binarySizes]; split <;> omega, ?_⟩
      intro a
      dsimp
      split <;> split
      · trivial
      · exact closedContext_booleanMenus (boolean hr)
      · exact closedContext_booleanMenus (boolean hl)
      · exact closedContext_booleanMenus (boolean hb)
    · intro G
      simp only [Context.fill,gate]
      congr 1
      funext a
      split <;> split <;> simp [Context.fill]
  | @extend x F V _ hv ih =>
    obtain ⟨C,hc,he⟩ := ih
    refine ⟨.round (fun i => if i = x then 1 else 0) (fun a =>
      if (a x).val = 0 then C else closedContext V), ?_, ?_⟩
    · refine ⟨fun i => by dsimp; split <;> omega, ?_⟩
      intro a
      dsimp
      split
      · exact hc
      · exact closedContext_booleanMenus (boolean hv)
    · intro G
      simp only [Context.fill,publicChoice]
      congr 1
      funext a
      split <;> simp [he]

theorem Experiment.chain {F : Game Role → Game Role} (hf : Experiment F)
    {exit : Role → Game Role} (he : ∀ x, small (exit x)) (xs : List Role) :
    Experiment (fun G => PairGate.chain exit xs (F G)) := by
  induction xs generalizing F with
  | nil => exact hf
  | cons x xs ih => exact ih (.extend x hf (he x))

variable [Fintype Role] (order : ExplicitOrder Role)

omit [DecidableEq Role] in
theorem entry_bound {t : Role → ℚ} (h : ∀ a, 0 ≤ t a) (hs : ∑ x, t x ≤ 1) (a : Role) :
    t a ≤ 1 :=
  (Finset.single_le_sum (f := t) (fun x _ => h x) (Finset.mem_univ a)).trans hs

omit [DecidableEq Role] in
theorem three_bound {t : Role → ℚ} (h : ∀ a, 0 ≤ t a) (hs : ∑ x, t x ≤ 1)
    {i j k : Role} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    t i + t j + t k ≤ 1 := by
  classical
  have sub := (Finset.sum_le_sum_of_subset_of_nonneg (f := t)
    (Finset.subset_univ ({i,j,k} : Finset Role)) (fun x _ _ => h x)).trans hs
  simpa [ij, ik, jk, add_assoc] using sub

/-- Build all exits. D is unassigned threshold mass. It suffices to
have twice this slack strictly below the distinguished threshold. -/
theorem construct (t : Role → ℚ) (nonneg : ∀ a, 0 ≤ t a)
    (total : ∑ a, t a ≤ 1) (i j k : Role) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (slack : 2 * (1 - ∑ a, t a) < t k) :
    ∃ T : Test order k (fun a => (t a : ℝ)), Experiment T.run ∧
      weights T.v i = 1 - (t k : ℝ) ∧ weights T.v j = 0 := by
  let D := 1 - ∑ x, t x
  let d := (t k - 2*D)/4
  let u := (1+t i-t j)/2
  have hd : 0 < d := by unfold d D; linarith
  have hD : 0 ≤ D := sub_nonneg.mpr total
  have hd' : d ≤ t k := by unfold d; linarith [nonneg k]
  have htk : 0 < t k := hd.trans_le hd'
  have room := three_bound nonneg total ij ik jk
  have lb : t i + (D+d) ≤ u := by unfold u; unfold d at *; linarith
  have ub : t j + (D+d) ≤ 1-u := by unfold u; unfold d at *; linarith
  let pay (a x : Role) := t x - d * atom k x + (D+d) * atom a x
  have make (a : Role) : Nonempty (Ticket order (pay a)) := by
    apply realize
    · intro x
      have h : 0 ≤ t x - d * atom k x := by
        by_cases xk : x = k
        · subst x; simp [hd']
        · simpa [atom_ne xk] using nonneg x
      exact add_nonneg h (mul_nonneg (add_nonneg hD hd.le) (by simp [atom]; split <;> norm_num))
    · simp only [pay, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        atom_sum, mul_one]
      unfold D; ring
  obtain ⟨L⟩ := make j
  obtain ⟨R⟩ := make i
  obtain ⟨B⟩ := realize order (pair i j u)
    (pair_pos i j (by linarith [nonneg i]) (by linarith [nonneg j])) (pair_sum i j u)
  let P (x : Role) := (realize order (pair x i (t x))
    (pair_pos x i (nonneg x) (entry_bound nonneg total x)) (pair_sum x i (t x))).some
  let V := P k
  let xs := (Finset.univ.filter fun x => x ≠ i ∧ x ≠ j ∧ x ≠ k).toList
  have members (a : Role) : a ∈ xs ↔ a ≠ i ∧ a ≠ j ∧ a ≠ k := by simp [xs]
  have probes : PublicTests order k (fun a => (t a : ℝ)) (fun a => (P a).game) xs := by
    constructor
    · intro x hx v hv
      rw [(P x).unique,Set.mem_singleton_iff] at hv
      subst v
      rw [(P x).pays]
      simp [pair, atom_ne ((members x).mp hx).1]
    · intro x hx v hv
      rw [(P x).unique,Set.mem_singleton_iff] at hv
      subst v
      rw [(P x).pays]
      simp [pair, atom_ne ik.symm, atom_ne ((members x).mp hx).2.2.symm, htk]
    · intro x hx v hv a ha
      rw [(P x).unique,Set.mem_singleton_iff] at hv
      subst v
      rw [(P x).pays]
      by_cases ax : a = x
      · subst a; simp [pair,atom_ne ((members x).mp hx).1]
      · simp [pair,atom_ne ((members a).mp ha).1,atom_ne ax,nonneg a]
  have test : ∃ T : Test order k (fun a => (t a : ℝ)), T.run =
      (fun G => publicChoice k (chain (fun a => (P a).game) xs
        (gate i j G L.game R.game B.game)) V.game) ∧ T.v = V.law := by
    refine ⟨⟨i,j,ij,L.game,R.game,B.game,L.law,R.law,B.law,L.unique,R.unique,B.unique,
      ?_,?_,?_,?_,?_,?_,?_,_,xs,probes,?_,?_,V.game,V.law,V.unique,?_⟩,rfl,rfl⟩
    · rw [L.pays]; simp [pay,atom_ne ik,atom_ne ij]
    · rw [R.pays]; simp [pay,atom_ne jk,atom_ne ij.symm]
    · rw [R.pays,B.pays]; exact_mod_cast (show pay i i ≤ pair i j u i by
        simpa [pay,pair,atom_ne ik,atom_ne ij] using lb)
    · rw [L.pays,B.pays]; exact_mod_cast (show pay j j ≤ pair i j u j by
        simpa [pay,pair,atom_ne jk,atom_ne ij.symm] using ub)
    · rw [L.pays]; simp [pay,atom_ne jk.symm,hd]
    · rw [R.pays]; simp [pay,atom_ne ik.symm,hd]
    · rw [B.pays]; simp [pair,atom_ne ik.symm,atom_ne jk.symm,htk]
    · intro a; rw [members]; tauto
    · intro x hx
      obtain ⟨xi,xj,xk⟩ := (members x).mp hx
      rw [L.pays,R.pays,B.pays]
      simp [pay,pair,atom_ne xi,atom_ne xj,atom_ne xk,nonneg x]
    · rw [V.pays]; simp [pair,atom_ne ik.symm]
  obtain ⟨T,e,hv⟩ := test
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [e]
    exact .extend k ((Experiment.start i j ij L.size R.size B.size).chain
      (fun a => (P a).size) xs) V.size
  · rw [hv,V.pays]; simp [pair,atom_ne ik]
  · rw [hv,V.pays]; simp [pair,atom_ne jk,atom_ne ij.symm]

end KFOL.Rounds.Game.PairGate
