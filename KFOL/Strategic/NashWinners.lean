module

public import KFOL.Strategic.Forcing

/-! # Pure Nash and subgame-perfect winners in public trees -/

@[expose] public section

namespace KFOL.Strategic

variable {Role : Type*} {g : Tree Role}

/-- Keep the opponents' choices from the first profile and the designated
player's choices from the second, at every decision including unreached ones. -/
private theorem combine_plans (i : Role) (p q : Profile g) :
    ∃ s, Deviation i p s ∧ OpponentDeviation i q s := by
  induction p with
  | leaf w =>
    cases q
    exact ⟨.leaf w, .leaf w, .leaf w⟩
  | node r a p₁ p₂ ih₁ ih₂ =>
    cases q with
    | node _ b q₁ q₂ =>
      obtain ⟨s₁, hd₁, ho₁⟩ := ih₁ q₁
      obtain ⟨s₂, hd₂, ho₂⟩ := ih₂ q₂
      by_cases h : r = i
      · exact ⟨.node r b s₁ s₂, .node (fun ne => (ne h).elim) hd₁ hd₂,
          .node (fun _ => rfl) ho₁ ho₂⟩
      · exact ⟨.node r a s₁ s₂, .node (fun _ => rfl) hd₁ hd₂,
          .node (fun eq => (h eq).elim) ho₁ ho₂⟩

/-- A forcing plan gives a unilateral winning deviation from any profile. -/
theorem CanForce.winner_of_nash {i : Role} (hf : CanForce g i)
    {p : Profile g} (hn : IsNash p) : winner p = i := by
  obtain ⟨q, wins⟩ := hf
  obtain ⟨s, hd, ho⟩ := combine_plans i p q
  exact hn i s hd (wins s ho)

/-- The address of the reached leaf, even when its label is repeated. -/
def playedPath {t : Tree Role} : Profile t → List Bool
  | .leaf _ => []
  | .node _ false p _ => false :: playedPath p
  | .node _ true _ q => true :: playedPath q

/-- When a Nash profile loses for its root owner, neither continuation
can force that owner to win. Otherwise any off-path SPE suffices. -/
private theorem off_path {left right : Tree Role} {r : Role}
    (p : Profile (.node r left right)) (hn : IsNash p)
    (t : Tree Role) (child : t = left ∨ t = right) :
    ∃ q : Profile t, IsSubgamePerfect q ∧ (winner q = r → winner p = r) := by
  classical
  by_cases h : possibleWinners t = {r}
  · have force := (canForce_iff_value_singleton t r).mpr (Subtype.ext h)
    have root : CanForce (.node r left right) r := by
      rw [canForce_node, ite_eq_left rfl]
      rcases child with rfl | rfl
      · exact Or.inl force
      · exact Or.inr force
    obtain ⟨q,hq⟩ := exists_spe t
    exact ⟨q,hq,fun _ => root.winner_of_nash hn⟩
  · obtain ⟨q,hq,lose⟩ := exists_spe_losing t r h
    exact ⟨q,hq,fun win => (lose win).elim⟩

/-- Off-path repair preserves the entire play of any pure Nash equilibrium. -/
theorem IsNash.repair {p : Profile g} (hn : IsNash p) :
    ∃ q : Profile g, IsSubgamePerfect q ∧
      playedPath q = playedPath p ∧ winner q = winner p := by
  induction p with
  | leaf w => exact ⟨.leaf w, spe_leaf w, rfl, rfl⟩
  | @node left right r a p q ihp ihq =>
    cases a with
    | false =>
      obtain ⟨u,hu,path,win⟩ := ihp (fun i s d w => hn i (.node r false s q)
        (.node (fun _ => rfl) d (change_refl i q)) w)
      obtain ⟨v,hv,h⟩ := off_path _ hn right (Or.inr rfl)
      exact ⟨.node r false u v, (spe_node_iff r false u v).mpr
        ⟨hu,hv,fun z => z.elim id (fun e => win.trans (h e))⟩,
        congrArg (List.cons false) path, win⟩
    | true =>
      obtain ⟨v,hv,path,win⟩ := ihq (fun i s d w => hn i (.node r true p s)
        (.node (fun _ => rfl) (change_refl i p) d) w)
      obtain ⟨u,hu,h⟩ := off_path _ hn left (Or.inl rfl)
      exact ⟨.node r true u v, (spe_node_iff r true u v).mpr
        ⟨hu,hv,fun z => z.elim (fun e => win.trans (h e)) id⟩,
        congrArg (List.cons true) path, win⟩

theorem IsNash.winner_mem_possibleWinners {p : Profile g} (hn : IsNash p) :
    winner p ∈ possibleWinners g := by
  obtain ⟨q,hq,_,win⟩ := hn.repair
  exact ⟨q,hq,win⟩

/-- Pure Nash and subgame-perfect equilibria yield exactly the same set of
winners on every finite binary public tree with one winner at each leaf. -/
theorem nashWinners_eq_possibleWinners (G : Tree Role) :
    {i | ∃ p : Profile G, IsNash p ∧ winner p = i} = possibleWinners G := by
  ext i
  constructor
  · rintro ⟨p, hn, rfl⟩
    exact hn.winner_mem_possibleWinners
  · rintro ⟨p, hs, hw⟩
    exact ⟨p, spe_nash hs, hw⟩

end KFOL.Strategic
