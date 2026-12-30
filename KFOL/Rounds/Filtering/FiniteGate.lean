module

public import KFOL.Rounds.Filtering.TwoLaws
public import KFOL.Rounds.Size.Pairs

/-! # Taking a union by a single binary pair

One diagonal cell can offer any law positive on both active roles.
In the opposite cell the two active shares are fixed across all
available laws. The off-diagonal cells make this latter match weak.
A positive probability of the former action by either player makes
the other player's corresponding reply strict.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering
open GameTheory GameTheory.Math.Probability PairGate Scalar Size
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

/-- Implementation as the full sequential value set of a binary tree
with at most two active players in each round. -/
def Implements (order : ExplicitOrder R) (S : Set (PMF R)) :=
  ∃ G : Game R, small G ∧ G.sequentialValues order = S

namespace Implements
variable {order : ExplicitOrder R} {i j : R}

open PairIndex in
private theorem cells_iff (ij : i ≠ j) (G L T B : Game R) (order : ExplicitOrder R)
    (v : PMF R) :
    v ∈ (gate i j G L T B).sequentialValues order ↔
      ∃ q ∈ G.sequentialValues order, ∃ l ∈ L.sequentialValues order,
      ∃ r ∈ T.sequentialValues order, ∃ b ∈ B.sequentialValues order,
      ∃ μ : Profile2 i j,
        IsNash (stageForm (binarySizes i j) (table i j ij q l r b)).mixed
          (euPreference (fun winner a => winnerPayoff id a winner)) μ ∧
        v = (independentProduct μ).bind (table i j ij q l r b) := by
  unfold gate
  rw [sequentialValues_round_iff]
  constructor
  · rintro ⟨p,hp,μ,hn,hv⟩
    let f := fun u => p (action i j u)
    have eq : p = table i j ij (f (true,true)) (f (false,true))
        (f (true,false)) (f (false,false)) := by
      funext a
      have e := congrArg p ((index ij).left_inv a)
      change f (bits a) = p a at e
      by_cases x : (a i).val = 0 <;> by_cases y : (a j).val = 0 <;>
        simpa [table,cells,twoBits,twoRoles,zeroBit,bits,x,y] using e.symm
    refine ⟨f (true,true),?_,f (false,true),?_,f (true,false),?_,f (false,false),?_,μ,?_,?_⟩
    · simpa [f,action,ij.symm] using hp (action i j (true,true))
    · simpa [f,action,ij.symm,oneAction] using hp (action i j (false,true))
    · simpa [f,action,ij.symm,oneAction] using hp (action i j (true,false))
    · simpa [f,action,ij.symm,oneAction] using hp (action i j (false,false))
    · exact eq ▸ hn
    · change v = (independentProduct μ).bind p at hv
      exact hv.trans (congrArg (independentProduct μ).bind eq)
  · rintro ⟨q,hq,l,hl,r,hr,b,hb,μ,hn,rfl⟩
    refine ⟨table i j ij q l r b,?_,μ,hn,rfl⟩
    intro a
    by_cases x : (a i).val = 0 <;> by_cases y : (a j).val = 0 <;>
      simp [table,cells,twoBits,twoRoles,zeroBit,x,y,hq,hl,hr,hb]

private theorem diagonal {x y a b c d : ℝ}
    (row : Best x (avg y a b) (avg y 0 b))
    (col : Best y (avg x c d) (avg x 0 d))
    (hi : 0 < a) (hj : 0 < c) :
    (x = 1 ∧ y = 1) ∨ (x = 0 ∧ y = 0) := by
  have first (h : 0 < y) : x = 1 := row.one (by
    unfold avg; linarith [mul_pos h hi])
  have second (h : 0 < x) : y = 1 := col.one (by
    unfold avg; linarith [mul_pos h hj])
  rcases row.lo.eq_or_lt with z | pos
  · exact .inr ⟨z.symm,le_antisymm (le_of_not_gt (fun h => zero_ne_one (z.trans (first h))))
      col.lo⟩
  · have one := second pos
    exact .inl ⟨first (by rw [one]; exact zero_lt_one),one⟩

private theorem gate_union (ij : i ≠ j) (G L T B : Game R) {l r : PMF R}
    (hl : L.sequentialValues order = {l}) (hr : T.sequentialValues order = {r})
    (li : weights l i = 0) (rj : weights r j = 0)
    (strict : ∀ q ∈ G.sequentialValues order, 0 < weights q i ∧ 0 < weights q j)
    (weak : ∀ b ∈ B.sequentialValues order, weights b i = weights r i ∧ weights b j = weights l j) :
    (gate i j G L T B).sequentialValues order = G.sequentialValues order ∪
      B.sequentialValues order := by
  ext v
  rw [cells_iff ij,hl,hr]
  simp only [Set.mem_singleton_iff,exists_eq_left,Set.mem_union]
  constructor
  · rintro ⟨q,hq,b,hb,μ,hn,rfl⟩
    obtain ⟨row,col⟩ := best_responses hn
    obtain ⟨qi,qj⟩ := strict q hq
    obtain ⟨bi,bj⟩ := weak b hb
    rw [li,bi] at row
    rw [rj,bj] at col
    rcases diagonal row col qi qj with ⟨x,y⟩ | ⟨x,y⟩
    · have e : (independentProduct μ).bind (table i j ij q l r b) = q := by
        apply weights_injective
        funext z
        rw [coordinate,x,y]
        simp [eval,avg]
      exact .inl (e.symm ▸ hq)
    · have e : (independentProduct μ).bind (table i j ij q l r b) = b := by
        apply weights_injective
        funext z
        rw [coordinate,x,y]
        simp [eval,avg]
      exact .inr (e.symm ▸ hb)
  · rintro (hq | hb)
    · obtain ⟨b,hb⟩ := B.sequentialValues_nonempty order
      obtain ⟨qi,qj⟩ := strict v hq
      obtain ⟨hn,e⟩ := PairGate.complete i j ij v l r b (li.trans_le qi.le) (rj.trans_le qj.le)
      exact ⟨v,hq,b,hb,_,hn,e.symm⟩
    · obtain ⟨q,hq⟩ := G.sequentialValues_nonempty order
      obtain ⟨bi,bj⟩ := weak v hb
      obtain ⟨μ,x,y,hn⟩ := Best.equilibrium ij q l r v (x:=0) (y:=0)
        (Best.tied le_rfl zero_le_one (by simp [avg,bi]))
        (Best.tied le_rfl zero_le_one (by simp [avg,bj]))
      refine ⟨q,hq,v,hb,μ,hn,?_⟩
      apply weights_injective
      funext z
      rw [coordinate,x,y]
      simp [eval,avg]

theorem singleton (order : ExplicitOrder R) {q : PMF R} (h : RationalLaw q) :
    Implements order {q} := by
  choose f eq using h
  have pos (x) : 0 ≤ f x := by
    have le : 0 ≤ (f x : ℝ) := (eq x) ▸ (show 0 ≤ weights q x from ENNReal.toReal_nonneg)
    exact_mod_cast le
  have total : ∑ x, f x = 1 := by
    have sum := Precision.mass q
    simp_rw [eq] at sum
    exact_mod_cast sum
  obtain ⟨ticket⟩ := realize order f pos total
  have law : ticket.law = q :=
    weights_injective (funext fun x => (ticket.pays x).trans (eq x).symm)
  exact ⟨ticket.game,ticket.size,by rw [ticket.unique,law]⟩

private theorem side (order : ExplicitOrder R) {p : PMF R} (h : RationalLaw p)
    {k : R} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ G : Game R, ∃ q, small G ∧ G.sequentialValues order = {q} ∧
      weights q i = weights p i ∧ weights q j = 0 := by
  obtain ⟨x,e⟩ := h i
  have low : 0 ≤ x := by
    have le : 0 ≤ (x:ℝ) := e ▸ (show 0 ≤ weights p i from ENNReal.toReal_nonneg)
    exact_mod_cast le
  have high : x ≤ 1 := by
    have le : (x:ℝ) ≤ 1 := e ▸ (show weights p i ≤ 1 from pmf_toReal_apply_le_one _ _)
    exact_mod_cast le
  obtain ⟨t⟩ := realize order (pair i k x) (pair_pos i k low high) (pair_sum i k x)
  exact ⟨t.game,t.law,t.size,t.unique,by rw [t.pays,e]; simp [pair,atom,ik],
    by rw [t.pays]; simp [pair,atom,ij.symm,jk]⟩

/-- The strict diagonal has two positive active shares. The other
diagonal may have any number of laws with a fixed projection on
the same two roles, even if either coordinate is zero. -/
theorem union_constant {S T : Set (PMF R)} (hS : Implements order S) (hT : Implements order T)
    (K : 3 ≤ Fintype.card R) (ij : i ≠ j)
    (strict : ∀ q ∈ S, 0 < weights q i ∧ 0 < weights q j)
    (constant : ∀ p ∈ T, ∀ q ∈ T, weights p i = weights q i ∧ weights p j = weights q j)
    (rat : ∀ p ∈ T, RationalLaw p) : Implements order (S ∪ T) := by
  obtain ⟨G,sg,vg⟩ := hS
  obtain ⟨B,sb,vb⟩ := hT
  obtain ⟨p,hp⟩ := B.sequentialValues_nonempty order
  rw [vb] at hp
  have space : ({i,j} : Finset R).card < (Finset.univ : Finset R).card := by
    simp [ij]; omega
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card space
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  obtain ⟨L,l,sl,vl,lj,li⟩ := side order (rat p hp) ij.symm (Ne.symm hk.2) (Ne.symm hk.1)
  obtain ⟨U,u,su,vu,ui,uj⟩ := side order (rat p hp) ij (Ne.symm hk.1) (Ne.symm hk.2)
  have weak : ∀ q ∈ B.sequentialValues order, weights q i = weights u i ∧
      weights q j = weights l j := by
    rw [vb,ui,lj]
    exact fun q hq => constant q hq p hp
  refine ⟨gate i j G L U B,small_gate i j sg sl su sb,?_⟩
  rw [gate_union ij G L U B vl vu li uj (by rwa [vg]) weak,vg,vb]

end Implements
end KFOL.Rounds.Game.Filtering
