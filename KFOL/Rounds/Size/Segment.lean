module

public import KFOL.Rounds.Size.Tiny

/-! # A public tie makes a whole segment of laws available -/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u}

/-- Coordinates of an actual mixed law. -/
theorem weight_mix {α : ℝ} {h : 0 ≤ α} {h' : α ≤ 1} (p q : PMF R) (x : R) :
    weights (mix α h h' p q) x = avg α (weights p x) (weights q x) :=
  mix_apply_toReal _ _ _ _ _ _

private theorem fraction {x y z : ℝ} (lo : x ≤ z) (hi : z ≤ y) :
    ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ avg α x y = z := by
  by_cases e : x = y
  · exact ⟨1,zero_le_one,le_rfl,by simp [avg]; linarith⟩
  have den : 0 < y-x := sub_pos.mpr (lt_of_le_of_ne (lo.trans hi) e)
  let a := (y-z)/(y-x)
  have eq : a*(y-x) = y-z := div_mul_cancel₀ _ den.ne'
  exact ⟨a,div_nonneg (by linarith) den.le,(div_le_one den).mpr (by linarith),
    by unfold avg; linarith⟩

variable [Fintype R] [DecidableEq R]
variable {order : ExplicitOrder R} {G H : Game R} {i j w : R}

/-- If the owner is indifferent, any coordinate between its two endpoint
values can be selected while the owner's coordinate stays fixed. -/
theorem interpolate {p q : PMF R}
    (hp : p ∈ G.sequentialValues order) (hq : q ∈ H.sequentialValues order)
    (tie : weights p i = weights q i) {z : ℝ}
    (lo : weights p j ≤ z) (hi : z ≤ weights q j) :
    ∃ v ∈ (publicChoice i G H).sequentialValues order,
      weights v i = weights p i ∧ weights v j = z := by
  obtain ⟨a,h0,h1,e⟩ := fraction lo hi
  refine ⟨mix a h0 h1 p q,?_,?_,(weight_mix _ _ _).trans e⟩
  · exact (sequentialValues_publicChoice_iff _ _ _ _ _).mpr
      ⟨p,hp,q,hq,a,h0,h1,fun _ => tie.ge,fun _ => tie.le,rfl⟩
  rw [weight_mix,tie]
  unfold avg
  ring

structure Segment (order : ExplicitOrder R) (i j w : R) (x l u : ℝ) (cost : ℕ) where
  game : Game R
  compact : small game
  bound : nodes game ≤ cost
  all : ∀ v ∈ game.sequentialValues order, ∃ b, (l ≤ b ∧ b ≤ u) ∧ Pays v i j w x b (1-x-b)
  take : ∀ b, l ≤ b → b ≤ u → ∃ v ∈ game.sequentialValues order, Pays v i j w x b (1-x-b)

namespace Segment

omit [Fintype R] in
private theorem small_public (i : R) (hg : small G) (hh : small H) :
    small (publicChoice i G H) := by
  refine ⟨fun x => by dsimp; split <;> omega,⟨i,i,fun x ne _ => by simp [ne]⟩,?_⟩
  intro a
  dsimp
  split <;> assumption

theorem build {x l u : ℝ} {m n : ℕ} (P : Lottery order m) (Q : Lottery order n)
    (le : l ≤ u) (left : Pays P.law i j w x l (1-x-l))
    (right : Pays Q.law i j w x u (1-x-u)) :
    Nonempty (Segment order i j w x l u (1+m+n)) := by
  have common (v : PMF R) (hv : v ∈ (publicChoice i P.game Q.game).sequentialValues order) :
      (l ≤ weights v j ∧ weights v j ≤ u) ∧
        Pays v i j w x (weights v j) (1-x-weights v j) := by
    obtain ⟨p,hp,q,hq,a,ap,au,_,_,e⟩ :=
      (sequentialValues_publicChoice_iff _ _ _ _ _).mp hv
    rw [P.unique,Set.mem_singleton_iff] at hp
    rw [Q.unique,Set.mem_singleton_iff] at hq
    subst p q v
    refine ⟨?_,?_,rfl,?_,fun k ki kj kw => ?_⟩
    · rw [weight_mix,left.second,right.second]
      unfold avg
      constructor <;> linarith [mul_le_mul_of_nonneg_left le ap,
        mul_le_mul_of_nonneg_left le (sub_nonneg.mpr au)]
    · rw [weight_mix,left.first,right.first]
      unfold avg; ring
    · rw [weight_mix,weight_mix,left.third,right.third,left.second,right.second]
      unfold avg; ring
    · rw [weight_mix,left.other k ki kj kw,right.other k ki kj kw]
      simp [avg]
  refine ⟨⟨publicChoice i P.game Q.game,small_public _ P.compact Q.compact,
    ?_,fun v hv => ⟨_,common v hv⟩,?_⟩⟩
  · rw [nodes_public]
    linarith [P.bound,Q.bound]
  intro b lo hi
  obtain ⟨v,hv,_,eq⟩ := interpolate
    (show P.law ∈ P.game.sequentialValues order by rw [P.unique]; rfl)
    (show Q.law ∈ Q.game.sequentialValues order by rw [Q.unique]; rfl)
    (left.first.trans right.first.symm) (left.second.le.trans lo) (hi.trans right.second.ge)
  exact ⟨v,hv,eq ▸ (common v hv).2⟩

end Segment
end KFOL.Rounds.Game.Size
