module

public import KFOL.Rounds.Size.FourGate
public import KFOL.Rounds.Size.Selection
public import KFOL.Rounds.Size.Laws

/-! # Sharp exponential growth of denominator bit lengths with four players

A fixed seed is followed by one additional simultaneous pair per
iteration. Allowing a fixed additive constant in the pair count, a
coordinate has reduced denominator at least 2^(2^n). The result is
uniform over serialization orders and extra players are allowed.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

namespace Four

theorem seed_game (r : Roles R) : ∃ G p, Reduced G p ∧ Law r p seed := by
  let order : ExplicitOrder R := ⟨_,(Fintype.equivFin R).symm⟩
  let f (x : R) : ℝ := if x = r.i then 9/17 else if x = r.j then 3/17
    else if x = r.k then 2/17 else if x = r.l then 3/17 else 0
  have fi : f r.i = 9/17 := by simp [f]
  have fj : f r.j = 3/17 := by simp [f,r.ij.symm]
  have fk : f r.k = 2/17 := by simp [f,r.ik.symm,r.jk.symm]
  have fl : f r.l = 3/17 := by simp [f,r.il.symm,r.jl.symm,r.kl.symm]
  have pos (x : R) : 0 ≤ f x := by unfold f; split_ifs <;> norm_num
  have sum : ∑ x, f x = 1 := by
    have e : (∑ x ∈ ({r.i,r.j,r.k,r.l} : Finset R), f x) = ∑ x, f x := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
      simp [f,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
    rw [← e,Finset.sum_insert (by simp [r.ij,r.ik,r.il]),
      Finset.sum_insert (by simp [r.jk,r.jl]),Finset.sum_pair r.kl,fi,fj,fk,fl]
    norm_num
  have grid (x : R) : OnGrid 17 (f x) := by
    unfold f
    split_ifs
    · exact ⟨9,by norm_num⟩
    · exact ⟨3,by norm_num⟩
    · exact ⟨2,by norm_num⟩
    · exact ⟨3,by norm_num⟩
    · exact OnGrid.zero _
  obtain ⟨_,produce⟩ := Short.away_from_vertices order (by norm_num : (0:ℝ) < 3/17)
  obtain ⟨L,h⟩ := produce f pos sum ⟨r.i,r.j,r.ij,by rw [fi]; norm_num,fj.ge⟩
    17 3 (by decide) (by decide) grid
  obtain ⟨p,hp,G,hg,_⟩ := prune order L.compact
  rw [L.unique,Set.mem_singleton_iff] at hp
  subst p
  refine ⟨G,_,hg,?_,?_,?_,?_⟩ <;> norm_num [seed,Vector.total,h,fi,fj,fk,fl]

theorem iterate {s : Roles R} {G : Game R} {p : PMF R}
    (hg : Reduced G p) (hp : Law s p seed) (n : ℕ) :
    ∃ (H : Game R) (q : PMF R) (v : Vector) (r : Roles R),
      Reduced H q ∧ pairs H = pairs G+n ∧ r.member = s.member ∧ Law r q v ∧
      Good v ∧ Interior v ∧ 6*2^(2^n) ≤ v.total := by
  induction n with
  | zero => exact ⟨_,_,_,_,hg,rfl,rfl,hp,Good.seed,Interior.seed,by decide⟩
  | succ n ih =>
    obtain ⟨H,q,v,r,hh,nh,roles,l,good,int,lo⟩ := ih
    obtain ⟨g,w,pos,small,e,gw⟩ := good.step
    obtain ⟨H',q',hh',count,t⟩ := gate_step int l hh
    rw [← e] at t
    exact ⟨H',q',w,r.rotate,hh',by omega,r.rotate_member.trans roles,t.reduce pos,
      gw,int.step pos e,growth lo small e⟩

end Four

/-- Four roles suffice to reach the exponent in the general common
denominator bound, with a uniform margin from the boundary of the
four-role face. Every pair count from a fixed threshold is attained. -/
theorem four_digit_lower {i j k l : R}
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ∃ C : ℕ, ∀ n : ℕ, ∃ G : Game R, ∃ p, small G ∧
      pairs G = C+n ∧ nodes G = 4*(C+n)+1 ∧
      (∀ order : ExplicitOrder R, G.sequentialValues order = {p}) ∧
      (∀ x, x = i ∨ x = j ∨ x = k ∨ x = l → 1/100 ≤ weights p x) ∧
      ∃ x, (x = i ∨ x = j ∨ x = k ∨ x = l) ∧
        ∃ d, Lowest (weights p x) d ∧ 2^(2^n) ≤ d := by
  let s : Four.Roles R := ⟨i,j,k,l,ij,ik,il,jk,jl,kl⟩
  obtain ⟨G,p,hg,hp⟩ := Four.seed_game s
  refine ⟨pairs G+2,fun n => ?_⟩
  obtain ⟨H,q,v,r,hh,nh,roles,t,good,int,lo⟩ := Four.iterate hg hp (n+2)
  have low := t.uniform int
  have high := t.large_coordinate good lo
  rw [roles] at low high
  exact ⟨H,q,hh.compact,by omega,by rw [hh.size]; omega,hh.unique,low,high⟩

end KFOL.Rounds.Game.Size
