module

public import KFOL.Rounds.Size.Nodes
public import KFOL.Rounds.Size.Mixing

/-! # Small scalar lotteries as explicit games

The size bounds count every occurrence of a continuation. The scalar
formula is proved for sequential equilibria of the actual game trees.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory GameTheory.Math.Probability PairGate Scalar
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

/-- The two winning roles may be chosen after the share is synthesized. -/
def Offers (order : ExplicitOrder R) (cost : ℕ) (x : ℝ) : Prop :=
  ∃ (hx : 0 ≤ x) (hx' : x ≤ 1), ∀ i j : R, i ≠ j →
    ∃ G : Game R, G.UsesOnly i j ∧ G.BooleanMenus ∧ nodes G ≤ cost ∧
      G.sequentialValues order = {distribution i j x hx hx'}

namespace Offers
variable {order : ExplicitOrder R} {cost : ℕ} {x : ℝ}

theorem mono (h : Offers order cost x) {k : ℕ} (hk : cost ≤ k) : Offers order k x := by
  obtain ⟨hx,hx',p⟩ := h
  refine ⟨hx,hx',fun i j ij => ?_⟩
  obtain ⟨G,u,b,c,law⟩ := p i j ij
  exact ⟨G,u,b,c.trans hk,law⟩

theorem bounds (h : Offers order cost x) : 0 ≤ x ∧ x ≤ 1 := by
  obtain ⟨hx,hx',_⟩ := h
  exact ⟨hx,hx'⟩

theorem flip (h : Offers order cost x) : Offers order cost (1-x) := by
  obtain ⟨hx,hx',p⟩ := h
  refine ⟨sub_nonneg.mpr hx',sub_le_self _ hx,fun i j ij => ?_⟩
  obtain ⟨G,u,m,c,law⟩ := p j i ij.symm
  refine ⟨G,u.symm,m,c,?_⟩
  rw [law]
  exact congrArg (fun w : PMF R => ({w} : Set (PMF R)))
    (mix_swap x hx hx' (PMF.pure j) (PMF.pure i)).symm

theorem one (order : ExplicitOrder R) : Offers order 1 1 := by
  refine ⟨zero_le_one,le_rfl,fun i j _ => ⟨.leaf i,Or.inl rfl,trivial,le_rfl,?_⟩⟩
  rw [distribution_one,sequentialValues_leaf]

theorem step (h : Offers order cost x) : Offers order (cost+4) (parallel x 1) := by
  obtain ⟨hx,hx',p⟩ := h
  refine ⟨parallel_nonneg _ _ hx zero_le_one,parallel_le_one _ _ hx hx' zero_le_one,
    fun i j ij => ?_⟩
  obtain ⟨G,u,b,c,law⟩ := p i j ij
  refine ⟨diagonal i j G (.leaf i), .diagonal u (Or.inl rfl),
    .diagonal b trivial,?_,?_⟩
  · change nodes (gate i j G (.leaf j) (.leaf j) (.leaf i)) ≤ cost + 4
    rw [nodes_gate ij,nodes_leaf,nodes_leaf]
    omega
  · exact sequentialValues_diagonal i j ij G (.leaf i) x 1 hx hx' zero_le_one le_rfl
      order law (by rw [distribution_one,sequentialValues_leaf])

theorem half (order : ExplicitOrder R) : Offers order 5 (1/2) := by
  have h := (one order).step
  norm_num [parallel] at h
  exact h

theorem third (order : ExplicitOrder R) : Offers order 9 (1/3) := by
  have h := (half order).step
  norm_num [parallel] at h
  exact h

theorem two_thirds (order : ExplicitOrder R) : Offers order 9 (2/3) := by
  have h := (third order).flip
  norm_num at h
  exact h

private theorem equalize {a b c d s v : ℝ} (ac : c < a) (bd : b < d)
    (e : avg s a b = avg s c d) (h : v * (a+d-b-c) = a*d-b*c) :
    avg s a b = v := by
  have den : 0 < a+d-b-c := by linarith
  apply mul_right_cancel₀ den.ne'
  rw [h]
  unfold avg at e ⊢
  linear_combination (a-b) * e

/-- A strictly cycling constant-sum table. The last equation specifies
its value without dividing either side. Every cell is charged separately. -/
theorem matrix {a b c d : ℝ} {na nb nc nd : ℕ}
    (A : Offers order na a) (B : Offers order nb b) (C : Offers order nc c) (D : Offers order nd d)
    (ac : c < a) (bd : b < d) (ab : b < a) (cd : c < d)
    (hx : 0 ≤ x ∧ x ≤ 1) (h : x * (a+d-b-c) = a*d-b*c) :
    Offers order (1+na+nc+nb+nd) x := by
  obtain ⟨_,_,pa⟩ := A
  obtain ⟨_,_,pb⟩ := B
  obtain ⟨_,_,pc⟩ := C
  obtain ⟨_,_,pd⟩ := D
  refine ⟨hx.1,hx.2,fun i j ij => ?_⟩
  obtain ⟨G,u,m,k,law⟩ := pa i j ij
  obtain ⟨L,ul,ml,kl,lawL⟩ := pc i j ij
  obtain ⟨T,ut,mt,kt,lawT⟩ := pb i j ij
  obtain ⟨U,uu,mu,ku,lawU⟩ := pd i j ij
  let H := gate i j G L T U
  have smallH : small H := small_gate i j (small_of_pair u m) (small_of_pair ul ml)
    (small_of_pair ut mt) (small_of_pair uu mu)
  refine ⟨H,?_,boolean smallH,?_,?_⟩
  · refine ⟨fun who ha hb => by simp [binarySizes,ha,hb],?_⟩
    intro r
    dsimp only [H,gate]
    split <;> split <;> assumption
  · unfold H
    rw [nodes_gate ij]
    omega
  have all (w : PMF R) (hw : w ∈ H.sequentialValues order) :
      w = distribution i j x hx.1 hx.2 := by
    obtain ⟨l,hl,μ,hn,rfl⟩ := (gate_values i j ij G L T U order _ _ _
      lawL lawT lawU w).mp hw
    rw [law,Set.mem_singleton_iff] at hl
    subst l
    obtain ⟨row,col⟩ := best_responses hn
    simp only [weights,distribution_a i j ij,distribution_b i j ij] at row col
    obtain ⟨_,_,_,_,same,_⟩ := strict_cycle row col ac bd (by linarith) (by linarith)
    have value := equalize ac bd same h
    apply weights_injective
    funext r
    rw [coordinate]
    by_cases ri : r = i
    · subst r
      simp only [weights,distribution_a i j ij,eval,← same,value]
      unfold avg
      ring
    by_cases rj : r = j
    · subst r
      simp only [weights,distribution_b i j ij,eval]
      have dual (s u v : ℝ) : avg s (1-u) (1-v) = 1 - avg s u v := by unfold avg; ring
      rw [dual,dual,dual,← same,value]
      unfold avg
      ring
    · simp [weights,distribution_other i j r ri rj,eval,avg]
  ext w
  constructor
  · exact all w
  · rintro rfl
    obtain ⟨z,hz⟩ := H.sequentialValues_nonempty order
    rw [← all z hz]
    exact hz

end Offers
end KFOL.Rounds.Game.Size
