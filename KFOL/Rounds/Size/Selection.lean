module

public import KFOL.Rounds.Size.Reduced

/-! # Selecting and pruning actual finite games

At a public decision keep a best child. At a simultaneous decision keep
a pure equilibrium if available, otherwise keep all four selected laws.
No action by an inactive role contributes to the count.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open GameTheory.Math.Probability PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R] {order : ExplicitOrder R}

namespace Prunable
variable {sizes : R → ℕ} {next : ((i : R) → Fin (sizes i+1)) → Game R}

private theorem inactive (zero : ∀ i, sizes i = 0) (h : ∀ a, Prunable order (next a)) :
    Prunable order (.round sizes next) := by
  let z : (i : R) → Fin (sizes i+1) := fun _ => 0
  have eq (a : (i : R) → Fin (sizes i+1)) : a = z := by
    funext i
    apply Fin.ext
    change (a i).val = 0
    have bound := (a i).isLt
    have := zero i
    omega
  obtain ⟨p,hp,H,reduced,cost⟩ := h z
  refine ⟨p,?_,H,reduced,cost.trans (pairs_child z)⟩
  rw [sequentialValues_round_iff]
  obtain ⟨μ,hn⟩ := Observed.stage_exists_nash sizes (fun _ => p)
  exact ⟨fun _ => p,fun a => by rw [eq a]; exact hp,μ,hn,(PMF.bind_const _ _).symm⟩

private theorem public_step (i : R) (hi : sizes i ≤ 1)
    (other : ∀ j, j ≠ i → sizes j = 0) (h : ∀ a, Prunable order (next a)) :
    Prunable order (.round sizes next) := by
  by_cases idle : sizes i = 0
  · exact inactive (fun j => by
      by_cases ji : j = i
      · subst j; exact idle
      exact other j ji) h
  let s (j : R) : ℕ := if j = i then 1 else 0
  have eq : sizes = s := by
    funext j
    unfold s
    split
    · subst j; omega
    · exact other j (by assumption)
  subst sizes
  let z : (j : R) → Fin (s j+1) := fun _ => 0
  let v : (j : R) → Fin (s j+1) :=
    fun j => ⟨if j = i then 1 else 0,by unfold s; split <;> omega⟩
  have choice : Game.round s next = publicChoice i (next z) (next v) := by
    unfold publicChoice
    congr 1
    funext a
    split
    · apply congrArg next
      funext j
      apply Fin.ext
      change (a j).val = 0
      by_cases ji : j = i
      · subst j; assumption
      have b := (a j).isLt
      have : s j = 0 := by simp [s,ji]
      omega
    · apply congrArg next
      funext j
      apply Fin.ext
      change (a j).val = if j = i then 1 else 0
      have b := (a j).isLt
      by_cases ji : j = i
      · subst j; simp [s] at b ⊢; omega
      · simp [s,ji] at b ⊢; omega
  obtain ⟨p,hp,P,rp,cp⟩ := h z
  obtain ⟨q,hq,Q,rq,cq⟩ := h v
  rcases le_total (weights q i) (weights p i) with le | le
  · exact ⟨p,by rw [choice]; exact keep order hp hq le,P,rp,cp.trans (pairs_child z)⟩
  · exact ⟨q,by rw [choice]; exact right order hp hq le,Q,rq,cq.trans (pairs_child v)⟩

private theorem round (binary : ∀ i, sizes i ≤ 1) (i j : R)
    (other : ∀ k, k ≠ i → k ≠ j → sizes k = 0)
    (h : ∀ a, Prunable order (next a)) : Prunable order (.round sizes next) := by
  by_cases ij : i = j
  · subst j
    exact public_step i (binary i) (fun x xi => other x xi xi) h
  by_cases zi : sizes i = 0
  · apply public_step j (binary j) _ h
    intro k kj
    by_cases ki : k = i
    · subst k; exact zi
    exact other k ki kj
  by_cases zj : sizes j = 0
  · apply public_step i (binary i) _ h
    intro k ki
    by_cases kj : k = j
    · subst k; exact zj
    exact other k ki kj
  have eq : sizes = binarySizes i j := by
    funext k
    unfold binarySizes
    split
    · rename_i h
      rcases h with rfl | rfl <;> have := binary k <;> omega
    · exact other k (by tauto) (by tauto)
  subst sizes
  rw [PairIndex.gate_eq ij]
  exact pair ij (h _) (h _) (h _) (h _)

end Prunable

/-- Some actual sequential winner law is forced by a reduced tree. -/
theorem prune (order : ExplicitOrder R) {G : Game R} (hg : small G) : Prunable order G := by
  induction G with
  | leaf x => exact ⟨PMF.pure x,by rw [sequentialValues_leaf]; rfl,.leaf x,.leaf x,le_rfl⟩
  | round sizes next ih =>
    obtain ⟨binary,⟨i,j,other⟩,all⟩ := hg
    exact Prunable.round binary i j other (fun a => ih a (all a))

end KFOL.Rounds.Game.Size
