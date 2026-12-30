module

public import KFOL.Rounds.Filtering.Vertices

/-! # A line of equilibria from adjacent pure equilibria

Two pure profiles that differ in just one coordinate can be joined
by mixing in that coordinate. Every point remains a Nash profile
and the outcome law is the corresponding mixture.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering.Vertices
open GameTheory GameTheory.Math.Probability

universe u
variable {R : Type u} {s : R → ℕ} {i j : R}

theorem Pair.cell_eq (pair : Pair s i j) {a b : Cell s} (hi : a i = b i) (hj : a j = b j) :
    a = b := by
  funext x
  by_cases xi : x = i
  · subst x; exact hi
  by_cases xj : x = j
  · subst x; exact hj
  apply Fin.ext
  have := pair.2 x xi xj
  have := (a x).isLt
  have := (b x).isLt
  omega

def point (a : Cell s) : Plan s := fun x => PMF.pure (a x)

variable [Fintype R] [DecidableEq R] {p : Cell s → PMF R} {μ : Plan s}
variable {a b : Cell s}

omit [DecidableEq R] in
theorem play_point (p : Cell s → PMF R) (a : Cell s) : play p (point a) = p a := by
  unfold play point
  rw [independentProduct_pure,PMF.pure_bind]

private theorem replacement (p : Cell s → PMF R) (μ : Plan s) (i : R)
    (ν : PMF (Fin (s i+1))) :
    play p (Function.update μ i ν) =
      ν.bind (fun x => play p (Function.update μ i (PMF.pure x))) :=
  GameForm.mixed_play_update (stageForm s p) μ i ν

omit [Fintype R] in
private theorem update_point (a : Cell s) (i : R) (x : Fin (s i+1)) :
    Function.update (point a) i (PMF.pure x) = point (Function.update a i x) := by
  funext j
  by_cases e : j = i
  · subst j; simp [point]
  simp [point,e]

theorem point_best (pair : Pair s i j)
    (row : ∀ c : Cell s, c j = a j → (p c i).toReal ≤ (p a i).toReal)
    (col : ∀ c : Cell s, c i = a i → (p c j).toReal ≤ (p a j).toReal) :
    Best p (point a) := by
  intro x ν
  rw [replacement,play_point]
  have h (y : Fin (s x+1)) :
      (play p (Function.update (point a) x (PMF.pure y)) x).toReal ≤ (p a x).toReal := by
    rw [update_point,play_point]
    by_cases xi : x = i
    · subst x; exact row _ (by simp [pair.1.symm])
    by_cases xj : x = j
    · subst x; exact col _ (by simp [pair.1])
    rw [pair.cell_eq (a:=Function.update a x y) (b:=a)
      (by simp [(Ne.symm xi)]) (by simp [(Ne.symm xj)])]
  exact (Observed.bind_winner_coordinate_mono ν _ (fun _ => p a) x h).trans_eq
    (by rw [PMF.bind_const])

private theorem mix_replacement (p : Cell s → PMF R) (μ : Plan s) (i : R)
    (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) (ν τ : PMF (Fin (s i+1))) :
    play p (Function.update μ i (mix t lo hi ν τ)) = mix t lo hi
      (play p (Function.update μ i ν)) (play p (Function.update μ i τ)) := by
  rw [replacement p μ i (mix _ _ _ _ _),mix_bind,replacement p μ i ν,replacement p μ i τ]

theorem Best.mix_at {ν τ : PMF (Fin (s i+1))}
    (left : Best p (Function.update μ i ν)) (right : Best p (Function.update μ i τ))
    (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    Best p (Function.update μ i (mix t lo hi ν τ)) := by
  intro x σ
  have a := left x σ
  have b := right x σ
  have le : 0 ≤ 1-t := sub_nonneg.mpr hi
  by_cases xi : x = i
  · subst x
    rw [Function.update_idem] at a b ⊢
    rw [mix_replacement,mix_apply_toReal]
    linarith [mul_le_mul_of_nonneg_left a lo,mul_le_mul_of_nonneg_left b le]
  rw [Function.update_comm (Ne.symm xi)] at a b ⊢
  rw [mix_replacement,mix_replacement,mix_apply_toReal,mix_apply_toReal]
  exact add_le_add (mul_le_mul_of_nonneg_left a lo) (mul_le_mul_of_nonneg_left b le)

/-- Pure equilibrium cells on a shared row generate the full closed
segment between their selected laws in the round operator. -/
theorem along_row (pair : Pair s i j) {A : Cell s → Set (PMF R)} (hp : ∀ c, p c ∈ A c)
    (row : a i = b i) (left : Best p (point a)) (right : Best p (point b))
    (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : mix t lo hi (p a) (p b) ∈ roundOperator s A := by
  have one : Function.update (point a) j (PMF.pure (a j)) = point a :=
    Function.update_eq_self _ _
  have two : Function.update (point a) j (PMF.pure (b j)) = point b := by
    rw [update_point,pair.cell_eq (a:=Function.update a j (b j)) (b:=b)
      (by simp [pair.1,row]) (by simp)]
  have best := Best.mix_at (p:=p) (μ:=point a) (i:=j)
    (ν:=PMF.pure (a j)) (τ:=PMF.pure (b j))
    (by rwa [one]) (by rwa [two]) t lo hi
  refine ⟨p,hp,_,(best_iff _ _).mpr best,?_⟩
  change mix _ _ _ _ _ = play p (Function.update (point a) j (mix t lo hi (PMF.pure (a j)) (PMF.pure (b j))))
  rw [mix_replacement,one,two,play_point,play_point]

end KFOL.Rounds.Game.Filtering.Vertices
