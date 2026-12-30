module

public import KFOL.Rounds.Filtering.Segments

/-! # A pair game confined to an edge

If both endpoints are possible, then the entire edge is possible.
The proof also covers rounds where neither mover can win.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering.Vertices
open GameTheory.Math.Probability GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} {x y r : PMF R} {S : Set (PMF R)}

private theorem reverse (h : Public.segment x y ⊆ S) : Public.segment y x ⊆ S := by
  rintro _ ⟨t,lo,hi,rfl⟩
  exact h ⟨1-t,by linarith,by linarith,(mix_swap t lo hi y x).symm⟩

private theorem between {t v : ℝ} {lo : 0 ≤ t} {hi : t ≤ 1}
    {a : 0 ≤ v} {b : v ≤ 1} (le : t ≤ v)
    (h : Public.segment x (mix t lo hi x y) ⊆ S) :
    mix v a b x y ∈ S := by
  by_cases eq : t = 1
  · have : v = 1 := le_antisymm b (eq ▸ le)
    subst v t
    exact h ⟨1,by norm_num,le_rfl,by simp⟩
  have pos : 0 < 1-t := sub_pos.mpr (lt_of_le_of_ne hi eq)
  let q := (v-t)/(1-t)
  have q0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr le) pos.le
  have q1 : q ≤ 1 := (div_le_one pos).mpr (by linarith)
  have rate : q+(1-q)*t = v := by
    dsimp [q]
    field_simp
    ring
  refine h ⟨q,q0,q1,?_⟩
  rw [← mix_assoc_left]
  congr 1
  exact rate.symm

private theorem cover (mem : r ∈ Public.segment x y)
    (left : Public.segment x r ⊆ S) (right : Public.segment y r ⊆ S) :
    Public.segment x y ⊆ S := by
  obtain ⟨t,lo,hi,rfl⟩ := mem
  rintro _ ⟨v,a,b,rfl⟩
  rcases le_total t v with le | le
  · exact between le left
  rw [← mix_swap t lo hi x y] at right
  rw [← mix_swap v a b x y]
  exact between (by linarith) right

variable [Fintype R] [DecidableEq R]
variable {s : R → ℕ} {i j w z : R} {A : Cell s → Set (PMF R)}
variable {p q : Cell s → PMF R} {a b d : Cell s}

/-- If a marked vertex is absent from the intersection, we can
join it to every law in that child. -/
private theorem fill (pair : Pair s i j) (wz : w ≠ z)
    (left : Corner A i j w p a) (right : Corner A j i z q b)
    (di : d i = a i) (dj : d j = b j) (jw : j ≠ w)
    (edge : A d ⊆ Public.segment (PMF.pure w) (PMF.pure z))
    (missing : PMF.pure w ∉ A d) {u : PMF R} (hu : u ∈ A d) :
    Public.segment (PMF.pure w) u ⊆ roundOperator s A := by
  have ne : a ≠ d := by
    rintro rfl
    exact missing (left.win ▸ left.legal a)
  apply left.extend pair right di dj ne hu
  have jz : j ≠ z := by
    rintro rfl
    obtain ⟨t,lo,hi,e⟩ := edge (left.legal d)
    have zero := congrArg ENNReal.toReal (left.zero d di)
    rw [e,mix_apply_toReal] at zero
    simp [wz.symm] at zero
    have : t = 1 := by linarith
    subst t
    exact missing (by simpa only [e,mix_one] using left.legal d)
  obtain ⟨t,lo,hi,e⟩ := edge hu
  simp [e,mix_apply,jw,jz]

private theorem full_round (pair : Pair s i j) (wz : w ≠ z)
    (first : PMF.pure w ∈ roundOperator s A) (second : PMF.pure z ∈ roundOperator s A)
    (edge : roundOperator s A ⊆ Public.segment (PMF.pure w) (PMF.pure z))
    (children : ∀ c, PMF.pure w ∈ A c → PMF.pure z ∈ A c →
      A c ⊆ Public.segment (PMF.pure w) (PMF.pure z) →
      Public.segment (PMF.pure w) (PMF.pure z) ⊆ A c) :
    Public.segment (PMF.pure w) (PMF.pure z) ⊆ roundOperator s A := by
  obtain ⟨x,y,xy,yw,xz⟩ := pair.orient wz
  obtain ⟨p,a,left⟩ := corner xy yw first
  obtain ⟨q,b,right⟩ := corner xy.symm xz second
  let c := Function.update a y (b y)
  have cx : c x = a x := by simp [c,xy.1]
  have cy : c y = b y := by simp [c]
  have sub := left.include_cell xy right cx cy
  have onEdge := sub.trans edge
  have rev : A c ⊆ Public.segment (PMF.pure z) (PMF.pure w) := onEdge.trans (reverse (Set.Subset.refl _))
  by_cases hw : PMF.pure w ∈ A c
  · by_cases hz : PMF.pure z ∈ A c
    · exact (children c hw hz onEdge).trans sub
    exact reverse (fill xy.symm wz.symm right left cy cx xz rev hz hw)
  by_cases hz : PMF.pure z ∈ A c
  · exact fill xy wz left right cx cy yw onEdge hw hz
  have mem := left.legal c
  exact cover (onEdge mem) (fill xy wz left right cx cy yw onEdge hw mem)
    (fill xy.symm wz.symm right left cy cx xz rev hz mem)

/-- This holds for arbitrary finite menus and any number of players. -/
theorem whole_edge (order : ExplicitOrder R) {G : Game R}
    (two : TwoActive G) (wz : w ≠ z)
    (first : PMF.pure w ∈ G.sequentialValues order)
    (second : PMF.pure z ∈ G.sequentialValues order)
    (edge : G.sequentialValues order ⊆ Public.segment (PMF.pure w) (PMF.pure z)) :
    G.sequentialValues order = Public.segment (PMF.pure w) (PMF.pure z) := by
  refine Set.Subset.antisymm edge ?_
  induction G with
  | leaf v =>
    rw [sequentialValues_leaf,Set.mem_singleton_iff] at first second
    have e := congrArg (fun u : PMF R => u w) (first.trans second.symm)
    simp [wz] at e
  | round sizes next ih =>
    obtain ⟨⟨a,b,rest⟩,sub⟩ := two
    obtain ⟨x,y,hxy⟩ := choose_pair wz rest
    rw [sequentialValues_round] at first second edge ⊢
    exact full_round hxy wz first second edge (fun c => ih c (sub c))

end KFOL.Rounds.Game.Filtering.Vertices
