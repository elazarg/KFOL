module

public import KFOL.Rounds.Filtering.Corner
public import Mathlib.Order.Interval.Set.Infinite

/-! # Crossing two selections of continuation laws

Retain a row witnessing the first certain winner and a column
witnessing the second. Their intersection either yields a line
segment at the root or inherits the two vertices. Every law in
that cell can be obtained at the root.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering.Vertices
open GameTheory GameTheory.Math.Probability

universe u
variable {R : Type u} {s : R → ℕ} {i j w z : R}

/-- A nontrivial closed segment with given first endpoint. -/
def StartsSegment (S : Set (PMF R)) (x : PMF R) :=
  ∃ y : PMF R, y ≠ x ∧ ∀ (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1), mix t lo hi x y ∈ S

theorem StartsSegment.mono {S T : Set (PMF R)} {x : PMF R}
    (h : StartsSegment S x) (le : S ⊆ T) : StartsSegment T x := by
  obtain ⟨y,ne,all⟩ := h
  exact ⟨y,ne,fun t lo hi => le (all t lo hi)⟩

theorem StartsSegment.infinite {S : Set (PMF R)} {x : PMF R}
    (h : StartsSegment S x) : S.Infinite := by
  obtain ⟨y,ne,all⟩ := h
  have diff : ∃ r, (x r).toReal ≠ (y r).toReal := by
    by_contra! eq
    apply ne
    ext r
    exact (ENNReal.toReal_eq_toReal_iff' (y.apply_ne_top r) (x.apply_ne_top r)).mp (eq r).symm
  obtain ⟨r,hr⟩ := diff
  let f (t : Set.Icc (0:ℝ) 1) := mix t.val t.property.1 t.property.2 x y
  have inj : Function.Injective f := by
    intro a b e
    have eq := congrArg (fun p : PMF R => (p r).toReal) e
    simp only [f,mix_apply_toReal] at eq
    apply Subtype.ext
    apply mul_right_cancel₀ (sub_ne_zero.mpr hr)
    linarith
  let : Infinite (Set.Icc (0:ℝ) 1) := Set.Icc.infinite zero_lt_one
  exact Set.infinite_of_injective_forall_mem inj (fun t => all _ t.property.1 t.property.2)

variable [Fintype R] [DecidableEq R]
variable {A : Cell s → Set (PMF R)} {p q : Cell s → PMF R} {a b d : Cell s}

theorem Corner.line (pair : Pair s i j)
    (left : Corner A i j w p a) (right : Corner A j i z q b)
    (di : d i = a i) (dj : d j = b j) :
    Public.segment (PMF.pure w) (p d) ⊆ roundOperator s A := by
  let f (c : Cell s) := if c j = b j ∧ c i ≠ a i then q c else p c
  have legal (c) : f c ∈ A c := by
    unfold f; split
    · exact right.legal c
    · exact left.legal c
  have keep (c : Cell s) (hc : c i = a i) : f c = p c := by simp [f,hc]
  have zero (c : Cell s) (hc : c i = a i) : f c j = 0 := by rw [keep c hc]; exact left.zero c hc
  have value : f a = PMF.pure w := (keep a rfl).trans left.win
  have one : Best f (point a) := by
    apply point_best pair
    · intro c jc
      rw [keep a rfl]
      by_cases e : c j = b j ∧ c i ≠ a i
      · rw [show f c = q c from ite_eq_left e,right.zero c e.1,ENNReal.toReal_zero]
        exact ENNReal.toReal_nonneg
      rw [show f c = p c from ite_eq_right e]
      exact left.optimal c jc
    · intro c ic
      rw [zero c ic,ENNReal.toReal_zero]; exact ENNReal.toReal_nonneg
  have two : Best f (point d) := by
    apply point_best pair
    · intro c jc
      by_cases same : c i = a i
      · rw [pair.cell_eq (same.trans di.symm) jc]
      have eq := jc.trans dj
      rw [show f c = q c from ite_eq_left ⟨eq,same⟩,right.zero c eq,ENNReal.toReal_zero]
      exact ENNReal.toReal_nonneg
    · intro c ic
      rw [zero c (ic.trans di),ENNReal.toReal_zero]; exact ENNReal.toReal_nonneg
  rintro _ ⟨t,lo,hi,rfl⟩
  rw [← value,← keep d di]
  exact along_row pair legal di.symm one two t lo hi

theorem Corner.cross (pair : Pair s i j)
    (left : Corner A i j w p a) (right : Corner A j i z q b)
    (di : d i = a i) (dj : d j = b j) :
    StartsSegment (roundOperator s A) (PMF.pure w) ∨ PMF.pure w ∈ A d := by
  by_cases eq : p d = PMF.pure w
  · exact .inr (eq ▸ left.legal d)
  exact .inl ⟨p d,eq,fun t lo hi => left.line pair right di dj ⟨t,lo,hi,rfl⟩⟩

/-- Away from the winning cell we can change the intersection
to any law keeping the column player indifferent. -/
theorem Corner.extend (pair : Pair s i j)
    (left : Corner A i j w p a) (right : Corner A j i z q b)
    (di : d i = a i) (dj : d j = b j) (ne : a ≠ d)
    {u : PMF R} (member : u ∈ A d) (zero : u j = 0) :
    Public.segment (PMF.pure w) u ⊆ roundOperator s A := by
  classical
  let f := Function.update p d u
  have same (c) (h : c ≠ d) : f c = p c := Function.update_of_ne h _ _
  have alt : Corner A i j w f a := by
    refine ⟨?_,(same a ne).trans left.win,?_,?_⟩
    · intro c
      by_cases eq : c = d
      · subst c; simpa [f] using member
      rw [same c eq]; exact left.legal c
    · intro c row
      by_cases eq : c = d
      · subst c; simpa [f] using zero
      rw [same c eq]; exact left.zero c row
    · intro c col
      have diff : c ≠ d := fun e => ne (pair.cell_eq di.symm (e ▸ col : d j = a j).symm)
      rw [same c diff,same a ne]
      exact left.optimal c col
  simpa [f] using alt.line pair right di dj

/-- Leave the intersection free. All unilateral departures from that
cell award zero to the deviator. -/
theorem Corner.include_cell (pair : Pair s i j)
    (left : Corner A i j w p a) (right : Corner A j i z q b)
    (di : d i = a i) (dj : d j = b j) : A d ⊆ roundOperator s A := by
  classical
  intro v hv
  let f (c : Cell s) := if c = d then v else if c i = d i then p c else q c
  have legal (c) : f c ∈ A c := by
    by_cases same : c = d
    · subst c; simpa [f] using hv
    simp only [f,ite_eq_right same]
    split
    · exact left.legal c
    · exact right.legal c
  have best : Best f (point d) := by
    apply point_best pair
    · intro c jc
      by_cases same : c = d
      · subst c; exact le_rfl
      have diff : c i ≠ d i := fun e => same (pair.cell_eq e jc)
      rw [show f c = q c by simp [f,same,diff],right.zero c (jc.trans dj),
        ENNReal.toReal_zero]
      exact ENNReal.toReal_nonneg
    · intro c ic
      by_cases same : c = d
      · subst c; exact le_rfl
      rw [show f c = p c by simp [f,same,ic],left.zero c (ic.trans di),ENNReal.toReal_zero]
      exact ENNReal.toReal_nonneg
  refine ⟨f,legal,point d,(best_iff _ _).mpr best,?_⟩
  change v = play f (point d)
  rw [play_point]
  simp [f]

end KFOL.Rounds.Game.Filtering.Vertices
