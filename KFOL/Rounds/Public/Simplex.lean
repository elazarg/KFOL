module

public import KFOL.Rounds.Public.Boundary
public import KFOL.Rounds.Public.Nonconvex
public import KFOL.Rounds.Scalar.Distribution

/-! # Public trees realizing the boundary and the filled simplex -/
@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Public
open GameTheory.Math.Probability
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]
variable (order : ExplicitOrder R)

def Edge (a b : R) (p : PMF R) : Prop :=
  ∀ x, x ≠ a → x ≠ b → weights p x = 0

omit [Fintype R] [DecidableEq R] in
theorem segment_iff {a b : R} (ne : a ≠ b) (p : PMF R) :
    p ∈ segment (PMF.pure a) (PMF.pure b) ↔ Edge a b p := by
  constructor
  · rintro ⟨t,h0,h1,rfl⟩ x xa xb
    simp [weights,xa,xb]
  · intro h
    exact ⟨_,_,_,Scalar.eq_distribution a b ne p fun x xa xb =>
      ((ENNReal.toReal_eq_zero_iff _).mp (h x xa xb)).resolve_right (p.apply_ne_top x)⟩

theorem fork {a b c : R} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (p : PMF R) :
    p ∈ (nonconvexTree a b c).sequentialValues order ↔ Edge a b p ∨ Edge b c p := by
  rw [example_values a b c ab ac bc order,Set.mem_union,segment_iff ab,segment_iff bc]

/-- Split off coordinate i along a tied edge. The residual loses i and
acquires no new support. The endpoint case needs only a losing left law. -/
theorem split_edge {G H : Game R} {b i : R} (bi : b ≠ i) (p : PMF R)
    (lose : ∃ q ∈ G.sequentialValues order, weights q b = 0)
    (left : ∀ q : PMF R, weights q i = 0 → (∀ x, weights p x = 0 → weights q x = 0) →
      q ∈ G.sequentialValues order)
    (right : ∀ v : PMF R, Edge b i v → weights v b = weights p b →
      v ∈ H.sequentialValues order) :
    p ∈ (publicChoice b G H).sequentialValues order := by
  by_cases edge : Edge b i p
  · obtain ⟨q,hq,e⟩ := lose
    exact PairGate.right order hq (right p edge rfl) (e.le.trans ENNReal.toReal_nonneg)
  let v := Scalar.distribution b i (weights p b) ENNReal.toReal_nonneg (pmf_toReal_apply_le_one p b)
  have vb : weights v b = weights p b := Scalar.distribution_a b i bi _ _ _
  have ve : Edge b i v := (segment_iff bi v).mp ⟨_,_,_,rfl⟩
  have lt : weights p i < weights v i := by
    by_contra! le
    have all (x : R) : weights v x ≤ weights p x := by
      by_cases xb : x = b
      · subst x; exact vb.le
      by_cases xi : x = i
      · subst x; exact le
      rw [ve x xb xi]; exact ENNReal.toReal_nonneg
    have eq : p = v := by
      apply weights_injective
      funext x
      apply le_antisymm _ (all x)
      by_contra! gt
      have := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => all j) ⟨x,Finset.mem_univ _,gt⟩
      rw [total,total] at this
      exact lt_irrefl _ this
    exact edge (eq ▸ ve)
  let t := weights p i / (weights v i - weights p i)
  have ht : 0 ≤ t := div_nonneg ENNReal.toReal_nonneg (sub_pos.mpr lt).le
  let z (x : R) := weights p x + t * (weights p x - weights v x)
  have zi : z i = 0 := by
    unfold z t
    field_simp [sub_pos.mpr lt]
    ring
  have zb : z b = weights p b := by simp [z,vb]
  have valid : z ∈ simplexWeights R := by
    apply mem_simplexWeights.mpr
    constructor
    · intro x
      by_cases xb : x = b
      · rw [xb,zb]; exact ENNReal.toReal_nonneg
      by_cases xi : x = i
      · rw [xi,zi]
      unfold z
      rw [ve x xb xi,sub_zero]
      exact add_nonneg ENNReal.toReal_nonneg (mul_nonneg ht ENNReal.toReal_nonneg)
    · simp only [z,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,total]
      ring
  let q := PMF.ofSimplex valid
  have eq : weights q = z := PMF.ofSimplex_toReal valid
  have hq : q ∈ G.sequentialValues order := by
    apply left q (by rw [eq,zi])
    intro x hx
    rw [eq]
    by_cases xb : x = b
    · rw [xb,zb,← xb,hx]
    by_cases xi : x = i
    · rw [xi,zi]
    simp [z,hx,ve x xb xi]
  have tie : weights q b = weights v b := by rw [eq,zb,vb]
  have pos : 0 < 1+t := by linarith
  refine (sequentialValues_publicChoice_iff b G H order p).mpr
    ⟨q,hq,v,right v ve vb,1/(1+t),by positivity,(div_le_one pos).mpr (by linarith),
      fun _ => tie.ge,fun _ => tie.le,?_⟩
  apply weights_injective
  funext x
  simp only [weights,mix_apply_toReal]
  change weights p x = _ * weights q x + _ * weights v x
  rw [eq]
  unfold z
  field_simp
  ring

/-- The exact support restriction on a boundary game over a subalphabet. -/
def Rim (S : Finset R) (p : PMF R) : Prop :=
  (∀ x, x ∉ S → weights p x = 0) ∧ ∃ x ∈ S, weights p x = 0

def Realizes (S : Finset R) (G : Game R) : Prop :=
  ∀ p, p ∈ G.sequentialValues order ↔ Rim S p


theorem triangle {a b c : R} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Realizes order {a,b,c} (publicChoice b (nonconvexTree a b c) (.leaf a)) := by
  let T := nonconvexTree a b c
  have ha : PMF.pure a ∈ (Game.leaf a).sequentialValues order := by
    rw [sequentialValues_leaf]; rfl
  have az : weights (PMF.pure a) b = 0 := by simp [weights,ab.symm]
  intro p
  constructor
  · intro mem
    obtain ⟨q,hq,r,hr,t,h0,h1,_,pr,e⟩ :=
      (sequentialValues_publicChoice_iff b T (.leaf a) order p).mp mem
    rw [sequentialValues_leaf,Set.mem_singleton_iff] at hr
    subst r
    have f := (fork order ab ac bc q).mp hq
    have mass (x : R) :
        weights p x = t * weights q x + (1-t) * weights (PMF.pure a) x := by
      rw [e]; exact mix_apply_toReal _ _ _ _ _ _
    constructor
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
      have z : weights q x = 0 := f.elim (fun h => h x hx.1 hx.2.1)
        (fun h => h x hx.2.1 hx.2.2)
      rw [mass,z]; simp [weights,hx.1]
    rcases h1.eq_or_lt with ht | ht
    · have eq : p = q := by simpa only [ht,mix_one] using e
      rw [eq]
      rcases f with h|h
      · exact ⟨c,by simp,h c ac.symm bc.symm⟩
      · exact ⟨a,by simp,h a ab ac⟩
    have z : weights q b = 0 := le_antisymm ((pr ht).trans az.le) ENNReal.toReal_nonneg
    exact ⟨b,by simp,by rw [mass,z,az]; ring⟩
  · rintro ⟨out,x,hx,hz⟩
    have keep (h : Edge a b p ∨ Edge b c p) :
        p ∈ (publicChoice b T (.leaf a)).sequentialValues order :=
      PairGate.keep order ((fork order ab ac bc p).mpr h) ha
        (az.le.trans ENNReal.toReal_nonneg)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · apply keep; right
      intro y yb yc
      by_cases yx : y = x
      · exact yx ▸ hz
      exact out y (by simp [yx,yb,yc])
    · have h : Edge c a p := by
        intro y yc ya
        by_cases yx : y = x
        · exact yx ▸ hz
        exact out y (by simp [yx,yc,ya])
      obtain ⟨t,h0,h1,e⟩ := (segment_iff ac.symm p).mpr h
      have hc := (fork order ab ac bc (PMF.pure c)).mpr
        (Or.inr (fun y _ yc => by simp [weights,yc]))
      exact (sequentialValues_publicChoice_iff x T (.leaf a) order p).mpr
        ⟨_,hc,_,ha,t,h0,h1,by simp [ab.symm,bc],by simp [ab.symm,bc],e⟩
    · apply keep; left
      intro y ya yb
      by_cases yx : y = x
      · exact yx ▸ hz
      exact out y (by simp [yx,ya,yb])

variable {S : Finset R} {G : Game R} {a b x : R}

theorem Realizes.lose (h : Realizes order S G) (ha : a ∈ S) (hb : b ∈ S) (ab : a ≠ b) :
    ∃ q ∈ G.sequentialValues order, weights q b = 0 := by
  have z : weights (PMF.pure a) b = 0 := by simp [weights,ab.symm]
  refine ⟨_,(h _).mpr ⟨?_,b,hb,z⟩,z⟩
  intro y hy
  have ya : y ≠ a := fun e => hy (e.symm ▸ ha)
  simp [weights,ya]

/-- Add a new vertex without ever introducing the full support. -/
theorem Realizes.add (h : Realizes order S G) (ha : a ∈ S) (hb : b ∈ S)
    (ab : a ≠ b) (hx : x ∉ S) :
    Realizes order (insert x S) (publicChoice b G (nonconvexTree a b x)) := by
  have ax : a ≠ x := fun e => hx (e ▸ ha)
  have bx : b ≠ x := fun e => hx (e ▸ hb)
  let T := nonconvexTree a b x
  intro p
  constructor
  · intro mem
    obtain ⟨q,hq,r,hr,t,h0,h1,pr,_,e⟩ :=
      (sequentialValues_publicChoice_iff b G T order p).mp mem
    obtain ⟨out,y,hy,z⟩ := (h q).mp hq
    have f := (fork order ab ax bx r).mp hr
    have mass (i : R) : weights p i = t * weights q i + (1-t) * weights r i := by
      rw [e]; exact mix_apply_toReal _ _ _ _ _ _
    constructor
    · intro i hi
      simp only [Finset.mem_insert,not_or] at hi
      have ia : i ≠ a := fun e => hi.2 (e.symm ▸ ha)
      have ib : i ≠ b := fun e => hi.2 (e.symm ▸ hb)
      have rz : weights r i = 0 := f.elim (fun g => g i ia ib) (fun g => g i ib hi.1)
      rw [mass,out i hi.2,rz]; ring
    rcases f with l|l
    · exact ⟨x,by simp,by rw [mass,out x hx,l x ax.symm bx.symm]; ring⟩
    rcases h0.eq_or_lt with ht | ht
    · exact ⟨a,Finset.mem_insert_of_mem ha,by rw [mass,← ht,l a ab ax]; ring⟩
    have rz : weights r y = 0 := by
      by_cases yb : y = b
      · subst y
        exact le_antisymm ((pr ht).trans z.le) ENNReal.toReal_nonneg
      exact l y yb (fun e => hx (e ▸ hy))
    exact ⟨y,Finset.mem_insert_of_mem hy,by rw [mass,z,rz]; ring⟩
  · rintro ⟨out,y,hy,z⟩
    have lose := h.lose order ha hb ab
    rcases Finset.mem_insert.mp hy with rfl|old
    · apply split_edge order ab.symm p lose
      · intro q qa sub
        refine (h q).mpr ⟨?_,a,ha,qa⟩
        intro i hi
        by_cases iy : i = y
        · exact sub i (iy ▸ z)
        exact sub i (out i (by simp [iy,hi]))
      · exact fun v ve _ => (fork order ab ax bx v).mpr (Or.inl (fun i ia ib => ve i ib ia))
    · apply split_edge order bx p lose
      · intro q qx sub
        refine (h q).mpr ⟨?_,y,old,sub y z⟩
        intro i hi
        by_cases ix : i = x
        · exact ix ▸ qx
        exact sub i (out i (by simp [ix,hi]))
      · exact fun v ve _ => (fork order ab ax bx v).mpr (Or.inr ve)


theorem rim_tree {c : R} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (T : Finset R) :
    ∃ g : Strategic.Tree R, Realizes order (T ∪ {a,b,c}) (publicTree g) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.empty_union]
    exact ⟨.node b (.node a (.node c (.leaf a) (.leaf b)) (.leaf c)) (.leaf a),
      triangle order ab ac bc⟩
  | @insert y T _ ih =>
    rw [Finset.insert_union]
    obtain ⟨g,hg⟩ := ih
    by_cases hy : y ∈ T ∪ ({a,b,c} : Finset R)
    · rw [Finset.insert_eq_of_mem hy]; exact ⟨g,hg⟩
    exact ⟨.node b g (.node a (.node y (.leaf a) (.leaf b)) (.leaf y)),
      hg.add order (by simp) (by simp) ab hy⟩

theorem filled {c : R} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : Realizes order Finset.univ G) :
    (publicChoice b G G).sequentialValues order = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  apply split_edge order ab.symm p (h.lose order (Finset.mem_univ _) (Finset.mem_univ _) ab)
  · exact fun q z _ => (h q).mpr ⟨by simp,a,Finset.mem_univ _,z⟩
  · exact fun v edge _ => (h v).mpr ⟨by simp,c,Finset.mem_univ _,edge c bc.symm ac.symm⟩

/-- One pair of actual public trees fools every observer simultaneously,
even if the experiment can repeat the component independently. -/
theorem public_insufficient (K : 3 ≤ Fintype.card R) :
    ∃ g h : Strategic.Tree R,
      (publicTree g).sequentialValues order = Set.univ ∧
      (publicTree h).sequentialValues order = {p | ∃ i, weights p i = 0} ∧
      (publicTree g).sequentialValues order ≠ (publicTree h).sequentialValues order ∧
      ∀ F : Game R → Game R, Tests F →
        possibleWinners ((F (publicTree g)).sequentialValues order) =
          possibleWinners ((F (publicTree h)).sequentialValues order) := by
  have pos : 0 < Fintype.card R := by omega
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp pos
  have many : 1 < (Finset.univ.erase c).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]; omega
  obtain ⟨a,b,ha,hb,ab⟩ := Finset.one_lt_card_iff.mp many
  have ac := (Finset.mem_erase.mp ha).1
  have bc := (Finset.mem_erase.mp hb).1
  obtain ⟨h,rim⟩ := rim_tree order ab ac bc Finset.univ
  rw [Finset.union_eq_left.mpr (Finset.subset_univ _)] at rim
  let g := Strategic.Tree.node b h h
  have full : (publicTree g).sequentialValues order = Set.univ := filled order ab ac bc rim
  have bd : (publicTree h).sequentialValues order = {p | ∃ i, weights p i = 0} := by
    ext p
    simp [rim p,Rim]
  refine ⟨g,h,full,bd,?_,?_⟩
  · rw [full,bd]
    let f (_ : R) : ℝ := 1 / Fintype.card R
    have valid : f ∈ simplexWeights R := by
      apply mem_simplexWeights.mpr
      exact ⟨fun _ => by unfold f; positivity,by simp [f,ne_of_gt pos]⟩
    intro eq
    have mem : PMF.ofSimplex valid ∈ (Set.univ : Set (PMF R)) := Set.mem_univ _
    rw [eq] at mem
    obtain ⟨i,z⟩ := mem
    have eqf : weights (PMF.ofSimplex valid) = f := PMF.ofSimplex_toReal valid
    rw [eqf] at z
    exact (show 0 < f i by unfold f; positivity).ne' z
  have cover : Covers ((publicTree g).sequentialValues order)
      ((publicTree h).sequentialValues order) := by
    rw [full,bd]
    refine ⟨Set.subset_univ _,?_⟩
    intro p _ miss
    let U := ⋂ i : R, {z : R → ℝ | 0 < z i}
    refine ⟨U,isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i)),
      Set.mem_iInter.mpr fun i => lt_of_le_of_ne ENNReal.toReal_nonneg
        (fun e => miss ⟨i,e.symm⟩),?_⟩
    intro z hz mass
    have valid : z ∈ simplexWeights R := mem_simplexWeights.mpr
      ⟨fun i => le_of_lt (Set.mem_iInter.mp hz i),mass⟩
    exact ⟨PMF.ofSimplex valid,Set.mem_univ _,PMF.ofSimplex_toReal valid⟩
  intro F test
  have two : 1 < Fintype.card R := by omega
  exact (cover.tests order two test).winners two (compact_sequentialValues _ order)

end KFOL.Rounds.Game.Public
