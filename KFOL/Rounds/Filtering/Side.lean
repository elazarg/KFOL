module

public import KFOL.Rounds.Filtering.Filter
public import KFOL.Rounds.Size.Nodes

/-! # Unions of equilibrium sets across a gap in one share

One simultaneous pair adds the option of a loss to the upper game.
A public choice between the result and the lower game now gives their
union. Each input game occurs once. A binary tree of such unions realizes
finite lists of lotteries without an additional equilibrium law.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Filtering
open GameTheory.Math.Probability PairGate Scalar Size
open GameTheory.Languages.Bridges.FOSGToEFG

universe u v
variable {R : Type u} {I : Type v} [DecidableEq R] [Fintype R] {i j k : R}

private theorem loss_or_match {p w : PMF R} {ij : i ≠ j} (ik : i ≠ k) (jk : j ≠ k)
    (hp : Positive i j p) (out : Outcome ij k p (PMF.pure k) w) :
    w = PMF.pure k ∨ w = p := by
  obtain ⟨μ,hn,rfl⟩ := out
  obtain ⟨row,col⟩ := best_responses hn
  have iz : weights (PMF.pure k) i = 0 := by simp [weights,ik]
  have jz : weights (PMF.pure k) j = 0 := by simp [weights,jk]
  simp only [iz,jz,avg,mul_zero,add_zero] at row col
  rcases row.lo.eq_or_lt with zero | pos
  · left
    apply weights_injective
    funext a
    rw [coordinate,← zero]
    unfold eval avg
    ring
  · right
    have cy := col.one (mul_pos pos hp.2)
    have rx := row.one (by simpa [cy] using hp.1)
    apply weights_injective
    funext a
    rw [coordinate,rx,cy]
    simp [eval,avg]

variable (order : ExplicitOrder R)

/-- The all-stay tuple leads to the upper game. All three exits lose. -/
theorem add_loss (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (H : Game R) (pos : ∀ p ∈ H.sequentialValues order, Positive i j p) :
    (gate i j H (.leaf k) (.leaf k) (.leaf k)).sequentialValues order =
      insert (PMF.pure k) (H.sequentialValues order) := by
  ext w
  rw [gate_values i j ij _ _ _ _ order _ _ _
    (sequentialValues_leaf k order) (sequentialValues_leaf k order) (sequentialValues_leaf k order)]
  constructor
  · rintro ⟨p,hp,out⟩
    rcases loss_or_match (ij := ij) ik jk (pos p hp) out with rfl|rfl
    · exact .inl rfl
    · exact .inr hp
  · rintro (rfl|hw)
    · obtain ⟨p,hp⟩ := H.sequentialValues_nonempty order
      exact ⟨p,hp,second ij ik jk _ _⟩
    · exact ⟨w,hw,first ij ik jk _ _⟩

/-- Union costs exactly five additional nodes, including the three leaves. -/
theorem union (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {L H : Game R} (hL : small L) (hH : small H)
    (lower : ∀ p ∈ L.sequentialValues order, 0 < weights p i)
    (upper : ∀ q ∈ H.sequentialValues order, Positive i j q)
    (gap : ∀ p ∈ L.sequentialValues order, ∀ q ∈ H.sequentialValues order,
      weights p i < weights q i) :
    ∃ G : Game R, small G ∧
      G.sequentialValues order = L.sequentialValues order ∪ H.sequentialValues order ∧
      nodes G = nodes L + nodes H + 5 := by
  let B := gate i j H (.leaf k) (.leaf k) (.leaf k)
  have law : B.sequentialValues order = insert (PMF.pure k) (H.sequentialValues order) :=
    add_loss order ij ik jk H upper
  have iz : weights (PMF.pure k) i = 0 := by simp [weights,ik]
  refine ⟨publicChoice i L B,small_choice i hL (small_gate i j hH trivial trivial trivial),?_,?_⟩
  · ext w
    constructor
    · intro hw
      obtain ⟨p,hp,q,hq,α,h0,h1,left,right,eq⟩ :=
        (sequentialValues_publicChoice_iff i L B order w).mp hw
      rw [law] at hq
      rcases hq with rfl|hq
      · have win := iz.trans_lt (lower p hp)
        have one : α = 1 := le_antisymm h1 (le_of_not_gt fun h => win.not_ge (right h))
        subst α
        rw [eq,mix_one]
        exact .inl hp
      · have win := gap p hp q hq
        have zero : α = 0 := le_antisymm (le_of_not_gt fun h => win.not_ge (left h)) h0
        subst α
        rw [eq,mix_zero]
        exact .inr hq
    · rintro (hw|hw)
      · have hk : PMF.pure k ∈ B.sequentialValues order := by rw [law]; exact .inl rfl
        exact keep order hw hk (iz.trans_lt (lower w hw)).le
      · obtain ⟨p,hp⟩ := L.sequentialValues_nonempty order
        have hb : w ∈ B.sequentialValues order := by rw [law]; exact .inr hw
        exact PairGate.right order hp hb (gap p hp w hw).le
  · rw [nodes_public]
    unfold B
    rw [nodes_gate ij,nodes_leaf]
    omega

/-- Every pair of listed tickets can be distinguished by a coordinate
positive throughout the list, with a second common positive coordinate. -/
def Separated (p : I → PMF R) : Prop :=
  ∀ a b, a ≠ b → ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    (∀ t, Positive i j (p t)) ∧ weights (p a) i ≠ weights (p b) i

/-- Each ticket occurs once. For m tickets, the additional cost is 5(m-1). -/
theorem side_game {p : I → PMF R} (sep : Separated p) (tickets : I → Game R)
    (sm : ∀ t, small (tickets t)) (law : ∀ t, (tickets t).sequentialValues order = {p t})
    (S : Finset I) (ne : S.Nonempty) :
    ∃ G : Game R, small G ∧ G.sequentialValues order = p '' (S : Set I) ∧
      nodes G + 5 = ∑ t ∈ S, (nodes (tickets t) + 5) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases two : 1 < S.card
    case neg =>
      have one : S.card = 1 := by have := ne.card_pos; omega
      obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp one
      exact ⟨tickets t,sm t,by simp [law],by simp⟩
    obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp two
    obtain ⟨i,j,k,ij,ik,jk,pos,diff⟩ := sep a b ab
    have pair : ∃ x ∈ S, ∃ y ∈ S, weights (p x) i < weights (p y) i := by
      rcases lt_or_gt_of_ne diff with lt|gt
      · exact ⟨a,ha,b,hb,lt⟩
      · exact ⟨b,hb,a,ha,gt⟩
    obtain ⟨x,hx,y,hy,lt⟩ := pair
    let low (t : I) := weights (p t) i < weights (p y) i
    let A := S.filter low
    let B := S.filter fun t => ¬ low t
    have xin : x ∈ A := Finset.mem_filter.mpr ⟨hx,lt⟩
    have yin : y ∈ B := Finset.mem_filter.mpr ⟨hy,lt_irrefl _⟩
    have subA : A ⊂ S := ⟨Finset.filter_subset _ _,fun h => (Finset.mem_filter.mp yin).2
      (Finset.mem_filter.mp (h hy)).2⟩
    have subB : B ⊂ S := ⟨Finset.filter_subset _ _,fun h => (Finset.mem_filter.mp (h hx)).2 lt⟩
    obtain ⟨L,hL,lawL,costL⟩ := ih A subA ⟨x,xin⟩
    obtain ⟨H,hH,lawH,costH⟩ := ih B subB ⟨y,yin⟩
    have lower : ∀ q ∈ L.sequentialValues order, 0 < weights q i := by
      rw [lawL]
      rintro _ ⟨t,_,rfl⟩
      exact (pos t).1
    have upper : ∀ q ∈ H.sequentialValues order, Positive i j q := by
      rw [lawH]
      rintro _ ⟨t,_,rfl⟩
      exact pos t
    have gap : ∀ q ∈ L.sequentialValues order, ∀ r ∈ H.sequentialValues order,
        weights q i < weights r i := by
      rw [lawL,lawH]
      rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
      exact lt_of_lt_of_le (Finset.mem_filter.mp hs).2
        (le_of_not_gt (Finset.mem_filter.mp ht).2)
    obtain ⟨G,hG,values,cost⟩ := union order ij ik jk hL hH lower upper gap
    refine ⟨G,hG,?_,?_⟩
    · have partition : A ∪ B = S := Finset.filter_union_filter_not_eq _ _
      rw [values,lawL,lawH,← Set.image_union,← Finset.coe_union,partition]
    · have total : ∑ t ∈ A, (nodes (tickets t) + 5) + ∑ t ∈ B, (nodes (tickets t) + 5) =
          ∑ t ∈ S, (nodes (tickets t) + 5) := Finset.sum_filter_add_sum_filter_not _ _ _
      omega

end KFOL.Rounds.Game.Filtering
