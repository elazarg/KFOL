module

public import KFOL.Rounds.Size.VertexLower

/-! # Counting forced laws with arbitrarily many free public choices

After pruning, a node is either a leaf labelled by the winner or a
four-way branch labelled by its two movers. Prefix words over this
finite alphabet therefore suffice to encode all forced laws.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size
open PairGate
open GameTheory.Languages.Bridges.FOSGToEFG

universe u v
variable {R : Type u} [Fintype R] [DecidableEq R]

namespace Counting

abbrev Label (R : Type u) := R ⊕ (R × R)

inductive Word : Game R → List (Label R) → Prop where
  | leaf (x : R) : Word (.leaf x) [.inl x]
  | node (i j : R) {G L T B : Game R} {g l r b : List (Label R)}
      (hg : Word G g) (hl : Word L l) (ht : Word T r) (hb : Word B b) :
      Word (gate i j G L T B) (.inr (i,j) :: (g ++ l ++ r ++ b))

omit [Fintype R] in
theorem Word.read {G H : Game R} {a b u v : List (Label R)}
    (ha : Word G a) (hb : Word H b) (e : a ++ u = b ++ v) : G = H ∧ u = v := by
  induction ha generalizing H b u v with
  | leaf x =>
    cases hb with
    | leaf y =>
      simp only [List.cons_append,List.nil_append,List.cons.injEq,Sum.inl.injEq] at e
      exact ⟨congrArg Game.leaf e.1,e.2⟩
    | node => simp at e
  | node i j _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    cases hb with
    | leaf => simp at e
    | node i' j' a b c d =>
      simp only [List.cons_append,List.cons.injEq,Sum.inr.injEq,Prod.mk.injEq,
        List.append_assoc] at e
      obtain ⟨⟨rfl,rfl⟩,e⟩ := e
      obtain ⟨rfl,e⟩ := ih₁ a e
      obtain ⟨rfl,e⟩ := ih₂ b e
      obtain ⟨rfl,e⟩ := ih₃ c e
      obtain ⟨rfl,e⟩ := ih₄ d e
      exact ⟨rfl,e⟩

theorem encode {G : Game R} {p : PMF R} (h : Reduced G p) :
    ∃ a : List (Label R), Word G a ∧ a.length = nodes G := by
  induction h with
  | leaf x => exact ⟨_,.leaf x,rfl⟩
  | node ij _ _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    obtain ⟨g,hg,eg⟩ := ih₁
    obtain ⟨l,hl,el⟩ := ih₂
    obtain ⟨r,hr,er⟩ := ih₃
    obtain ⟨b,hb,eb⟩ := ih₄
    refine ⟨_,.node _ _ hg hl hr hb,?_⟩
    rw [nodes_gate ij]
    simp only [List.length_cons,List.length_append,eg,el,er,eb]
    omega

def pad {A : Type u} (n : ℕ) (l : List A) (i : Fin n) := l[i.val]?

theorem pad_injective {A : Type u} {n : ℕ} {a b : List A}
    (ha : a.length ≤ n) (hb : b.length ≤ n) (e : pad n a = pad n b) : a = b := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · exact congrFun e ⟨i,hi⟩
  rw [List.getElem?_eq_none (by omega : a.length ≤ i),
    List.getElem?_eq_none (by omega : b.length ≤ i)]

private theorem code (order : ExplicitOrder R) {p : PMF R} {n : ℕ}
    (h : ∃ G : Game R, small G ∧ pairs G ≤ n ∧ G.sequentialValues order = {p}) :
    ∃ a : List (Label R), a.length ≤ 4*n+1 ∧
      ∃ H : Game R, Word H a ∧ H.sequentialValues order = {p} := by
  obtain ⟨G,small,cost,e⟩ := h
  obtain ⟨q,hq,H,r,k⟩ := prune order small
  rw [e,Set.mem_singleton_iff] at hq
  subst q
  obtain ⟨a,w,eq⟩ := encode r
  exact ⟨a,by rw [eq,r.size]; omega,H,w,r.unique order⟩

/-- A finite family of distinct laws forced with at most n simultaneous
nodes has cardinality at most (K + K² + 1)^(4n+1). -/
theorem forced (order : ExplicitOrder R) {A : Type v} [Fintype A]
    {n : ℕ} (p : A → PMF R) (inj : Function.Injective p)
    (h : ∀ a, ∃ G : Game R, small G ∧ pairs G ≤ n ∧ G.sequentialValues order = {p a}) :
    Fintype.card A ≤ (Fintype.card R + Fintype.card R * Fintype.card R + 1)^(4*n+1) := by
  choose w len tree using fun a => code order (h a)
  let label := fun a => pad (4*n+1) (w a)
  have unique : Function.Injective label := by
    intro a b e
    have eq := pad_injective (len a) (len b) e
    obtain ⟨G,u,g⟩ := tree a
    obtain ⟨H,v,h⟩ := tree b
    have E : G = H := (u.read (u := []) (v := []) v (by simpa using eq)).1
    apply inj
    rw [E,h] at g
    exact (Set.singleton_eq_singleton_iff.mp g).symm
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Label,
    Fintype.card_sum,Fintype.card_prod] using Fintype.card_le_of_injective label unique

end Counting
end KFOL.Rounds.Game.Size
