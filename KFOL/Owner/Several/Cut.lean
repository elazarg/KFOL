module

public import KFOL.Owner.Several.Actions

/-! # Separating observations on a common-root semilattice

A cut reports a win above a fixed comparison value. Passing through a
letter whose constant loses gives a new cut. Earlier tests stay absorbed.
-/

@[expose] public section

namespace KFOL.Owner.Several

open FiniteBasis

variable {D M : Type*}

structure Cut (A : Ops D M) (r : M) where
  win : M → Prop
  root : ¬win r
  proj : ∀ x, win (A.f x r) ↔ win x
  join : ∀ x y, win (A.f (A.f x r) (A.f y r)) ↔ win x ∨ win y

theorem Paths.minor {A : Ops D M} (L : Paths A) (i : D) (r t : M) :
    A.h i r r t = A.f t r := by
  let l := L.laws i
  have h := l.K_root r (A.h i r t r)
  rw [l.h_root, l.terminal, l.K_root] at h
  rw [l.h_sym]
  exact h.symm

namespace Cut

variable {A : Ops D M} {r : M} (p : Cut A r)

/-- Distinct values in one fibre differ at some cut, in one direction. -/
theorem enough (L : Paths A) (j : D) {x y : M} (hx : A.f x r = x) (hy : A.f y r = y)
    (eq : ∀ p : Cut A r, p.win x ↔ p.win y) : x = y := by
  let l := L.laws j
  let _ := l.fiberSemilattice r
  let _ := l.fiberOrderBot r
  let cut (w : RootFiber A.f r) : Cut A r :=
    { win := fun z => ¬l.constant r z ≤ w
      root := by
        have h : l.constant r r = ⊥ := Subtype.ext (l.R1 _)
        simp [h]
      proj := by intro z; simp only [Laws.constant, l.R3]
      join := by
        intro a b
        have h : l.constant r (A.f (A.f a r) (A.f b r)) =
            l.constant r a ⊔ l.constant r b := by
          apply Subtype.ext
          exact l.root_preserve r (A.f a r) b
        rw [h, sup_le_iff, not_and_or] }
  have le : l.constant r x ≤ l.constant r y :=
    Classical.byContradiction fun h => (eq (cut (l.constant r y))).mp h le_rfl
  have ge : l.constant r y ≤ l.constant r x :=
    by_contra fun h => (eq (cut (l.constant r x))).mpr h le_rfl
  exact hx.symm.trans ((congrArg Subtype.val (le_antisymm le ge)).trans hy)

theorem fixed_join {x y : M} (hx : A.f x r = x) (hy : A.f y r = y) :
    p.win (A.f x y) ↔ p.win x ∨ p.win y := by
  simpa only [hx,hy] using p.join x y

theorem act_bound (L : Paths A) (i : D) (a b x : M) (h : p.win (A.action r i a b x)) :
    p.win (A.h i r a b) ∨ p.win x := by
  let l := L.laws i
  have he := l.F_contract r a b x
  simp only [l.R3, ← l.h_back, l.h_root, ← l.h_insert, l.root_preserve] at he
  have h1 := p.join (A.h i r a b) x
  rw [l.h_root] at h1
  apply h1.mp
  let z := A.f (A.h i r a b) (A.f x r)
  have h2 := p.join (A.action r i a b x) z
  have hz : A.f z r = z := l.root_preserve r _ _
  rw [hz] at h2
  have h3 := h2.mpr (.inl h)
  change p.win (A.f (A.f (A.h i r (A.f x a) b) r) z) at h3
  rw [l.h_root] at h3
  exact he ▸ h3

def after (L : Paths A) (i : D) (a b : M) (lose : ¬p.win (A.h i r a b)) : Cut A r where
  win x := p.win (A.action r i a b x)
  root := by simpa only [Ops.action, ← (L.laws i).h_insert] using lose
  proj x := by rw [L.act_fixed]
  join x y := by
    rw [L.act_join]
    exact p.fixed_join ((L.laws i).h_root _ _ _) ((L.laws i).h_root _ _ _)

def Absorbs (q : Option D) (t : M) : Prop :=
  ∀ x, p.win (A.test r q t x) ↔ p.win x

theorem persists (L : Paths A) {i : D} {a b : M} {lose : ¬p.win (A.h i r a b)}
    {q : Option D} {t : M} (ok : p.Absorbs q t) :
    (p.after L i a b lose).Absorbs q t := by
  intro x
  change p.win (A.action r i a b (A.test r q t x)) ↔ p.win (A.action r i a b x)
  rw [← ok, L.repeat_test, ok]

theorem absorbs_left (L : Paths A) {i : D} {a b : M} {lose : ¬p.win (A.h i r a b)} :
    (p.after L i a b lose).Absorbs none a :=
  fun x => iff_of_eq (congrArg p.win (L.act_left i r a b x))

theorem absorbs_right (L : Paths A) {i : D} {a b : M} {lose : ¬p.win (A.h i r a b)} :
    (p.after L i a b lose).Absorbs (some i) b :=
  fun x => iff_of_eq (congrArg p.win (L.act_right i r a b x))

theorem after_implies (L : Paths A) {i : D} {a b x : M} {lose : ¬p.win (A.h i r a b)}
    (h : (p.after L i a b lose).win x) : p.win x :=
  (p.act_bound L i a b x h).resolve_left lose

theorem capture (L : Paths A) {i : D} {a b : M} (ha : p.Absorbs none a)
    (hb : p.Absorbs (some i) b) (x : M) :
    p.win (A.action r i a b x) ↔ p.win x := by
  have h := (L.laws i).capture r a b x
  simp only [← (L.laws i).h_back] at h
  rw [← hb, ← ha, ← hb x, ← ha (A.test r (some i) b x)]
  simp only [Ops.test_none, Ops.test_some, Ops.action, (L.laws i).h_root]
  exact iff_of_eq (congrArg p.win h)

theorem amb_pass (L : Paths A) (i : D) {a : M} (ha : p.Absorbs none a) :
    p.Absorbs (some i) a := by
  intro x
  rw [← ha, ← ha x, L.diagonal i, L.act_right, ← L.diagonal i]

theorem safe (L : Paths A) (j : D) {q : Option D} {t : M} (h : p.Absorbs q t) :
    ¬p.win t := by
  have ht := mt (h r).mp p.root
  cases q with
  | none => simpa only [Ops.test_none, (L.laws j).R2, p.proj] using ht
  | some i =>
    let l := L.laws i
    simpa only [Ops.test_some, l.R1, L.minor, p.proj] using ht

end Cut
end KFOL.Owner.Several
