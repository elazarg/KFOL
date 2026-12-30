module

public import KFOL.Owner.Basis.Seven

/-! # Combining the six non-unary identities

Use a single root r across the six pairs. The remaining eighteen
variables are disjoint. At a fixed root, reset can put the pairs in
one equation, provided we first derive the two unit rules.
-/

@[expose] public section

namespace KFOL.Owner.FiniteBasis.Two

universe u

variable {M : Type u} (f : M → M → M) (h : M → M → M → M)

/-- Right-associated product of the left sides of B2 through B7. -/
def lhs (r : M) (v : Fin 18 → M) : M :=
  let l₂ := h r (v 0) (v 0)
  let l₃ := h r (f (v 3) (v 1)) (f (v 4) (v 2))
  let l₄ := f (h (v 5) (v 7) (v 6)) r
  let l₅ := h r (f (f (f (v 10) r) (f (v 11) r)) (v 8)) (v 9)
  let l₆ := h r (f (v 13) r) (v 12)
  let l₇ := h r (h r (h (v 14) (v 16) (v 15)) (v 15)) (v 17)
  f l₂ (f l₃ (f l₄ (f l₅ (f l₆ l₇))))

/-- Right-associated product of the right sides of B2 through B7. -/
def rhs (r : M) (v : Fin 18 → M) : M :=
  let join := fun x y => f (f x r) (f y r)
  let r₂ := f (v 0) r
  let r₃ := join (h r (v 2) (f (v 3) (v 1))) (h r (f (v 4) (v 2)) (v 1))
  let r₄ := f (f (h r (v 7) (v 6)) (v 5)) r
  let r₅ := join (h r (f (v 10) (v 8)) (v 9)) (h r (f (v 11) (v 8)) (v 9))
  let r₆ := f (v 12) (h r (v 13) (v 12))
  let r₇ := h r (h r (h (v 14) (v 16) (v 17)) (v 15)) (v 17)
  f r₂ (f r₃ (f r₄ (f r₅ (f r₆ r₇))))

/-- A reset and a guard on the path to r. -/
def anchor (r x y a b : M) : M := f x (h (f y r) a b)

def Combined : Prop :=
  ∀ (s : M) (v : Fin 18 → M) (r x y a b : M),
   f (lhs f h s v) (anchor f h r x y a b) =
     f (f (anchor f h r x y a b) r) (f (rhs f h s v) r)

variable {f h}

/-- The six laws make the products agree term by term. -/
theorem products (L : Nine.Laws f h) (r : M) (v : Fin 18 → M) :
    lhs f h r v = rhs f h r v := by
  have split := L.split r (v 1) (v 2) (v 3) (v 4)
  rw [L.sym r (f (v 3) (v 1)) (v 2), L.sym r (v 1) (f (v 4) (v 2))] at split
  have swap := L.exchange r (v 16) (v 14) (v 15) (v 17)
  rw [← L.collapse, L.sym r (v 17)] at swap
  unfold lhs rhs
  dsimp only
  rw [L.minor r (v 0), split, L.reroot r (v 5) (v 6) (v 7),
    L.join r (v 8) (v 9) (v 10) (v 11), L.project r (v 12) (v 13), swap]

theorem combined (L : Nine.Laws f h) : Combined f h := by
  intro s v r x y a b
  have hc := L.fiber (L.repeat_right y r) (L.closed (f y r) a b)
  have ha : f (anchor f h r x y a b) r = anchor f h r x y a b :=
    L.fiber hc (L.repeat_right x _)
  rw [products L, ha]
  simpa only [ha] using L.to_ten.left_comm (rhs f h s v) (anchor f h r x y a b) r

/-- Isolating one factor needs only the two unit laws at its root. -/
theorem separate
    (idem : ∀ x, f x x = x) (diag : ∀ x, h x x x = x)
    (C : Combined f h) : Nine.Laws f h := by
  have base (u r x y a b : M) :
      f u (anchor f h r x y a b) = f (f (anchor f h r x y a b) r) (f u r) := by
    simpa only [lhs, rhs, idem, diag] using C u (fun _ => u) r x y a b
  have project (r x y a b : M) :
      f (anchor f h r x y a b) r = anchor f h r x y a b := by
    simpa only [idem] using (base (anchor f h r x y a b) r x y a b).symm
  have unit (r z : M) : f r (f z r) = f z r := by
    simpa only [anchor, idem, diag] using (base z r r r r r).symm
  have both (s : M) (v : Fin 18 → M) : f (lhs f h s v) s = f (rhs f h s v) s := by
    simpa only [anchor, diag, idem, unit] using C s v s s s s s
  have pr (x r : M) : f (f x r) r = f x r := by
    simpa only [anchor, idem, diag] using project r x r r r
  have ph (r a b : M) : f (h r a b) r = h r a b := by
    simpa only [anchor, idem] using project r (h r a b) r a b
  have pp (r x y : M) : f (f x (f y r)) r = f x (f y r) := by
    simpa only [anchor, diag] using project r x y (f y r) (f y r)
  have pq (r x a b : M) : f (f x (h r a b)) r = f x (h r a b) := by
    simpa only [anchor, idem] using project r x r a b
  have left {r z : M} (hz : f z r = z) : f r z = z := by
    simpa only [hz] using unit r z
  have lh (r a b : M) := left (ph r a b)
  have lp (r x y : M) := left (pp r x y)
  have lq (r x a b : M) := left (pq r x a b)
  apply Seven.recover idem
  · intro r a
    simpa [lhs, rhs, idem, diag, unit, pr, ph, pp, pq, lh, lp, lq] using
      both r ![a, r, r, r, r, r, r, r, r, r, r, r, r, r, r, r, r, r]
  · intro r a b u v
    simpa [lhs, rhs, idem, diag, unit, pr, ph, pp, pq, lh, lp, lq] using
      both r ![r, a, b, u, v, r, r, r, r, r, r, r, r, r, r, r, r, r]
  · intro r a b u
    simpa [lhs, rhs, idem, diag, unit, pr, ph, pp, pq, lh, lp, lq] using
      both r ![r, r, r, r, r, a, b, u, r, r, r, r, r, r, r, r, r, r]
  · intro r a b u v
    simpa [lhs, rhs, idem, diag, unit, pr, ph, pp, pq, lh, lp, lq] using
      both r ![r, r, r, r, r, r, r, r, a, b, u, v, r, r, r, r, r, r]
  · intro r b u
    simpa [lhs, rhs, idem, diag, unit, pr, ph, pp, pq, lh, lp, lq] using
      both r ![r, r, r, r, r, r, r, r, r, r, r, r, b, u, r, r, r, r]
  · intro r a b u c
    simpa [lhs, rhs, idem, diag, unit, pr, ph, pp, pq, lh, lp, lq] using
      both r ![r, r, r, r, r, r, r, r, r, r, r, r, r, r, a, b, u, c]

end KFOL.Owner.FiniteBasis.Two
