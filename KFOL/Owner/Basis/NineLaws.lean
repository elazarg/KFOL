module

public import KFOL.Owner.Basis.Ten

/-! # Deriving root expansion

Root expansion is redundant. The key is that every fixed point of right
reset by an element of the root fiber is itself in that fiber.
-/

@[expose] public section

namespace KFOL.Owner.FiniteBasis.Nine

universe u

/-- The nine equations in order, omitting root expansion from the ten. -/
structure Laws {M : Type u} (f : M → M → M) (h : M → M → M → M) : Prop where
  idem (x : M) : f x x = x
  sym (r a b : M) : h r a b = h r b a
  minor (r a : M) : h r a a = f a r
  split (r a b u v : M) :
    h r (f u a) (f v b) = f (f (h r (f u a) b) r) (f (h r a (f v b)) r)
  reroot (r a b u : M) : f (h a u b) r = f (f (h r u b) a) r
  join (r a b u v : M) :
    h r (f (f (f u r) (f v r)) a) b = f (f (h r (f u a) b) r) (f (h r (f v a) b) r)
  project (r b u : M) : h r (f u r) b = f b (h r u b)
  collapse (r a b u : M) : h r (h a u b) b = h r (f u a) b
  exchange (r u a b c : M) : h r (h r (f u a) b) c = h r c (h r (h a u c) b)

namespace Laws

variable {M : Type u} {f : M → M → M} {h : M → M → M → M} (L : Laws f h)

local infixl:70 " ⋄ " => f

include L

/-! ## Recovering the reset operation -/

theorem closed (r a b : M) : h r a b ⋄ r = h r a b := by
  simpa only [L.idem] using (L.split r a b a b).symm

theorem repeat_right (u r : M) : (u ⋄ r) ⋄ r = u ⋄ r := by
  simpa only [L.minor] using L.closed r u u

private theorem factors {r x y : M} (hx : x ⋄ r = x) (hy : y ⋄ r = y) :
    h r x y = h r x r ⋄ h r r y := by
  simpa only [hx, hy, L.closed] using L.split r r r x y

private theorem unit_right {r x : M} (hx : x ⋄ r = x) : h r x r = x := by
  have eq := L.factors hx hx
  rw [L.minor, hx, L.sym r r x, L.idem] at eq
  exact eq.symm

theorem common {r x y : M} (hx : x ⋄ r = x) (hy : y ⋄ r = y) :
    h r x y = x ⋄ y := by
  rw [L.factors hx hy, L.sym r r y, L.unit_right hx, L.unit_right hy]

theorem comm {r x y : M} (hx : x ⋄ r = x) (hy : y ⋄ r = y) : x ⋄ y = y ⋄ x := by
  rw [← L.common hx hy, ← L.common hy hx, L.sym]

theorem right_minor (r t : M) : h r t r = t ⋄ r := by
  calc
    _ = h r (h r t r) r := (L.unit_right (L.closed r t r)).symm
    _ = h r (t ⋄ r) r := L.collapse r r r t
    _ = t ⋄ r := L.unit_right (L.repeat_right t r)

theorem source (r b a : M) : h r (b ⋄ a) b = h r a b := by
  have eq := L.collapse r a b a
  rwa [L.sym a a b, L.right_minor, L.idem] at eq

theorem absorb (r a : M) : (r ⋄ a) ⋄ r = a ⋄ r := by
  simpa only [L.right_minor] using L.source r r a

theorem absorb_left (b r : M) : b ⋄ (b ⋄ r) = b ⋄ r := by
  have eq := L.project r b b
  rw [L.minor, L.source, L.sym, L.right_minor] at eq
  exact eq.symm

/-- Resetting an element and its right factor to the same root gives
two comparable elements of the common fiber. -/
theorem projected (r a u : M) : (a ⋄ r) ⋄ ((u ⋄ a) ⋄ r) = (u ⋄ a) ⋄ r := by
  have eq := L.split r a a u u
  rw [L.closed, L.closed, L.sym r a (u ⋄ a), L.idem, L.minor] at eq
  have bound := L.split r a a u a
  rw [L.idem, L.closed, L.closed, L.minor, ← eq] at bound
  exact (L.comm (L.repeat_right a r) (L.repeat_right (u ⋄ a) r)).trans bound.symm

/-- Fibers are nested. This uses no associativity or expansion hypothesis. -/
theorem fiber {r w y : M} (hw : w ⋄ r = w) (hy : y ⋄ w = y) : y ⋄ r = y := by
  have wm := L.projected r w y
  rw [hw, hy] at wm
  have mw := (L.comm (L.repeat_right y r) hw).trans wm
  have wy := (L.comm (L.idem w) hy).trans hy
  have ry := L.projected y r w
  rw [hw, wy, L.repeat_right] at ry
  calc
    _ = y ⋄ (y ⋄ r) := (L.absorb_left y r).symm
    _ = (y ⋄ r) ⋄ y := L.comm hy mw
    _ = r ⋄ y := L.absorb y r
    _ = y := ry

/-- B4 of the ten-equation presentation follows by changing the root. -/
theorem expand (r a b u : M) : h (u ⋄ r) a b = (u ⋄ r) ⋄ h r a b := by
  have hw := L.repeat_right u r
  have fixed := L.closed (u ⋄ r) a b
  calc
    _ = (h (u ⋄ r) a b ⋄ r) ⋄ (u ⋄ r) := by rw [L.fiber hw fixed, fixed]
    _ = h r a b ⋄ (u ⋄ r) := (L.reroot (u ⋄ r) r b a).symm
    _ = (u ⋄ r) ⋄ h r a b := L.comm (L.closed _ _ _) hw

theorem to_ten : Ten.Laws f h :=
  ⟨L.idem, L.sym, L.minor, L.expand, L.split, L.reroot,
    L.join, L.project, L.collapse, L.exchange⟩

theorem to_full : FiniteBasis.Laws f h := L.to_ten.to_full

end Laws
end KFOL.Owner.FiniteBasis.Nine
