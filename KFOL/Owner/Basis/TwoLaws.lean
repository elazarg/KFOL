module

public import KFOL.Owner.Basis.Compact

/-! # Separating a single equation under idempotence

Two laws at s share a final test c. The splitting identity at r does
double duty. Identifying its variables gives the local semilattice;
then the equation gives splitting itself, and finally the product at s.
-/

@[expose] public section

namespace KFOL.Owner.FiniteBasis.Two

universe u

variable {M : Type u} (f : M → M → M) (h : M → M → M → M)

def testL (s a b c t : M) : M :=
  h s (f (h c a b) (h s (h a (h s t b) c) b)) c

def testR (s a b c t : M) : M :=
  h s (h s (f t a) b) c

def lhs (s a b c t d y r w p q u v : M) : M :=
  let l := h r (f u p) (f v q)
  let A := f (f d (h s (f y s) c)) (testL f h s a b c t)
  f A (f w l)

def rhs (s a b c t d y r w p q u v : M) : M :=
  let k := f (f (h r q (f u p)) r) (f (h r (f v q) p) r)
  let B := f (f (h s d d) (f c (h s y c))) (testR f h s a b c t)
  f (f w k) (f B r)

def Combined : Prop :=
  ∀ s a b c t d y r w p q u v,
   lhs f h s a b c t d y r w p q u v = rhs f h s a b c t d y r w p q u v

variable {f h}
local infixl:70 " ⋄ " => f

theorem combined (L : Compact.Laws f h) : Combined f h := by
  intro s a b c t d y r w p q u v
  have hw : w ⋄ h r (u ⋄ p) (v ⋄ q) ⋄ r = w ⋄ h r (u ⋄ p) (v ⋄ q) := by
    rw [L.restrict w (L.closed ..), L.stays (L.twice ..) (L.closed ..)]
  unfold lhs rhs testL testR
  dsimp only
  rw [← L.rev, L.projection, L.mix, ← L.lc _ _ r, hw]

/-- Closure of the image of right multiplication. -/
private theorem fixed_base (idem : ∀ x, f x x = x)
    (base : ∀ z w r, z ⋄ (w ⋄ r) = w ⋄ r ⋄ (z ⋄ r))
    (w z r : M) : w ⋄ (z ⋄ r) ⋄ r = w ⋄ (z ⋄ r) := by
  have unit (r z : M) : r ⋄ (z ⋄ r) = z ⋄ r := by
    simpa only [idem] using (base z r r).symm
  have twice (z r : M) : z ⋄ r ⋄ r = z ⋄ r := by
    simpa only [idem, unit] using (base r z r).symm
  let p := w ⋄ (z ⋄ r)
  have hp : p = z ⋄ r ⋄ (p ⋄ r) := (twice w (z ⋄ r)).symm.trans (base p z r)
  calc
    _ = p ⋄ (p ⋄ r) := ((base p p r).trans (idem _)).symm
    _ = z ⋄ r ⋄ (p ⋄ r) ⋄ (p ⋄ r) := congrArg (fun q => q ⋄ (p ⋄ r)) hp
    _ = p := (twice ..).trans hp.symm

/-- The properties that hold before the two tests at s are separated. -/
structure Preliminary (f : M → M → M) (h : M → M → M → M) : Prop where
  idem (x : M) : f x x = x
  diag (x : M) : h x x x = x
  base (z w r : M) : f z (f w r) = f (f w r) (f z r)
  closed (r a b : M) : f (h r a b) r = h r a b
  split (r a b u v : M) :
    h r (f u a) (f v b) = f (f (h r b (f u a)) r) (f (h r (f v b) a) r)

namespace Preliminary

variable (L : Preliminary f h)
include L

theorem unit (r z : M) : r ⋄ (z ⋄ r) = z ⋄ r := by
  simpa only [L.idem] using (L.base z r r).symm

theorem repeat_right (z r : M) : z ⋄ r ⋄ r = z ⋄ r := by
  simpa only [L.idem, L.unit] using (L.base r z r).symm

theorem left {r x : M} (hx : x ⋄ r = x) : r ⋄ x = x := by
  simpa only [hx] using L.unit r x

theorem hold (z : M) {r x : M} (hx : x ⋄ r = x) : z ⋄ x = x ⋄ (z ⋄ r) := by
  simpa only [hx] using L.base z x r

theorem fixed (z : M) {r x : M} (hx : x ⋄ r = x) : z ⋄ x ⋄ r = z ⋄ x := by
  simpa only [hx] using fixed_base L.idem L.base z x r

theorem comm {r x y : M} (hx : x ⋄ r = x) (hy : y ⋄ r = y) :
    x ⋄ y = y ⋄ x := by rw [L.hold x hy, hx]

theorem sym (r a b : M) : h r a b = h r b a := by
  simpa only [L.idem, L.closed] using L.split r a b a b

theorem lc (x y z : M) : x ⋄ (y ⋄ z) = y ⋄ (x ⋄ z) := by
  rw [L.base, L.base y x, L.comm (L.repeat_right y z) (L.repeat_right x z)]

theorem double (x y : M) : x ⋄ (x ⋄ y) = x ⋄ y := by rw [L.base, L.idem]

end Preliminary

/-- The outer factor can be varied independently of the inner root. -/
theorem preliminary
    (idem : ∀ x, f x x = x) (diag : ∀ x, h x x x = x)
    (C : Combined f h) : Preliminary f h := by
  have both (z w r a b u v : M) :
      z ⋄ (w ⋄ h r (u ⋄ a) (v ⋄ b)) =
      w ⋄ (h r b (u ⋄ a) ⋄ r ⋄ (h r (v ⋄ b) a ⋄ r)) ⋄ (z ⋄ r) := by
    simpa only [lhs, rhs, testL, testR, idem, diag] using C z z z z z z z r w a b u v
  have base (z w r : M) : z ⋄ (w ⋄ r) = w ⋄ r ⋄ (z ⋄ r) := by
    simpa only [idem, diag] using both z w r r r r r
  have unit (r z : M) : r ⋄ (z ⋄ r) = z ⋄ r := by
    simpa only [idem] using (base z r r).symm
  have fixed := fixed_base idem base
  have closed (r a b : M) : h r a b ⋄ r = h r a b := by
    have eq := both (h r a b) (h r a b) r a b a b
    simp only [idem] at eq
    exact (congrArg (fun z => z ⋄ r) eq).trans ((fixed ..).trans eq.symm)
  refine ⟨idem, diag, base, closed, ?_⟩
  intro r a b u v
  have left {x : M} (e : x ⋄ r = x) : r ⋄ x = x := by simpa only [e] using unit r x
  have he := both r r r a b u v
  have hk := fixed (h r b (u ⋄ a)) (h r (v ⋄ b) a) r
  rw [closed] at hk
  simpa only [idem, closed, left (closed ..), hk, left hk] using he

namespace Preliminary

variable (L : Preliminary f h)
include L

theorem products (C : Combined f h) (s a b c t d y : M) :
    d ⋄ h s (y ⋄ s) c ⋄ testL f h s a b c t =
    h s d d ⋄ (c ⋄ h s y c) ⋄ testR f h s a b c t := by
  have he := C s a b c t d y s s s s s s
  have cl : testL f h s a b c t ⋄ s = testL f h s a b c t := L.closed ..
  have cr : testR f h s a b c t ⋄ s = testR f h s a b c t := L.closed ..
  simpa only [lhs, rhs, L.idem, L.diag, L.fixed _ cl, L.fixed _ cr,
    L.left (L.fixed _ cr)] using he

theorem projection_root (C : Combined f h) (s d y : M) :
    d ⋄ h s (y ⋄ s) s = h s d d ⋄ (s ⋄ h s y s) := by
  simpa only [testL, testR, L.idem, L.diag, L.fixed _ (L.closed ..),
    L.fixed _ (L.fixed _ (L.closed ..))] using L.products C s s s s s d y

theorem minor (C : Combined f h) (s d : M) : h s d d = d ⋄ s := by
  simpa only [L.idem, L.diag, L.closed] using (L.projection_root C s d s).symm

theorem last (C : Combined f h) (s y : M) : h s y s = y ⋄ s := by
  have he := L.split s s s y y
  rw [L.minor C, L.repeat_right, L.closed, L.closed, L.sym s s, L.idem] at he
  simpa only [L.diag, L.left (L.closed ..), ← he, L.unit] using (L.projection_root C s s y).symm

theorem low (C : Combined f h) (s c : M) {x : M} (hx : x ⋄ s = x) :
    h s x c ⋄ (c ⋄ s) = h s x c := by
  simpa only [hx, L.idem, L.closed, L.last C, L.repeat_right, L.sym s c x] using (L.split s s c x c).symm

theorem upper (C : Combined f h) (s c : M) : testL f h s s s c s = c ⋄ s := by
  have he := L.products C s s s c s s c
  have hr : testR f h s s s c s = c ⋄ s := by
    simp only [testR, L.diag, L.idem, L.sym s s c, L.last C]
  rw [hr, L.diag, L.minor C, L.double, L.unit, L.idem, L.left (L.closed ..)] at he
  have hh := L.low C s c (L.fixed (h c s s) (L.closed s (h s (h s s s) c) s))
  change testL f h s s s c s ⋄ (c ⋄ s) = testL f h s s s c s at hh
  rw [← hh, ← he, L.unit]

theorem projection (C : Combined f h) (s c d y : M) :
    d ⋄ h s (y ⋄ s) c = h s d d ⋄ (c ⋄ h s y c) := by
  have hr : testR f h s s s c s = c ⋄ s := by
    simp only [testR, L.diag, L.idem, L.sym s s c, L.last C]
  have remove (x z : M) (hz : z ⋄ s = z) (lo : z ⋄ (c ⋄ s) = z) :
      x ⋄ z ⋄ (c ⋄ s) = x ⋄ z := by
    rw [L.comm (L.fixed x hz) (L.repeat_right c s), L.lc,
        L.comm (L.repeat_right c s) hz, lo]
  have hc : c ⋄ h s y c ⋄ (c ⋄ s) = c ⋄ h s y c := by
    rw [L.hold c (L.closed ..), L.repeat_right]
  have he := L.products C s s s c s d y
  rw [L.upper C, hr, remove d _ (L.closed ..) (L.low C s c (L.repeat_right y s)),
      remove _ _ (L.fixed c (L.closed ..)) hc] at he
  exact he

theorem recover (C : Combined f h) : Compact.Laws f h := by
  refine ⟨L.idem, L.diag, L.projection C, fun r a u v => L.split r a a u v, ?_, ?_⟩
  · intro r a b u
    simpa only [L.idem] using L.split r a b u b
  · intro s a b c t
    have he := L.products C s a b c t s s
    have hl := L.low C s c (L.fixed (h c a b) (L.closed s (h a (h s t b) c) b))
    have hr := L.low C s c (L.closed s (t ⋄ a) b)
    rw [L.projection C, L.diag, L.sym s s c, L.last C, L.double, L.unit] at he
    unfold testL testR at he
    rw [L.comm (L.repeat_right c s) (L.closed ..), hl, L.comm (L.repeat_right c s) (L.closed ..),
        hr] at he
    exact he

end Preliminary

theorem separate (idem : ∀ x, f x x = x) (diag : ∀ x, h x x x = x)
    (C : Combined f h) : Compact.Laws f h :=
  (preliminary idem diag C).recover C

end KFOL.Owner.FiniteBasis.Two
