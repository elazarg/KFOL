module

public import KFOL.Owner.Basis.Seven

/-! # The five-variable exchange and its four-variable prerequisites

Only the last axiom needs five variables. For splitting we use two
specializations. The first projects to a common root of the two
arguments, while the second gives monotonicity. Joining at a root x
lets us discard an extra occurrence of x inside an action. This gives
both distribution and the full splitting identity.
-/

@[expose] public section

namespace KFOL.Owner.FiniteBasis.Compact

universe u

structure Laws {M : Type u} (f : M → M → M) (h : M → M → M → M) : Prop where
  idem (x : M) : f x x = x
  diag (x : M) : h x x x = x
  projection (r b c t : M) :
    f c (h r (f t r) b) = f (h r c c) (f b (h r t b))
  same (r a u v : M) :
    h r (f u a) (f v a) = f (f (h r a (f u a)) r) (f (h r (f v a) a) r)
  half (r a b u : M) :
    h r (f u a) b = f (f (h r b (f u a)) r) (f (h r b a) r)
  mix (r a b c t : M) :
    h r (f (h c a b) (h r (h a (h r t b) c) b)) c = h r (h r (f t a) b) c

namespace Laws

variable {M : Type u} {f : M → M → M} {h : M → M → M → M} (L : Laws f h)

local infixl:70 " ⋄ " => f

include L

theorem flip (r a b : M) : h r a b = h r b a ⋄ r := by
  simpa only [L.idem] using L.half r a b a

theorem minor (r a : M) : h r a a = a ⋄ r := by
  exact (L.flip r a a).trans (by simpa only [L.idem, L.diag] using (L.projection r r a r).symm)

theorem twice (x r : M) : x ⋄ r ⋄ r = x ⋄ r := by
  simpa only [L.minor] using (L.flip r x x).symm

theorem closed (r a b : M) : h r a b ⋄ r = h r a b := by
  rw [L.flip r a b, L.twice]

theorem sym (r a b : M) : h r a b = h r b a :=
  (L.flip ..).trans (L.closed ..)

theorem same_root (r a u v : M) :
    h r (u ⋄ a) (v ⋄ a) = h r (u ⋄ a) a ⋄ h r a (v ⋄ a) := by
  rw [L.same, L.closed, L.closed, L.sym r a (u ⋄ a), L.sym r (v ⋄ a) a]

theorem common {r x y : M} (hx : x ⋄ r = x) (hy : y ⋄ r = y) :
    h r x y = x ⋄ y := by
  have left {z} (hz : z ⋄ r = z) : h r z r = z := by
    have he := L.same_root r r z z
    rw [hz, L.minor, hz, L.sym r r z, L.idem] at he
    exact he.symm
  simpa only [hx, hy, L.sym r r y, left hx, left hy] using L.same_root r r x y

theorem comm {r x y : M} (hx : x ⋄ r = x) (hy : y ⋄ r = y) :
    x ⋄ y = y ⋄ x := by rw [← L.common hx hy, ← L.common hy hx, L.sym]

theorem unit {r w : M} (hw : w ⋄ r = w) : r ⋄ w = w :=
  (L.comm (L.idem r) hw).trans hw

theorem stays {r x y : M} (hx : x ⋄ r = x) (hy : y ⋄ r = y) :
    x ⋄ y ⋄ r = x ⋄ y := by rw [← L.common hx hy, L.closed]

theorem restrict (a : M) {r w : M} (hw : w ⋄ r = w) :
    a ⋄ w = a ⋄ r ⋄ w := by
  simpa only [hw, L.common hw (L.idem r), L.unit hw, L.minor] using L.projection r r a w

theorem project (r b t : M) : h r (t ⋄ r) b = b ⋄ h r t b := by
  have he := L.projection r b r t
  rw [L.diag, L.unit (L.closed ..), L.restrict b (L.closed ..),
    L.unit (L.stays (L.twice ..) (L.closed ..))] at he
  rw [he, ← L.restrict b (L.closed ..)]

theorem right_minor (r t : M) : h r t r = t ⋄ r := by
  have he := L.project r r t
  rw [L.common (L.twice ..) (L.idem r), L.twice, L.unit (L.closed ..)] at he
  exact he.symm

theorem lc (i j k : M) : i ⋄ (j ⋄ k) = j ⋄ (i ⋄ k) := by
  rw [L.restrict i (L.twice j k), L.restrict j (L.twice i k),
    L.comm (L.twice ..) (L.twice ..)]

theorem assoc {r x y z : M} (hx : x ⋄ r = x) (hy : y ⋄ r = y) (hz : z ⋄ r = z) :
    x ⋄ y ⋄ z = x ⋄ (y ⋄ z) := by
  rw [L.comm (L.stays hx hy) hz, L.lc, L.comm hz hy]

theorem diagonal (r a t : M) : h r (t ⋄ a) a = t ⋄ a ⋄ r := by
  simpa only [L.minor, L.sym r a (t ⋄ a), L.idem] using (L.same_root r a t t).symm

theorem projected (r a t : M) : a ⋄ r ⋄ (t ⋄ a ⋄ r) = t ⋄ a ⋄ r := by
  have he := L.same_root r a t a
  rw [L.idem, L.minor, L.diagonal] at he
  exact (L.comm (L.twice ..) (L.twice ..)).trans he.symm

theorem floor (r a b t : M) : h r a b ⋄ h r (t ⋄ a) b = h r (t ⋄ a) b := by
  have he := L.half r a b t
  rw [L.sym r b (t ⋄ a), L.sym r b a, L.closed, L.closed, L.comm (L.closed ..) (L.closed ..)] at he
  exact he.symm

theorem epsilon (r a b t : M) : h r (h r t b ⋄ a) b = h r (t ⋄ a) b := by
  have he := L.mix r a b r t
  rw [L.right_minor, L.right_minor, L.stays (L.closed ..) (L.closed ..),
    L.closed, ← L.closed r t b, L.diagonal, L.closed, L.floor] at he
  exact he

theorem twice_guard (r b t : M) : h r (h r t b) b = h r (t ⋄ r) b := by
  simpa only [L.closed] using L.epsilon r r b t

theorem back (r a b t : M) : h r (t ⋄ r ⋄ a) b = h r (t ⋄ a) b := by
  rw [← L.epsilon r a b (t ⋄ r), ← L.twice_guard, L.epsilon, L.epsilon]

theorem reset_shift (r a t : M) : t ⋄ r ⋄ a ⋄ r = t ⋄ a ⋄ r := by
  simpa only [L.diagonal] using L.back r a a t

theorem slide (r a t : M) : h a t r ⋄ r = t ⋄ a ⋄ r := by
  have he := L.epsilon a r r t
  rw [L.diagonal, L.diagonal] at he
  have hl := congrArg (fun x => x ⋄ r) he
  simpa only [L.reset_shift, L.closed] using hl

theorem absorb (r a : M) : r ⋄ a ⋄ r = a ⋄ r := by
  simpa only [L.sym a a r, L.right_minor, L.idem] using L.slide r a a

theorem insert (r a b : M) : h r (r ⋄ a) b = h r a b := by
  calc
    _ = h r (r ⋄ a ⋄ r ⋄ a) b := by rw [L.back, L.twice]
    _ = h r a b := by rw [L.absorb, L.back, L.idem]

/-- Projecting an inequality only needs the order comparison. -/
theorem mono {x y : M} (le : y ⋄ x = y) (r : M) :
    x ⋄ r ⋄ (y ⋄ r) = y ⋄ r := by
  simpa only [le] using L.projected r x y

theorem absorb_left (x y : M) : x ⋄ (x ⋄ y) = x ⋄ y := by
  rw [L.restrict x (L.twice x y), L.idem]

theorem absorb_right {r x y : M} (hx : x ⋄ r = x) (hy : y ⋄ r = y) :
    x ⋄ y ⋄ x = x ⋄ y := by
  rw [L.comm (L.stays hx hy) hx, L.absorb_left]

theorem mono_h {x y : M} (le : y ⋄ x = y) (r b : M) :
    h r x b ⋄ h r y b = h r y b := by
  simpa only [le] using L.floor r x b y

/-- Recover one inequality for rerooting by setting the inner input to
the intermediate root. Projecting back removes the outside test. -/
theorem below (r c a b : M) :
    (h c a b ⋄ r) ⋄ (h r a b ⋄ c ⋄ r) = h r a b ⋄ c ⋄ r := by
  let w := h c a b ⋄ r
  have hw : w ⋄ r = w := L.twice ..
  have lt : h r w c ⋄ h r (h r a b) c = h r (h r a b) c := by
    have eq := L.mix r a b c a
    rw [L.idem, L.restrict _ (L.closed ..)] at eq
    rw [← eq]
    exact L.mono_h (L.absorb_right hw (L.closed ..)) ..
  have lc := L.mono ((L.comm (L.closed ..) (L.closed ..)).trans lt) c
  rw [L.slide, L.slide, hw, L.closed] at lc
  have lr := L.mono ((L.comm (L.twice ..) (L.twice ..)).trans lc) r
  dsimp [w] at lr
  rw [L.reset_shift, L.closed] at lr
  exact lr

theorem reroot (r a b t : M) : h a t b ⋄ r = h r t b ⋄ a ⋄ r := by
  have le := L.below r a t b
  have lt := L.mono ((L.comm (L.twice ..) (L.twice ..)).trans (L.below a r t b)) r
  rw [L.reset_shift, L.closed] at lt
  exact lt.symm.trans ((L.comm (L.twice ..) (L.twice ..)).trans le)

/-- Transport through two successive tests. -/
theorem chain (r a b c t : M) : h r (h a t c) b = h r (h r t c ⋄ a) b := by
  rw [← L.closed a t c, ← L.back r a b (h a t c), L.reroot, L.back, L.twice]

theorem collapse (r a b t : M) : h r (h a t b) b = h r (t ⋄ a) b := by
  rw [L.chain, L.epsilon]

theorem fiber {r w y : M} (hw : w ⋄ r = w) (hy : y ⋄ w = y) : y ⋄ r = y := by
  have he := L.projected r w y
  rw [hw, hy, L.comm hw (L.twice ..), ← L.restrict y hw] at he
  exact he.symm.trans hy

theorem lift {r w : M} (hw : w ⋄ r = w) (a b : M) : h w a b = w ⋄ h r a b := by
  have he := L.reroot w r b a
  rw [L.fiber hw (L.closed ..), L.closed, L.comm (L.closed ..) hw] at he
  exact he.symm

theorem contract {r x : M} (hx : x ⋄ r = x) (a b : M) :
    x ⋄ h r (x ⋄ a) b = x ⋄ h r a b := by
  rw [← L.lift hx, ← L.lift hx, L.insert]

/-- At a proposed upper bound, a guarded join is tested by a reset. -/
theorem at_root {a x w b : M} (hx : x ⋄ a = x) (hw : h w x b = w) :
    h a x b ⋄ w = a ⋄ w ∧ h w a b = w := by
  have he := L.mono_h hx w b
  rw [hw, L.closed] at he
  exact ⟨by rw [L.reroot, hw, L.absorb], he⟩

theorem at_root_back {a x w b : M} (hx : x ⋄ a = x) (he : h a x b ⋄ w = a ⋄ w)
    (hw : h w a b = w) : h w x b = w := by
  calc
    _ = h w (h a x b) b := by rw [L.collapse, hx]
    _ = h w a b := by
      rw [← L.closed a x b, ← L.back w a b (h a x b), he, L.back, L.idem]
    _ = w := hw


/-- Lift to the proposed join and split the two arguments there. -/
theorem split {a b x y : M} (hx : x ⋄ a = x) (hy : y ⋄ b = y) (r : M) :
    h r x y = h r x b ⋄ h r a y := by
  let w := h r x b ⋄ h r a y
  have hw : w ⋄ r = w := L.stays (L.closed ..) (L.closed ..)
  have xw : h w x b = w := by
    rw [L.lift hw]
    exact L.absorb_right (L.closed ..) (L.closed ..)
  have yw : h w a y = w := by rw [L.lift hw]; exact L.twice ..
  have left := (L.at_root hx xw).1
  have right : y ⋄ a ⋄ w = a ⋄ w := by
    rw [← L.right_minor a y, L.reroot, L.sym w y a, yw, L.absorb]
  have upper : h w x y = w := by
    apply L.at_root_back hx _ yw
    have he := L.contract (L.twice y a) b x
    rw [L.back, hy, L.sym a y x, L.sym a b x] at he
    have lift (z : M) : (y ⋄ a ⋄ h a x z) ⋄ w = h a x z ⋄ w := by
      rw [← L.reset_shift, right, L.reset_shift, L.unit (L.closed ..)]
    rw [← lift, he, lift, left]
  have lower : w ⋄ h r x y = h r x y := by
    have he := L.mono_h hy r x
    rw [L.sym r b x, L.sym r y x] at he
    dsimp [w]
    rw [L.assoc (L.closed ..) (L.closed ..) (L.closed ..), L.mono_h hx, he]
  rw [L.lift hw] at upper
  exact lower.symm.trans upper

theorem rev (r a b u v : M) :
    h r (u ⋄ a) (v ⋄ b) = h r b (u ⋄ a) ⋄ r ⋄ (h r (v ⋄ b) a ⋄ r) := by
  rw [L.split (L.twice u a) (L.twice v b), L.closed, L.closed,
    L.sym r b (u ⋄ a), L.sym r (v ⋄ b) a]

/-- A join with x outside the test removes the same join inside it. -/
theorem discard {r x y : M} (hx : x ⋄ r = x) (hy : y ⋄ r = y) (a b : M) :
    x ⋄ h r (x ⋄ y ⋄ a) b = x ⋄ h r (y ⋄ a) b := by
  rw [← L.lift hx, ← L.lift hx, L.comm hx hy, L.back]

theorem action_idem (r a b t : M) :
    h r (h r (t ⋄ a) b ⋄ a) b = h r (t ⋄ a) b := by
  rw [L.epsilon, L.twice]

theorem action_mono {x y : M} (le : y ⋄ x = y) (r a b : M) :
    h r (x ⋄ a) b ⋄ h r (y ⋄ a) b = h r (y ⋄ a) b :=
  L.mono_h ((L.comm (L.twice ..) (L.twice ..)).trans (L.mono le a)) r b

theorem action_join {r x y : M} (hx : x ⋄ r = x) (hy : y ⋄ r = y) (a b : M) :
    h r (x ⋄ y ⋄ a) b = h r (x ⋄ a) b ⋄ h r (y ⋄ a) b := by
  let F := fun z => h r (z ⋄ a) b
  have fixed (z : M) : F z ⋄ r = F z := L.closed ..
  have ub {v z : M} (hv : v ⋄ r = v) (hz : z ⋄ r = z) :
      F (v ⋄ z) ⋄ (v ⋄ F z) = v ⋄ F z := by
    rw [← show v ⋄ F (v ⋄ z) = v ⋄ F z from L.discard hv hz a b, L.lc, L.idem]
  have upper : F (x ⋄ y) ⋄ (F x ⋄ F y) = F x ⋄ F y := by
    have p := L.action_mono ((L.comm (L.stays hx (fixed y)) (fixed (x ⋄ y))).trans
      (ub hx hy)) r a b
    change F (F (x ⋄ y)) ⋄ F (x ⋄ F y) = F (x ⋄ F y) at p
    have iq : F (F (x ⋄ y)) = F (x ⋄ y) := L.action_idem ..
    rw [iq, L.comm hx (fixed y)] at p
    have q := ub (fixed y) hx
    rw [L.comm (fixed y) (fixed x)] at q
    rw [← q, ← L.assoc (fixed _) (fixed _) (L.stays (fixed x) (fixed y)), p]
  have lower : (F x ⋄ F y) ⋄ F (x ⋄ y) = F (x ⋄ y) := by
    rw [L.assoc (fixed x) (fixed y) (fixed _)]
    unfold F
    rw [L.action_mono (L.twice ..), L.action_mono (L.absorb_right hx hy)]
  exact lower.symm.trans ((L.comm (L.stays (fixed x) (fixed y)) (fixed _)).trans upper)

theorem join (r a b x y : M) :
    h r (x ⋄ r ⋄ (y ⋄ r) ⋄ a) b = h r (x ⋄ a) b ⋄ r ⋄ (h r (y ⋄ a) b ⋄ r) := by
  rw [L.action_join (L.twice x r) (L.twice y r), L.back, L.back, L.closed, L.closed]

theorem lift_guard {r x y : M} (hx : x ⋄ r = x) (hy : y ⋄ r = y) (c : M) :
    h r (x ⋄ y) c = h r x c ⋄ h r y c := by
  simpa only [hx, hy, L.stays hx hy] using L.action_join hx hy r c

theorem expanded (r a b c t : M) :
    h r (h c a b ⋄ r) c ⋄ h r (h r (h a (h r t b) c) b) c = h r (h r (t ⋄ a) b) c := by
  have he := L.mix r a b c t
  rw [L.restrict _ (L.closed ..), L.lift_guard (L.twice ..) (L.closed ..)] at he
  exact he

/-! ## Deleting the extra inner test -/

private abbrev N (f : M → M → M) (h : M → M → M → M) (r a b c x : M) :=
  h r (h r (f x a) b) c

private theorem min_N (r a b c x : M) :
    N f h r a b c r ⋄ N f h r a b c x = N f h r a b c x := by
  have le := (L.comm (L.closed ..) (L.closed ..)).trans (L.floor r a b x)
  unfold N
  rw [L.insert]
  exact L.mono_h le r c

private theorem joins_N {r x y : M} (hx : x ⋄ r = x) (hy : y ⋄ r = y) (a b c : M) :
    N f h r a b c (x ⋄ y) = N f h r a b c x ⋄ N f h r a b c y := by
  have he := L.join r a b x y
  rw [hx, hy, L.closed, L.closed] at he
  unfold N
  rw [he, L.lift_guard (L.closed ..) (L.closed ..)]

private theorem twist (r a b c t : M) :
    N f h r a b c (h r (h r t b) c) = N f h r a b c t := by
  let u := h r (h c a b ⋄ r) c
  have hu : u ⋄ N f h r a b c r = N f h r a b c r := by
    have eq := L.expanded r a b c a
    rw [L.idem] at eq
    unfold N
    rw [L.insert, ← eq]
    exact L.absorb_left ..
  have eq := L.expanded r a b c t
  rw [L.chain r a b c] at eq
  let v := h r (h r t b) c
  calc
    _ = N f h r a b c r ⋄ N f h r a b c v := (L.min_N ..).symm
    _ = (u ⋄ N f h r a b c r) ⋄ N f h r a b c v := by rw [hu]
    _ = u ⋄ N f h r a b c v := by
      rw [L.assoc (L.closed ..) (L.closed ..) (L.closed ..), L.min_N]
    _ = _ := eq

theorem guard_add {r x : M} (hx : x ⋄ r = x) (c : M) :
    c ⋄ r ⋄ h r x c = h r x c := by
  rw [← L.restrict c (L.closed ..), ← L.project, hx]

private theorem guard_skip {r x : M} (hx : x ⋄ r = x) (c : M) :
    h r (c ⋄ r ⋄ x) c = h r x c := by
  rw [L.lift_guard (L.twice ..) hx, L.project r c c, L.minor,
    L.absorb_left, L.guard_add hx]

private theorem border_N (r a b c : M) : N f h r a b c (c ⋄ r) = N f h r a b c r := by
  unfold N
  rw [L.insert, ← L.guard_skip (L.closed ..) c, L.contract (L.twice ..),
    L.guard_skip (L.closed ..)]

private theorem K_contract {r x : M} (hx : x ⋄ r = x) (c : M) :
    x ⋄ h r x c = x ⋄ (c ⋄ r) := by
  simpa only [hx, L.sym r r c, L.right_minor] using L.contract hx r c

private theorem step_N {r x : M} (hx : x ⋄ r = x) (a b c : M) :
    N f h r a b c (h r x c) = N f h r a b c x := by
  let n := N f h r a b c
  let k := fun y => h r y c
  have le : n x ⋄ n (k x) = n x := by
    unfold n k
    rw [← L.joins_N hx (L.closed ..), L.K_contract hx, L.joins_N hx (L.twice ..),
      L.border_N, L.comm (L.closed ..) (L.closed ..), L.min_N]
  have small : n (k (b ⋄ r)) = n r := by
    simpa only [L.sym r r b, L.right_minor] using L.twist r a b c r
  have ge : n (k x) ⋄ n x = n (k x) := by
    calc
      _ = n (k x) ⋄ n (k (h r x b)) := by rw [show n (k (h r x b)) = n x from L.twist ..]
      _ = n (k x) ⋄ n (k (b ⋄ r)) := by
        unfold n k
        rw [← L.joins_N (L.closed ..) (L.closed ..), ← L.lift_guard hx (L.closed ..),
          L.K_contract hx, L.lift_guard hx (L.twice ..), L.joins_N (L.closed ..) (L.closed ..)]
      _ = n (k x) := by rw [small, L.comm (L.closed ..) (L.closed ..)]; exact L.min_N ..
  exact ge.symm.trans ((L.comm (L.closed ..) (L.closed ..)).trans le)

theorem exchange (r a b t c : M) :
    h r (h r (h a t b) b) c = h r (h r (h a t c) b) c := by
  rw [L.collapse, L.chain r a b c t]
  change N f h r a b c t = N f h r a b c (h r t c)
  calc
    _ = N f h r a b c (t ⋄ r) := by unfold N; rw [L.back]
    _ = N f h r a b c (h r (t ⋄ r) c) := (L.step_N (L.twice ..) ..).symm
    _ = _ := by rw [L.project, L.restrict c (L.closed ..), L.joins_N (L.twice ..) (L.closed ..),
                     L.border_N, L.min_N]

theorem recover : Nine.Laws f h :=
  Seven.recover L.idem L.minor L.rev L.reroot L.join L.project L.exchange

end Laws

end KFOL.Owner.FiniteBasis.Compact
