module

public import KFOL.Owner.Basis.Exchange

/-! # Deriving the word and action laws from ten equations

The binary and ternary operations are arbitrary. First recover the reset laws
using products at a common root. Then derive the action identities, including
the six-variable band law, without additional hypotheses.
-/

@[expose] public section

namespace KFOL.Owner.FiniteBasis.Ten

universe u

/-- The ten equations in the order B1 through B10. -/
structure Laws {M : Type u} (f : M → M → M) (h : M → M → M → M) : Prop where
  idem (x : M) : f x x = x
  sym (r a b : M) : h r a b = h r b a
  minor (r a : M) : h r a a = f a r
  expand (r a b u : M) : h (f u r) a b = f (f u r) (h r a b)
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

theorem reset_exchange (u r a : M) : ((u ⋄ r) ⋄ a) ⋄ r = (u ⋄ a) ⋄ r := by
  simpa only [L.minor] using (L.reroot r a u u).symm

theorem back (r a b u : M) : h r (u ⋄ a) b = h r ((u ⋄ r) ⋄ a) b := by
  simpa only [L.idem, L.closed] using (L.join r a b u u).symm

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

private theorem switch (a u r : M) : a ⋄ (u ⋄ r) = (u ⋄ r) ⋄ (a ⋄ r) := by
  simpa only [L.minor] using L.expand r a a u

theorem left_comm (a b r : M) : a ⋄ (b ⋄ r) = b ⋄ (a ⋄ r) := by
  rw [L.switch a b r, L.switch b a r,
    ← L.common (L.repeat_right b r) (L.repeat_right a r),
    ← L.common (L.repeat_right a r) (L.repeat_right b r), L.sym]

private theorem split_reset (a u v : M) : u ⋄ (v ⋄ a) = (u ⋄ a) ⋄ (v ⋄ a) :=
  (L.left_comm u v a).trans (L.switch v u a)

private theorem absorb_left (a b : M) : a ⋄ (a ⋄ b) = a ⋄ b := by
  rw [L.switch, L.idem]

/-- The lower and upper bounds for the value of the guard on its root
both reduce to the same product. -/
theorem root_minor (r b : M) : h r r b = b ⋄ r := by
  calc
    _ = b ⋄ h r r b := by simpa only [L.idem] using L.project r b r
    _ = (b ⋄ r) ⋄ h r r b := by
      simpa only [L.closed] using L.split_reset r b (h r r b)
    _ = b ⋄ r := by
      simpa only [L.closed, L.idem, L.project, L.minor, L.absorb_left, L.repeat_right] using
        (L.split r r b b b).symm

theorem right_minor (r a : M) : h r a r = a ⋄ r :=
  (L.sym r a r).trans (L.root_minor r a)

theorem source (r b a : M) : h r (b ⋄ a) b = h r a b := by
  simpa only [L.root_minor, L.idem] using L.collapse r a b a

theorem absorb (r a : M) : (r ⋄ a) ⋄ r = a ⋄ r := by
  simpa only [L.right_minor] using L.source r r a

theorem insert (r a b : M) : h r (r ⋄ a) b = h r a b := by
  simpa only [L.idem, L.absorb] using (L.back r a b a).symm

private theorem remove (x y z b : M) : h (x ⋄ z) (x ⋄ y) b = h (x ⋄ z) y b := by
  rw [L.back (x ⋄ z) y b x, L.absorb_left, L.insert]

theorem nested (x y z : M) : x ⋄ ((x ⋄ y) ⋄ z) = x ⋄ (y ⋄ z) := by
  rw [L.left_comm x (x ⋄ y) z, L.left_comm x y z]
  calc
    _ = h (x ⋄ z) (x ⋄ y) (x ⋄ y) := (L.minor _ _).symm
    _ = y ⋄ (x ⋄ z) := by rw [L.remove, L.sym (x ⋄ z) y (x ⋄ y), L.remove, L.minor]

/-- All six equations of the reset reduct follow from the ten equations. -/
theorem reset : Reset.Laws f :=
  ⟨L.idem, L.absorb, L.repeat_right, L.nested, L.reset_exchange, L.left_comm⟩

/-! ## Actions and their bounds -/

/-- The two sides of the contractive bound agree after joining the input. -/
theorem contract_join (r a b u : M) :
    (u ⋄ r) ⋄ h r ((u ⋄ r) ⋄ a) b = (u ⋄ r) ⋄ h r a b := by
  rw [← L.expand, L.insert, L.expand]

theorem contract (r a b u : M) :
    h r ((u ⋄ r) ⋄ a) b ⋄ (h r a b ⋄ (u ⋄ r)) = h r a b ⋄ (u ⋄ r) := by
  rw [L.reset.comm_of_fixed (L.closed r a b) (L.repeat_right u r),
    ← L.contract_join r a b u, L.left_comm, L.idem]

theorem terminal_bound (r a b : M) : h r a b ⋄ ((a ⋄ r) ⋄ (b ⋄ r)) = (a ⋄ r) ⋄ (b ⋄ r) := by
  have eq := L.contract_join r r b a
  rw [L.repeat_right, L.project, L.root_minor] at eq
  rw [L.left_comm, L.left_comm (h r a b) b r, L.closed]
  exact eq

theorem diagonal (r a x : M) : h r (x ⋄ a) a = (x ⋄ a) ⋄ r := by
  rw [L.sym, ← L.source r (x ⋄ a) a, L.repeat_right, L.minor]

/-- Move an inner guard to the root of the intervening reset. -/
theorem move (r a b d u : M) : h r (h r u d ⋄ a) b = h r (h a u d) b := by
  rw [L.reroot a r d u, ← L.back, L.closed]

theorem same_last (r a b x : M) : h r (h r x b ⋄ a) b = h r (x ⋄ a) b := by
  rw [L.move, L.collapse]

theorem action_idem (r a b x : M) : h r (h r (x ⋄ a) b ⋄ a) b = h r (x ⋄ a) b := by
  rw [L.same_last, L.repeat_right]

private theorem transport (b a r z : M) (hz : z ⋄ a = z) :
    (b ⋄ a) ⋄ (z ⋄ r) = (b ⋄ z) ⋄ r := by
  simpa only [hz] using L.reset.transport b z a r

/-- Rerooting and projection reduce the weak gate identity to reset transport. -/
theorem weak_gate (r a b u : M) :
    (h r ((u ⋄ r) ⋄ a) b ⋄ a) ⋄ r = (h r (u ⋄ r) b ⋄ a) ⋄ r := by
  let z := h r (u ⋄ r) b
  have bz : b ⋄ z = z := by
    unfold z
    rw [L.project, L.absorb_left]
  calc
    _ = (b ⋄ h a (u ⋄ r) b) ⋄ r := by rw [← L.reroot, L.project]
    _ = (b ⋄ a) ⋄ (h a (u ⋄ r) b ⋄ r) := (L.transport _ _ _ _ (L.closed _ _ _)).symm
    _ = (b ⋄ a) ⋄ ((z ⋄ a) ⋄ r) := by rw [L.reroot]
    _ = (b ⋄ (z ⋄ a)) ⋄ r := L.reset.transport _ _ _ _
    _ = ((b ⋄ r) ⋄ (z ⋄ a)) ⋄ r := (L.reset_exchange b r _).symm
    _ = ((b ⋄ z) ⋄ a) ⋄ r := by rw [L.transport b r a z (L.closed _ _ _)]
    _ = (z ⋄ a) ⋄ r := by rw [bz]

theorem capture (r a b u : M) :
    (h r (h r ((u ⋄ r) ⋄ a) b) b ⋄ a) ⋄ r = (h r (u ⋄ r) b ⋄ a) ⋄ r := by
  have eq := L.weak_gate r a b (h r ((u ⋄ r) ⋄ a) b)
  rw [L.closed, L.action_idem] at eq
  exact eq.symm.trans (L.weak_gate r a b u)

/-! ## Exchange beneath a guard -/

private theorem prepend (b a d x : M) : b ⋄ h a x d = h (b ⋄ a) x d := by
  rw [L.expand]
  simpa only [L.closed] using L.split_reset a b (h a x d)

private theorem skip (r b a d u : M) : h r (h a (b ⋄ u) d) b = h r (h a u d) b := by
  rw [← L.source r b (h a (b ⋄ u) d), L.prepend, L.remove, ← L.prepend, L.source]

private theorem double (r b a d x : M) : h r (h a (h a x d) b) b = h r (h a x d) b := by
  rw [L.collapse, L.closed]

/-- Exchange still holds when the middle guard has its own root. -/
theorem exchange_under (r b a d c x : M) :
    h r (h a (h c x b) d) b = h r (h a (x ⋄ c) d) b := by
  rw [← L.double r b a d (h c x b), L.sym a (h a (h c x b) d) b,
    ← L.exchange a x c d b, L.double]

/-- The six-variable action-band law holds even on unprojected inputs. -/
theorem band (r a b c d x : M) :
    h r (h r (h r (x ⋄ a) b ⋄ c) d ⋄ a) b = h r (h r (x ⋄ c) d ⋄ a) b := by
  rw [L.move r c d b (x ⋄ a), L.move r a b d, ← L.move a c d b,
    L.project a b x, ← L.transport b a c _ (L.closed a x b),
    ← L.back a _ d b, L.skip, L.move a c d b, L.exchange_under, L.move r a b d]

/-- Recover every law used by the word-normalization proof. -/
theorem to_full : FiniteBasis.Laws f h where
  R1 := L.idem
  R2 := L.absorb
  R3 := L.repeat_right
  R4 := L.nested
  R5 := L.reset_exchange
  R6 := L.left_comm
  h_sym := L.sym
  h_minor := L.minor
  h_root := L.closed
  h_expand := L.expand
  h_split := L.split
  h_back := L.back
  h_reroot := L.reroot
  h_insert r a b := (L.insert r a b).symm
  project_join r a u v := by
    simpa only [L.repeat_right] using L.reset.distribute u v a r
  reset_split := L.split_reset
  root_preserve r u v := L.reset.e8 u v r
  F_closed r a b u := L.closed _ _ _
  F_join r a b u v := L.join r a b (u ⋄ r) (v ⋄ r)
  F_contract r a b u := by
    rw [L.closed, L.closed, L.repeat_right, L.reset.e8, L.insert]
    exact L.contract r a b u
  F_idem r a b u := L.action_idem r a b (u ⋄ r)
  F_band r a b c d u := L.band r a b c d (u ⋄ r)
  F_Ga r a b u := by rw [← L.back, L.repeat_right]
  F_Ka r a b u := by rw [L.move, L.right_minor]
  F_Kb r a b u := L.same_last r a b (u ⋄ r)
  F_ca r a b := by rw [← L.back, L.idem, L.insert]
  F_cb r a b := by rw [← L.back, L.source, L.insert]
  capture := L.capture
  weak_gate := L.weak_gate
  terminal r a b := L.collapse r r b a
  terminal_bound r a b := by
    rw [L.closed, L.repeat_right, L.repeat_right, L.reset.e8]
    exact L.terminal_bound r a b
  terminal_weak r a b := by rw [L.closed, L.closed, L.project, L.left_comm, L.idem]
  G_def r a u := (L.diagonal r a (u ⋄ r)).symm
  K_def r a u := by rw [L.repeat_right]
  G_root r u := by rw [L.repeat_right, L.repeat_right]
  K_root r u := by rw [L.right_minor, L.repeat_right]

end Laws
end KFOL.Owner.FiniteBasis.Ten
