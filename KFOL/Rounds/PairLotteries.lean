module

public import KFOL.Rounds.PairExperiment
public import KFOL.Rounds.Scalar.Synthesis
public import KFOL.Rounds.Scalar.Fragment
public import KFOL.Rounds.Scalar.Security

/-! # Arbitrary rational winner distributions with at most two active players -/

@[expose] public section
noncomputable section

namespace KFOL.Rounds.Game.PairGate
open GameTheory GameTheory.Math.Probability Scalar
open GameTheory.Languages.Bridges.FOSGToEFG

universe u
variable {Role : Type u} [DecidableEq Role] [Fintype Role]

def small : Game Role → Prop
  | .leaf _ => True
  | .round sizes next => (∀ i, sizes i ≤ 1) ∧
      (∃ i j, ∀ x, x ≠ i → x ≠ j → sizes x = 0) ∧ ∀ a, small (next a)

omit [Fintype Role] [DecidableEq Role] in
theorem small_of_pair {G : Game Role} {i j : Role} (hp : G.UsesOnly i j)
    (hb : G.BooleanMenus) : small G := by
  induction G with
  | leaf => trivial
  | round sizes next ih =>
    exact ⟨hb.1, ⟨i,j,hp.1⟩, fun a => ih a (hp.2 a) (hb.2 a)⟩

omit [Fintype Role] in
theorem small_gate (i j : Role) {G L R B : Game Role} (hg : small G)
    (hl : small L) (hr : small R) (hb : small B) : small (gate i j G L R B) := by
  refine ⟨fun x => by simp [binarySizes]; split <;> omega,
    ⟨i,j,fun x hi hj => by simp [binarySizes,hi,hj]⟩, ?_⟩
  intro a
  dsimp only [gate]
  split <;> split <;> assumption

structure Ticket (order : ExplicitOrder Role) (p : Role → ℚ) where
  game : Game Role
  law : PMF Role
  size : small game
  unique : game.sequentialValues order = {law}
  pays : ∀ x, weights law x = (p x : ℝ)

private theorem midpoint (x y a b : ℝ) :
    eval x y a b b a = (x*y+(1-x)*(1-y)) * (a-b) + b := by
  unfold eval avg
  ring

/-- Two players preferring opposite continuations force equal total mass
on the two diagonals, regardless of their payoff magnitudes. -/
theorem fair (i j : Role) (hne : i ≠ j) (p q : PMF Role) (μ : Profile2 i j)
    (hi : weights q i < weights p i) (hj : weights p j < weights q j)
    (nash : IsNash (stageForm (binarySizes i j) (table i j hne p q q p)).mixed
      (euPreference (fun winner a => winnerPayoff id a winner)) μ) (a : Role) :
    weights ((independentProduct μ).bind (table i j hne p q q p)) a =
      (weights p a + weights q a)/2 := by
  have h := (Observed.stage_nash_iff _ _ μ).mp nash
  have row := h i (menuMixture i j i (Or.inl rfl) (1/2) (by norm_num) (by norm_num))
  have col := h j (menuMixture i j j (Or.inr rfl) (1/2) (by norm_num) (by norm_num))
  have eq (ν : Profile2 i j) (w : Role) :
      (((independentProduct ν).bind (table i j hne p q q p)) w).toReal =
        eval (zeroProbability ν i) (zeroProbability ν j)
          (weights p w) (weights q w) (weights q w) (weights p w) :=
    coordinate i j hne p q q p ν w
  simp only [eq, zeroProbability_update_mixture, zeroProbability_update_other i j i j hne.symm,
    zeroProbability_update_other i j j i hne, midpoint] at row col
  rw [coordinate,midpoint]
  set x := zeroProbability μ i
  set y := zeroProbability μ j
  have half : x*y+(1-x)*(1-y) = 1/2 := by
    apply le_antisymm
    · by_contra! bad
      linarith only [col, mul_pos (sub_pos.mpr bad) (sub_pos.mpr hj)]
    · by_contra! bad
      linarith only [row, mul_pos (sub_pos.mpr bad) (sub_pos.mpr hi)]
  rw [half]
  ring

variable {order : ExplicitOrder Role}

def merge {p q : Role → ℚ} (P : Ticket order p) (Q : Ticket order q)
    (i j : Role) (hi : q i < p i) (hj : p j < q j)
    (t : Role → ℚ) (ht : ∀ x, p x + q x = 2 * t x) : Ticket order t := by
  have ne : i ≠ j := by rintro rfl; exact hi.not_ge hj.le
  let G := gate i j P.game Q.game Q.game P.game
  have all (w : PMF Role) (hw : w ∈ G.sequentialValues order) (x : Role) :
      weights w x = (t x : ℝ) := by
    obtain ⟨l,hl,μ,hn,rfl⟩ := (gate_values i j ne _ _ _ _ order _ _ _
      Q.unique Q.unique P.unique w).mp hw
    rw [P.unique,Set.mem_singleton_iff] at hl
    subst l
    have ga : weights Q.law i < weights P.law i := by
      rw [P.pays,Q.pays]; exact_mod_cast hi
    have gb : weights P.law j < weights Q.law j := by
      rw [P.pays,Q.pays]; exact_mod_cast hj
    rw [fair i j ne P.law Q.law μ ga gb hn, P.pays, Q.pays]
    apply (div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
    rw [mul_comm]
    exact_mod_cast ht x
  let w := (G.sequentialValues_nonempty order).choose
  have hw : w ∈ G.sequentialValues order := (G.sequentialValues_nonempty order).choose_spec
  refine ⟨G,w,small_gate i j P.size Q.size Q.size P.size,?_,all w hw⟩
  ext z
  constructor
  · intro hz
    exact weights_injective (funext fun x => (all z hz x).trans (all w hw x).symm)
  · rintro rfl
    exact hw

def atom (i : Role) (x : Role) : ℚ := if x = i then 1 else 0

def pair (i j : Role) (a : ℚ) (x : Role) : ℚ := a * atom i x + (1-a) * atom j x

omit [Fintype Role] in
@[simp] theorem atom_self (i : Role) : atom i i = 1 := ite_eq_left rfl

omit [Fintype Role] in
theorem atom_ne {i j : Role} (h : j ≠ i) : atom i j = 0 := ite_eq_right h

theorem pair_sum (i j : Role) (a : ℚ) : ∑ x, pair i j a x = 1 := by
  simp [pair, atom, Finset.sum_add_distrib]

omit [Fintype Role] in
theorem pair_pos (i j : Role) {a : ℚ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (x : Role) :
    0 ≤ pair i j a x := by
  unfold pair atom
  split <;> split <;> simp <;> linarith

private theorem small_support (p : Role → ℚ) (hp : ∀ x, 0 ≤ p x) (sum : ∑ x, p x = 1)
    (i : Role) (_hi : 0 < p i) (j : Role) (hj : 0 < p j) (ne : i ≠ j)
    (other : ∀ x, x ≠ i → x ≠ j → p x = 0) (ord : ExplicitOrder Role) :
    Nonempty (Ticket ord p) := by
  have hs : p i + p j = 1 := by
    have eq : ∑ x, p x = ∑ x ∈ ({i,j} : Finset Role), p x :=
      (Finset.sum_subset (Finset.subset_univ _) (by
        intro x _ hx
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
        exact other x hx.1 hx.2)).symm
    rw [eq] at sum
    simpa [ne] using sum
  obtain ⟨term,_,he⟩ := exists_rational_game i j ne (p i) (hp i) (by linarith) ord
  refine ⟨⟨term.game i j, _, small_of_pair (term.usesOnly_game i j)
    (term.booleanMenus_game i j), he, ?_⟩⟩
  intro x
  unfold weights
  by_cases xi : x = i
  · subst x; rw [distribution_a _ _ ne]
  by_cases xj : x = j
  · subst x; rw [distribution_b _ _ ne, ← show 1-p i = p j by linarith]; push_cast; rfl
  simp [distribution_other i j x xi xj, other x xi xj]


private def splitLaw (p : Role → ℚ) (i j z x : Role) :=
  p x + p i * atom i x - p j * atom j x + (p j - p i) * atom z x

theorem atom_sum (i : Role) : ∑ x, atom i x = 1 := by simp [atom]

/-- An exact realization with at most two active roles per round. Split
at two positive entries and let a largest entry absorb the imbalance.
Each half loses a support element and the denominator need not grow. -/
theorem realize (ord : ExplicitOrder Role) (p : Role → ℚ) (hp : ∀ x, 0 ≤ p x)
    (sum : ∑ x, p x = 1) : Nonempty (Ticket ord p) := by
  let S (q : Role → ℚ) := Finset.univ.filter fun x => 0 < q x
  have mem (q : Role → ℚ) (x : Role) : x ∈ S q ↔ 0 < q x := by simp [S]
  suffices ∀ n (q : Role → ℚ), (∀ x, 0 ≤ q x) → ∑ x, q x = 1 →
      (S q).card ≤ n → Nonempty (Ticket ord q) from this _ p hp sum le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hq hs hn
    have nz : (S q).Nonempty := by
      by_contra bad
      have hzero (x : Role) : q x = 0 :=
        le_antisymm (le_of_not_gt fun h => bad ⟨x,(mem q x).mpr h⟩) (hq x)
      simp [hzero] at hs
    obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image (S q) q nz
    by_cases many : 2 < (S q).card
    · have more : 1 < ((S q).erase z).card := by
        rw [Finset.card_erase_of_mem hz]; omega
      obtain ⟨i,j,hi,hj,ij⟩ := Finset.one_lt_card_iff.mp more
      obtain ⟨iz,im⟩ := Finset.mem_erase.mp hi
      obtain ⟨jz,jm⟩ := Finset.mem_erase.mp hj
      have half (a b : Role) (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z)
          (ha : a ∈ S q) (hb : b ∈ S q) :
          Nonempty (Ticket ord (splitLaw q a b z)) := by
        have sub : S (splitLaw q a b z) ⊆ (S q).erase b := by
          intro x hx
          rw [mem] at hx
          by_cases xb : x = b
          · subst x; simp [splitLaw,atom,ab.symm,bz] at hx
          refine Finset.mem_erase.mpr ⟨xb,?_⟩
          by_cases xa : x = a
          · exact xa ▸ ha
          by_cases xz : x = z
          · exact xz ▸ hz
          rw [mem]
          simpa [splitLaw,atom,xa,xb,xz] using hx
        have lt : ((S q).erase b).card < n := by
          rw [Finset.card_erase_of_mem hb]; omega
        refine ih _ lt _ ?_ ?_ (Finset.card_le_card sub)
        · intro x
          by_cases xa : x = a
          · subst x
            simp [splitLaw,atom,ab,az]
            linarith [hq a]
          by_cases xb : x = b
          · subst x; simp [splitLaw,atom,ab.symm,bz]
          by_cases xz : x = z
          · subst x
            simp [splitLaw,atom,az.symm,bz.symm]
            linarith [hmax a ha,hq b]
          simpa [splitLaw,atom,xa,xb,xz] using hq x
        · simp only [splitLaw, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, atom_sum, hs]
          ring
      obtain ⟨L⟩ := half i j ij iz jz im jm
      obtain ⟨R⟩ := half j i ij.symm jz iz jm im
      refine ⟨merge L R i j ?_ ?_ q ?_⟩
      · simp [splitLaw,atom,ij,iz]
        linarith [(mem q i).mp im]
      · simp [splitLaw,atom,ij.symm,jz]
        linarith [(mem q j).mp jm]
      · intro x; unfold splitLaw; ring
    by_cases two : 1 < (S q).card
    · obtain ⟨i,j,ne,e⟩ := Finset.card_eq_two.mp (show (S q).card = 2 by omega)
      refine small_support q hq hs i ((mem q i).mp (by simp [e]))
        j ((mem q j).mp (by simp [e])) ne ?_ ord
      intro x xi xj
      exact le_antisymm (le_of_not_gt fun h => by
        have := (mem q x).mpr h; simp [e,xi,xj] at this) (hq x)
    have single : S q = {z} := by
      obtain ⟨w,hw⟩ := Finset.card_eq_one.mp (show (S q).card = 1 by
        have := Finset.card_pos.mpr nz; omega)
      rw [hw, Finset.mem_singleton] at hz
      rw [hz, hw]
    have other (x : Role) (h : x ≠ z) : q x = 0 :=
      le_antisymm (le_of_not_gt fun hx => h (by simpa [single] using (mem q x).mpr hx)) (hq x)
    have qz : q z = 1 := by
      rw [← hs]
      exact (Finset.sum_eq_single z (fun x _ hx => other x hx) (by simp)).symm
    refine ⟨⟨.leaf z, PMF.pure z, trivial, sequentialValues_leaf z ord, ?_⟩⟩
    intro x
    by_cases hx : x = z
    · subst x; simp [weights, qz]
    · simp [weights, PMF.pure_apply, hx, other x hx]

end KFOL.Rounds.Game.PairGate
