module

public import KFOL.Owner.Several.Neutral
public import KFOL.Owner.Several.Five

/-! # Choosing a source and an observer

For each possible observer, either one failed test or one blocker at
each source is enough to exclude it. Treat one player separately to
fit the two sources and all these witnesses in 2K+2 slots.
-/

@[expose] public section

namespace KFOL.Owner.Several

variable {D M R : Type*} {ι : D ↪ R} {A : Ops D M} {n : ℕ} {r : M}
  {p : Cut A r} {S V : Finset M} {i : D} {a b t : M}

namespace Cut

def Permits (p : Cut A r) (V : Finset M) (d : D) : Prop :=
  ∀ t ∈ V, ¬p.win t → p.Absorbs (some d) t

def Clear (p : Cut A r) (ι : D ↪ R) (V : Finset M) (e : M) (k : R) : Prop :=
  ∀ d, ι d = k → p.Permits V d ∧ ∀ x ∈ V, p.win (A.h d r e x)

def Chooses (p : Cut A r) (ι : D ↪ R) (V : Finset M) (a b : M) : Prop :=
  ∃ e k, (e = a ∨ e = b) ∧ p.win e ∧ p.Clear ι V e k ∧
    (∀ t ∈ V, p.Neutral t → ∃ s, s ∉ Set.range ι ∧ k ≠ s)

theorem outside {k : R} (hk : k ∉ Set.range ι) (hit : p.win a ∨ p.win b)
    (ok : ∀ t ∈ V, p.Neutral t → ∃ s, s ∉ Set.range ι ∧ k ≠ s) :
    p.Chooses ι V a b := by
  have cl (e : M) : p.Clear ι V e k := fun d h => (hk ⟨d,h⟩).elim
  exact hit.elim (fun h => ⟨a,k,.inl rfl,h,cl _,ok⟩) (fun h => ⟨b,k,.inr rfl,h,cl _,ok⟩)

theorem exclude_source (d : D) (pass : p.Permits V d)
    (bad : p.win a → ¬p.Clear ι V a (ι d)) :
    ∃ v : M, ∀ S : Finset M, a ∈ S → v ∈ S →
      ∀ w : Picture ι p S, w.Paid a → w.k ≠ ι d := by
  by_cases h : p.win a
  · have obs : ¬∀ x ∈ V, p.win (A.h d r a x) := by
      intro all
      apply bad h
      intro e he
      obtain rfl := ι.injective he
      exact ⟨pass,all⟩
    push Not at obs
    obtain ⟨x,_,no⟩ := obs
    exact ⟨x,fun _ ha hx w pay => Ne.symm (w.blocks ha hx pay no).1⟩
  · exact ⟨a,fun _ ha _ w pay => (h (w.detects ha pay)).elim⟩

theorem exclude_test (sat : p.Saturated V (A.h i r a b)) (d : D) (bad : ¬p.Permits V d) :
    ∃ t : M, ∀ S : Finset M, a ∈ S → b ∈ S → t ∈ S →
      ∀ w : Picture ι p S, w.Sees i a b → w.k ≠ ι d := by
  unfold Permits at bad
  push Not at bad
  obtain ⟨u,mem,loss,no⟩ := bad
  exact ⟨u,fun _ ha hb hu w hw eq =>
    no (sat.record _ _ mem loss (w.passes ha hb hw d hu (.inl eq)))⟩

theorem exclude_pair (sat : p.Saturated V (A.h i r a b))
    (bad : ∀ e, e = a ∨ e = b → p.win e → ∀ d, ¬p.Clear ι V e (ι d)) (d : D) :
    ∃ u v : M, ∀ S : Finset M, a ∈ S → b ∈ S → u ∈ S → v ∈ S →
      ∀ w : Picture ι p S, w.Sees i a b → w.k ≠ ι d := by
  by_cases pass : p.Permits V d
  · obtain ⟨u,hu⟩ := exclude_source d pass (fun h => bad a (.inl rfl) h d)
    obtain ⟨v,hv⟩ := exclude_source d pass (fun h => bad b (.inr rfl) h d)
    exact ⟨u,v,fun S ha hb mu mv w hw =>
      (w.source hw).elim (hu S ha mu w) (hv S hb mv w)⟩
  · obtain ⟨t,ht⟩ := exclude_test (ι := ι) sat d pass
    exact ⟨t,t,fun S ha hb h _ => ht S ha hb h⟩

variable [Fintype R] [Fintype D]

/-- Exclude a special player at the price of one input. Each of the other
players can then be charged at most two inputs. -/
theorem select_pair (sat : p.Saturated V (A.h i r a b)) (wide : 2 * Fintype.card R + 2 ≤ n)
    (s : R) (all : ∀ k, k ≠ s → k ∈ Set.range ι) (t : M)
    (pick : ∀ S : Finset M, S.card ≤ n → r ∈ S → a ∈ S → b ∈ S → t ∈ S →
      ∃ w : Picture ι p S, w.Sees i a b ∧ w.k ≠ s) :
    ∃ e, (e = a ∨ e = b) ∧ p.win e ∧ ∃ d, p.Clear ι V e (ι d) := by
  classical
  by_contra! bad
  choose f g hg using exclude_pair sat bad
  let ds := Finset.univ.filter (fun d => ι d ≠ s)
  have cnt : ds.card < Fintype.card R := by
    have sub : ds.image ι ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ _, ?_⟩
      intro he
      obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp (he (Finset.mem_univ s))
      exact (Finset.mem_filter.mp hd).2 eq
    simpa only [Finset.card_image_of_injective _ ι.injective,Finset.card_univ]
      using Finset.card_lt_card sub
  let rest := ds.image f ∪ ds.image g
  let S := insert r (insert a (insert b (insert t rest)))
  have small : S.card ≤ n := by
    have h0 : rest.card ≤ ds.card + ds.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    have h1 := Finset.card_insert_le t rest
    have h2 := Finset.card_insert_le b (insert t rest)
    have h3 := Finset.card_insert_le a (insert b (insert t rest))
    have h4 := Finset.card_insert_le r (insert a (insert b (insert t rest)))
    unfold S
    omega
  have ha : a ∈ S := by simp [S]
  have hb : b ∈ S := by simp [S]
  obtain ⟨w,hw,ne⟩ := pick S small (by simp [S]) ha hb (by simp [S])
  obtain ⟨d,hd⟩ := all w.k ne
  have mem : d ∈ ds := Finset.mem_filter.mpr ⟨Finset.mem_univ d,hd ▸ ne⟩
  have sub : rest ⊆ S := by
    intro x hx
    simp [S,hx]
  exact hg d S ha hb (sub (Finset.mem_union_left _ (Finset.mem_image_of_mem _ mem)))
    (sub (Finset.mem_union_right _ (Finset.mem_image_of_mem _ mem))) w hw hd.symm

theorem select_single (h : Transfers (players ι) A n) (wide : 2 * Fintype.card R + 2 ≤ n)
    (all : Function.Surjective ι) (pass : ∀ d, p.Permits V d) (hit : p.win a) :
    ∃ d, p.Clear ι V a (ι d) := by
  classical
  by_contra! bad
  choose f hf using fun d => exclude_source d (pass d) (a := a) (fun _ => bad d)
  let rest := Finset.univ.image f
  let S := insert r (insert a rest)
  have small : S.card ≤ n := by
    have h0 : rest.card ≤ Fintype.card D :=
      Finset.card_image_le.trans (le_of_eq Finset.card_univ)
    have h1 := Finset.card_insert_le a rest
    have h2 := Finset.card_insert_le r (insert a rest)
    have h3 := Fintype.card_le_of_injective ι ι.injective
    unfold S
    omega
  have ha : a ∈ S := by simp [S]
  obtain ⟨w,hw⟩ := h.picture p S small (by simp [S]) ha hit
  obtain ⟨d,hd⟩ := all w.k
  have mem : f d ∈ rest := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact hf d S ha (by simp [S,mem]) w hw hd.symm

omit [Fintype D] in
theorem Saturated.has_source (sat : p.Saturated V (A.h i r a b)) (L : Paths A) :
    p.win a ∨ p.win b := by
  have h := (L.laws i).terminal_bound r a b
  simp only [(L.laws i).R3] at h
  have z := (p.join (A.h i r a b) (A.f (A.f a r) (A.f b r))).mpr (.inl sat.hit)
  rw [h,p.join] at z
  exact z

theorem Saturated.choose (sat : p.Saturated V (A.h i r a b)) (L : Paths A)
    (h : Transfers (players ι) A n) (n5 : 5 ≤ n)
    (wide : ¬TwoOutside ι → 2 * Fintype.card R + 2 ≤ n) :
    p.Chooses ι V a b := by
  classical
  have hit := sat.has_source L
  by_cases two : TwoOutside ι
  · obtain ⟨k,s,hk,hs,ne⟩ := two
    exact outside hk hit (fun _ _ _ => ⟨s,hs,ne⟩)
  have size := wide two
  by_cases neutral : ∃ t ∈ V, p.Neutral t
  · obtain ⟨t,ht,nt⟩ := neutral
    let S : Finset M := {r,a,b,t}
    have small : S.card ≤ n := by
      apply (Finset.card_insert_le _ _).trans
      have h1 := Finset.card_insert_le a ({b,t} : Finset M)
      have h2 := Finset.card_insert_le b ({t} : Finset M)
      simp only [Finset.card_singleton] at h2
      omega
    obtain ⟨_,_,s,hs,_⟩ := Neutral.witness h sat ht nt S small
      (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
    have all : ∀ k, k ≠ s → k ∈ Set.range ι := by
      intro k ne
      by_contra hk
      exact two ⟨k,s,hk,hs,ne⟩
    have pick : ∀ T : Finset M, T.card ≤ n → r ∈ T → a ∈ T → b ∈ T → t ∈ T →
        ∃ w : Picture ι p T, w.Sees i a b ∧ w.k ≠ s := by
      intro T bound rr aa bb tt
      obtain ⟨w,hw,c,hc,ne⟩ := Neutral.witness h sat ht nt T bound rr aa bb tt
      have eq : c = s := Classical.byContradiction fun hn => hc (all c hn)
      exact ⟨w,hw,eq ▸ ne⟩
    obtain ⟨e,he,pay,d,ok⟩ := select_pair sat size s all t pick
    exact ⟨e,ι d,he,pay,ok,fun _ _ _ => ⟨s,hs,fun eq => hs ⟨d,eq⟩⟩⟩
  have noNeutral (k : R) : ∀ t ∈ V, p.Neutral t → ∃ s, s ∉ Set.range ι ∧ k ≠ s :=
    fun t ht nt => (neutral ⟨t,ht,nt⟩).elim
  by_cases all : Function.Surjective ι
  · suffices found : ∃ e, (e = a ∨ e = b) ∧ p.win e ∧ ∃ d, p.Clear ι V e (ι d) by
      obtain ⟨e,he,pay,d,ok⟩ := found
      exact ⟨e,ι d,he,pay,ok,noNeutral _⟩
    by_cases pass : ∀ d, p.Permits V d
    · rcases hit with ha | hb
      · exact ⟨a,.inl rfl,ha,select_single h size all pass ha⟩
      · exact ⟨b,.inr rfl,hb,select_single h size all pass hb⟩
    push Not at pass
    obtain ⟨d,bad⟩ := pass
    obtain ⟨t,ex⟩ := exclude_test (ι := ι) sat d bad
    apply select_pair sat size (ι d) (fun k _ => all k) t
    intro S bound rr aa bb tt
    obtain ⟨w,hw⟩ := h.pair_picture p S bound rr aa bb sat.hit
    exact ⟨w,hw,ex S aa bb tt w hw⟩
  · obtain ⟨k,hk⟩ := not_forall.mp all
    exact outside hk hit (noNeutral k)

end Cut
end KFOL.Owner.Several
