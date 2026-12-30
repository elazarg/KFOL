module

public import KFOL.Rounds.Size.FourTransition

/-! # The local cycles at two and three

Each list contains all unit multiples of the displayed representatives.
The checks are proof terms reduced by the Lean kernel.
-/

@[expose] public section
noncomputable section
namespace KFOL.Rounds.Game.Size.Four

def classes (m : ℕ) (units : List ℕ) (rows : List Vector) : List Vector :=
  rows.flatMap fun r => units.map fun k => (r.scale k).rem m

def mod4 := classes 4 [1,3]
def mod3 := classes 3 [1,2]
def mod9 := classes 9 [1,2,4,5,7,8]

def W := mod4 [⟨1,1,2,1⟩,⟨1,3,2,3⟩]
def U := mod4 [⟨1,2,1,2⟩]
def V := mod4 [⟨2,1,1,3⟩,⟨2,1,3,3⟩]

def Two (v : Vector) := v.rem 4 ∈ W ∨ v.rem 4 ∈ U ∨ v.rem 4 ∈ V

def T₀ := mod3 [⟨1,0,1,2⟩]
def T₁ := mod3 [⟨1,2,1,1⟩]
def T₂ := mod3 [⟨1,1,1,0⟩]
def T₃ := mod9 [⟨0,0,1,0⟩,⟨0,3,1,3⟩,⟨0,6,1,6⟩]
def T₄ := mod9 [⟨0,1,0,1⟩,⟨3,1,0,7⟩,⟨6,1,0,4⟩]
def T₅ := mod9 [⟨1,0,0,2⟩]

def Three (v : Vector) := v.rem 3 ∈ T₀ ∨ v.rem 3 ∈ T₁ ∨ v.rem 3 ∈ T₂ ∨
  v.rem 9 ∈ T₃ ∨ v.rem 9 ∈ T₄ ∨ v.rem 9 ∈ T₅

variable {v : Vector} {g : ℕ}

theorem Two.seed : Two Four.seed := .inl (by decide)
theorem Three.seed : Three Four.seed := .inr (.inr (.inr (.inl (by decide))))

theorem Two.primitive (h : Two v) : v.rem 2 ≠ ⟨0,0,0,0⟩ := by
  rcases h with h | h | h <;> exact no_factor h (by decide) (by decide)

theorem Three.primitive (h : Three v) : v.rem 3 ≠ ⟨0,0,0,0⟩ := by
  rcases h with h | h | h | h | h | h <;> exact no_factor h (by decide) (by decide)

theorem Two.cancel (h : Two (v.scale g)) (opt : g = 1 ∨ g = 3) : Two v := by
  rcases opt with rfl | rfl
  · simpa using h
  rcases h with h | h | h
  · exact .inl (cancel_unit (k:=3) h (by decide) (by decide))
  · exact .inr (.inl (cancel_unit (k:=3) h (by decide) (by decide)))
  · exact .inr (.inr (cancel_unit (k:=3) h (by decide) (by decide)))

theorem Three.cancel (h : Three (v.scale g)) (opt : g = 1 ∨ g = 2) : Three v := by
  rcases opt with rfl | rfl
  · simpa using h
  rcases h with h | h | h | h | h | h
  · exact .inl (cancel_unit (k:=5) h (by decide) (by decide))
  · exact .inr (.inl (cancel_unit (k:=5) h (by decide) (by decide)))
  · exact .inr (.inr (.inl (cancel_unit (k:=5) h (by decide) (by decide))))
  · exact .inr (.inr (.inr (.inl (cancel_unit (k:=5) h (by decide) (by decide)))))
  · exact .inr (.inr (.inr (.inr (.inl (cancel_unit (k:=5) h (by decide) (by decide))))))
  · exact .inr (.inr (.inr (.inr (.inr (cancel_unit (k:=5) h (by decide) (by decide))))))

theorem Two.step (h : Two v) :
    ∃ (g : ℕ) (w : Vector), (g = 1 ∨ g = 2) ∧ w.scale g = v.next ∧ Two w := by
  rcases h with h | h | h
  · obtain ⟨w,e,t⟩ := transition (n:=4) (g:=1) (k:=1) (post:=U) h
      (by decide) (by decide) (by decide)
    exact ⟨1,w,.inl rfl,e,.inr (.inl t)⟩
  · obtain ⟨w,e,t⟩ := transition (n:=4) (g:=2) (k:=2) (post:=V) h
      (by decide) (by decide) (by decide)
    exact ⟨2,w,.inr rfl,e,.inr (.inr t)⟩
  · obtain ⟨w,e,t⟩ := transition (n:=4) (g:=1) (k:=1) (post:=W) h
      (by decide) (by decide) (by decide)
    exact ⟨1,w,.inl rfl,e,.inl t⟩

theorem Three.step (h : Three v) :
    ∃ (g : ℕ) (w : Vector), (g = 1 ∨ g = 3) ∧ w.scale g = v.next ∧ Three w := by
  rcases h with h | h | h | h | h | h
  · obtain ⟨w,e,t⟩ := transition (n:=3) (g:=1) (k:=1) (post:=T₁) h
      (by decide) (by decide) (by decide)
    exact ⟨1,w,.inl rfl,e,.inr (.inl t)⟩
  · obtain ⟨w,e,t⟩ := transition (n:=3) (g:=1) (k:=1) (post:=T₂) h
      (by decide) (by decide) (by decide)
    exact ⟨1,w,.inl rfl,e,.inr (.inr (.inl t))⟩
  · obtain ⟨w,e,t⟩ := transition (n:=9) (g:=1) (k:=3) (post:=T₃) h
      (by decide) (by decide) (by decide)
    exact ⟨1,w,.inl rfl,e,.inr (.inr (.inr (.inl t)))⟩
  · obtain ⟨w,e,t⟩ := transition (n:=9) (g:=1) (k:=1) (post:=T₄) h
      (by decide) (by decide) (by decide)
    exact ⟨1,w,.inl rfl,e,.inr (.inr (.inr (.inr (.inl t))))⟩
  · obtain ⟨w,e,t⟩ := transition (n:=9) (g:=1) (k:=1) (post:=T₅) h
      (by decide) (by decide) (by decide)
    exact ⟨1,w,.inl rfl,e,.inr (.inr (.inr (.inr (.inr t))))⟩
  · obtain ⟨w,e,t⟩ := transition (n:=3) (g:=3) (k:=1) (post:=T₀) h
      (by decide) (by decide) (by decide)
    exact ⟨3,w,.inr rfl,e,.inl t⟩

end KFOL.Rounds.Game.Size.Four
