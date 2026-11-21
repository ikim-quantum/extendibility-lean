import ExtendibilityPaper.Quantum.Basic

/-!
# Channel isomorphisms of constrained states

The inverse equations are required only on the specified state sets. This is
the meaning of the isomorphisms in manuscript Theorem `thm:isomorphism`.
Empty fibers are allowed. This module supplies algebraic infrastructure, not
a proof that the manuscript's geometric hypotheses produce such channels.
-/

noncomputable section
namespace ExtendibilityPaper

variable {A B C : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

abbrev StateSet (A : Type*) [Fintype A] [DecidableEq A] := Set (QState A)

/-- Convexity is convexity of the underlying density matrices. -/
def StateSet.IsConvex (S : StateSet A) : Prop := Convex ℝ (QState.val '' S)

/-- Actual CPTP representatives that are mutually inverse on the given fibers. -/
structure ChannelIso (S : StateSet A) (T : StateSet B) where
  forward : QChannel A B
  backward : QChannel B A
  forward_mem : ∀ ρ ∈ S, forward.mapState ρ ∈ T
  backward_mem : ∀ τ ∈ T, backward.mapState τ ∈ S
  backward_forward : ∀ ρ ∈ S, backward.mapState (forward.mapState ρ) = ρ
  forward_backward : ∀ τ ∈ T, forward.mapState (backward.mapState τ) = τ

namespace ChannelIso
variable {S : StateSet A} {T : StateSet B} {U : StateSet C}

def toEquiv (e : ChannelIso S T) : S ≃ T where
  toFun ρ := ⟨e.forward.mapState ρ.val, e.forward_mem ρ.val ρ.property⟩
  invFun τ := ⟨e.backward.mapState τ.val, e.backward_mem τ.val τ.property⟩
  left_inv ρ := Subtype.ext (e.backward_forward ρ.val ρ.property)
  right_inv τ := Subtype.ext (e.forward_backward τ.val τ.property)

def refl (S : StateSet A) : ChannelIso S S where
  forward := QChannel.id
  backward := QChannel.id
  forward_mem := by simp
  backward_mem := by simp
  backward_forward := by simp
  forward_backward := by simp

def symm (e : ChannelIso S T) : ChannelIso T S where
  forward := e.backward
  backward := e.forward
  forward_mem := e.backward_mem
  backward_mem := e.forward_mem
  backward_forward := e.forward_backward
  forward_backward := e.backward_forward

def trans (e : ChannelIso S T) (f : ChannelIso T U) : ChannelIso S U where
  forward := f.forward.comp e.forward
  backward := e.backward.comp f.backward
  forward_mem := by
    intro ρ hρ
    simpa using f.forward_mem _ (e.forward_mem ρ hρ)
  backward_mem := by
    intro ρ hρ
    simpa using e.backward_mem _ (f.backward_mem ρ hρ)
  backward_forward := by
    intro ρ hρ
    simp only [QChannel.mapState_comp]
    rw [f.backward_forward _ (e.forward_mem ρ hρ), e.backward_forward ρ hρ]
  forward_backward := by
    intro ρ hρ
    simp only [QChannel.mapState_comp]
    rw [e.forward_backward _ (f.backward_mem ρ hρ), f.forward_backward ρ hρ]

theorem nonempty_iff (e : ChannelIso S T) : S.Nonempty ↔ T.Nonempty := by
  constructor
  · rintro ⟨ρ, hρ⟩
    exact ⟨_, e.forward_mem ρ hρ⟩
  · rintro ⟨ρ, hρ⟩
    exact ⟨_, e.backward_mem ρ hρ⟩

theorem subsingleton_iff (e : ChannelIso S T) : S.Subsingleton ↔ T.Subsingleton := by
  constructor
  · intro h ρ hρ τ hτ
    have hh := h (e.backward_mem ρ hρ) (e.backward_mem τ hτ)
    have hh' := congrArg e.forward.mapState hh
    simpa only [e.forward_backward ρ hρ, e.forward_backward τ hτ] using hh'
  · intro h ρ hρ τ hτ
    have hh := h (e.forward_mem ρ hρ) (e.forward_mem τ hτ)
    have hh' := congrArg e.backward.mapState hh
    simpa only [e.backward_forward ρ hρ, e.backward_forward τ hτ] using hh'

end ChannelIso
end ExtendibilityPaper
