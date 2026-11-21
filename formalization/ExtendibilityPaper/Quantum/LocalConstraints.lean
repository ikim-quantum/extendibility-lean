import ExtendibilityPaper.Quantum.FiniteSystem
import ExtendibilityPaper.Quantum.Mixture
import ExtendibilityPaper.Quantum.Convexity

/-!
# Local reference constraints and positive outer witnesses

A visible information-convex state is the restriction of one positive,
normalized witness satisfying all the specified local references at once.
Pairwise compatibility of references is not used as a substitute for this
existence requirement.
-/
noncomputable section
namespace ExtendibilityPaper
open FiniteSystem
variable {Ω : Type*} [DecidableEq Ω]
variable (H : Ω → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

structure LocalConstraints (W : Finset Ω) (ι : Type*) where
  patch : ι → Finset Ω
  patch_subset : ∀ i, patch i ⊆ W
  reference : ∀ i, QState (Basis H (patch i))

namespace LocalConstraints
variable {H} {W Y Z : Finset Ω} {ι : Type*}

def IsConsistent (D : LocalConstraints H W ι) (ρ : QState (Basis H W)) : Prop :=
  ∀ i, restrictState (D.patch_subset i) ρ = D.reference i

def witnessStates (D : LocalConstraints H W ι) : StateSet (Basis H W) :=
  {ρ | D.IsConsistent ρ}

/-- The required witness exists on all of W, beyond the visible set Y. -/
def informationConvex (D : LocalConstraints H W ι) (hY : Y ⊆ W) : StateSet (Basis H Y) :=
  visibleStates D.witnessStates (restriction hY)

theorem mem_informationConvex_iff (D : LocalConstraints H W ι) (hY : Y ⊆ W)
    (ρ : QState (Basis H Y)) :
    ρ ∈ D.informationConvex hY ↔
      ∃ σ : QState (Basis H W), D.IsConsistent σ ∧ restrictState hY σ = ρ := Iff.rfl

theorem witnessStates_convex (D : LocalConstraints H W ι) : D.witnessStates.IsConvex := by
  apply (StateSet.isConvex_iff_mix _).mpr
  intro ρ hρ σ hσ a b ha hb hab i
  change (restriction (D.patch_subset i)).mapState (ρ.mix σ a b ha hb hab) = _
  rw [QChannel.mapState_mix]
  change (restrictState (D.patch_subset i) ρ).mix
    (restrictState (D.patch_subset i) σ) a b ha hb hab = _
  rw [hρ i, hσ i, QState.mix_self]

theorem informationConvex_convex (D : LocalConstraints H W ι) (hY : Y ⊆ W) :
    (D.informationConvex hY).IsConvex :=
  visibleStates_convex _ _ D.witnessStates_convex

/-- Nested restriction uses the same positive witness. -/
theorem restrict_mem (D : LocalConstraints H W ι) (hY : Y ⊆ W) (hZ : Z ⊆ Y)
    (ρ : QState (Basis H Y)) (hρ : ρ ∈ D.informationConvex hY) :
    restrictState hZ ρ ∈ D.informationConvex (hZ.trans hY) := by
  obtain ⟨σ, hσ, rfl⟩ := hρ
  exact ⟨σ, hσ, (restrictState_trans hY hZ σ).symm⟩

/-- The visible set is nonempty exactly when a genuine constrained witness exists. -/
theorem informationConvex_nonempty_iff (D : LocalConstraints H W ι) (hY : Y ⊆ W) :
    (D.informationConvex hY).Nonempty ↔ ∃ σ, D.IsConsistent σ := by
  constructor
  · rintro ⟨ρ, σ, hσ, _⟩
    exact ⟨σ, hσ⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨restrictState hY σ, σ, hσ, rfl⟩

/-- Any reference patch has at most one visible state, without assuming admission. -/
theorem reference_informationConvex_subsingleton (D : LocalConstraints H W ι) (i : ι) :
    (D.informationConvex (D.patch_subset i)).Subsingleton := by
  rintro ρ ⟨σ, hσ, rfl⟩ τ ⟨ω, hω, rfl⟩
  exact (hσ i).trans (hω i).symm

/-- Interpret the same supplied references in a different host containing every patch. -/
def onHost (D : LocalConstraints H W ι) (V : Finset Ω)
    (hp : ∀ i, D.patch i ⊆ V) : LocalConstraints H V ι where
  patch := D.patch
  patch_subset := hp
  reference := D.reference

/-- Shrinking a witness is sound when all required patches are still present. -/
theorem IsConsistent.restrict {D : LocalConstraints H W ι}
    {ρ : QState (Basis H W)} (hρ : D.IsConsistent ρ)
    (hV : Y ⊆ W) (hp : ∀ i, D.patch i ⊆ Y) :
    (D.onHost Y hp).IsConsistent (restrictState hV ρ) := by
  intro i
  change restrictState (hp i) (restrictState hV ρ) = D.reference i
  rw [restrictState_trans]
  exact hρ i

/-- Reducing the outer witness gives inclusion, without claiming extendibility
of arbitrary states from the smaller host. -/
theorem informationConvex_mono_host (D : LocalConstraints H W ι)
    (hY : Y ⊆ W) (hp : ∀ i, D.patch i ⊆ Y) (hZ : Z ⊆ Y) :
    D.informationConvex (hZ.trans hY) ⊆ (D.onHost Y hp).informationConvex hZ := by
  rintro ρ ⟨σ, hσ, rfl⟩
  exact ⟨restrictState hY σ, hσ.restrict hY hp, restrictState_trans hY hZ σ⟩

end LocalConstraints
end ExtendibilityPaper
