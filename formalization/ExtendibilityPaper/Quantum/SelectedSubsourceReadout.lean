import ExtendibilityPaper.Quantum.ImmersedSourcePullback
import ExtendibilityPaper.Quantum.TameSelectedStateFamily

/-!
# Selected information-convex readouts from an arbitrary host source

A completed tame subsource may be embedded in a different compact host:
for example, one of the two embedded subannuli inside a doubled source.
The visible readout is a literal partial trace in source occurrences. Its
positive selected witness is obtained from the actual host witness.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SelectedSubsourceReadout
open Geometry Geometry.TameParameterSpace WorkingCollar
open TameStateFamily ImmersedConstraints FiniteSystem

universe u v w z
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {P : Type z} [TopologicalSpace P] [CompactSpace P]
variable {t : Source H P} {p : Point b R} {a : ℝ} {ha : 0≤a} {haR : a<R}
variable (e : SourceEmbedding (workingSource H p a ha haR) t)

/-- Restrict to the embedded original source and retain its own tensor
coordinates, even when its physical image overlaps another source sheet. -/
def channel {V : Set P} (hV : e.map '' visibleRegion b a ⊆ V) :
    QChannel (t.RegionBasis V) (OriginalBasis (H:=H) p) :=
  (toOriginal a ha haR p).comp (e.pullback hV)

theorem channel_restrict {V W : Set P}
    (hV : e.map '' visibleRegion b a ⊆ V) (hVW : V ⊆ W)
    (X : Operator (t.RegionBasis W)) :
    (channel e hV).toLinearMap ((t.restriction hVW).toLinearMap X) =
      (channel e (hV.trans hVW)).toLinearMap X := by
  exact congrArg (toOriginal a ha haR p).toLinearMap
    (e.pullback_restriction hV hVW X)

theorem channel_restrict_ancilla {V W : Set P}
    (hV : e.map '' visibleRegion b a ⊆ V) (hVW : V ⊆ W)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × t.RegionBasis W)) :
    ((channel e hV).ancilla A).toLinearMap (((t.restriction hVW).ancilla A).toLinearMap X) =
      ((channel e (hV.trans hVW)).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (channel_restrict e hV hVW (Matrix.bipartiteBlock X i j)) x) y

variable (K : Set N) {r : ℝ}

/-- The selected positive witness has exactly the visible original readout. -/
theorem witnessReadout_pullback {W : Set P}
    (hW : e.map '' selectedWitnessRegion b a K (2*r) ⊆ W)
    (X : Operator (t.RegionBasis W)) :
    (TameSelectedStateFamily.witnessReadout a ha haR K r p).toLinearMap
      ((e.pullback hW).toLinearMap X) =
    (channel e ((Set.image_mono (visibleRegion_subset_selectedWitnessRegion b a K (2*r))).trans hW)).toLinearMap X := by
  exact congrArg (toOriginal a ha haR p).toLinearMap
    (e.restriction_pullback (visibleRegion_subset_selectedWitnessRegion b a K (2*r)) hW X)

theorem witnessReadout_pullback_ancilla {W : Set P}
    (hW : e.map '' selectedWitnessRegion b a K (2*r) ⊆ W)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × t.RegionBasis W)) :
    ((TameSelectedStateFamily.witnessReadout a ha haR K r p).ancilla A).toLinearMap
      (((e.pullback hW).ancilla A).toLinearMap X) =
    ((channel e ((Set.image_mono (visibleRegion_subset_selectedWitnessRegion b a K (2*r))).trans hW)).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (witnessReadout_pullback e K hW (Matrix.bipartiteBlock X i j)) x) y

variable (he : IsEmbedding e.map) (data : BallDataOn H U R)
include he

theorem channel_mem_stateSetWithAncilla {W : Set P}
    (hW : e.map '' selectedWitnessRegion b a K (2*r) ⊆ W)
    (hr : 0<r) (hrR : r≤R) (hw : 2*r<a)
    (A : Type*) [Fintype A] [DecidableEq A] (σ : QState (A × t.RegionBasis W))
    (hσ : σ ∈ (constraints t data W r hrR).witnessStatesWithAncilla A) :
    ((channel e ((Set.image_mono (visibleRegion_subset_selectedWitnessRegion b a K (2*r))).trans hW)).ancilla A).mapState σ ∈
      TameSelectedStateFamily.stateSetWithAncilla data a ha haR A K hr hrR hw p := by
  apply (TameSelectedStateFamily.mem_stateSetWithAncilla_iff data a ha haR A K hr hrR hw p _).mpr
  exact ⟨((e.pullback hW).ancilla A).mapState σ,
    e.pullback_mem_witnessStatesWithAncilla he data hW hrR A σ hσ,
    QState.ext (witnessReadout_pullback_ancilla e K hW A σ.val)⟩

/-- Both visible and full selected-witness containments are retained. No
positivity or compatibility of an unconstructed extension is asserted. -/
theorem channel_mem_of_informationConvexWithAncilla {V W : Set P}
    (hV : e.map '' visibleRegion b a ⊆ V) (hVW : V ⊆ W)
    (hW : e.map '' selectedWitnessRegion b a K (2*r) ⊆ W)
    (hr : 0<r) (hrR : r≤R) (hw : 2*r<a)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × t.RegionBasis V))
    (hρ : ρ ∈ (constraints t data W r hrR).informationConvexWithAncilla A
      (t.regionSites_mono hVW)) :
    ((channel e hV).ancilla A).mapState ρ ∈
      TameSelectedStateFamily.stateSetWithAncilla data a ha haR A K hr hrR hw p := by
  obtain ⟨σ,hσ,rfl⟩ := hρ
  have heq : ((channel e hV).ancilla A).mapState
      (((t.restriction hVW).ancilla A).mapState σ) =
      ((channel e (hV.trans hVW)).ancilla A).mapState σ :=
    QState.ext (channel_restrict_ancilla e hV hVW A σ.val)
  change ((channel e hV).ancilla A).mapState
    (((t.restriction hVW).ancilla A).mapState σ) ∈ _
  rw [heq]
  exact channel_mem_stateSetWithAncilla e K he data hW hr hrR hw A σ hσ

end ExtendibilityPaper.SelectedSubsourceReadout

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SelectedSubsourceReadout.channel,
      ``ExtendibilityPaper.SelectedSubsourceReadout.channel_restrict,
      ``ExtendibilityPaper.SelectedSubsourceReadout.channel_restrict_ancilla,
      ``ExtendibilityPaper.SelectedSubsourceReadout.witnessReadout_pullback,
      ``ExtendibilityPaper.SelectedSubsourceReadout.witnessReadout_pullback_ancilla,
      ``ExtendibilityPaper.SelectedSubsourceReadout.channel_mem_stateSetWithAncilla,
      ``ExtendibilityPaper.SelectedSubsourceReadout.channel_mem_of_informationConvexWithAncilla] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
