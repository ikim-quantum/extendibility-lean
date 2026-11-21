import ExtendibilityPaper.SectionNine.HairpinSeed

/-! The capped seed in literal physical-site coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SectionNine.TransportedSeed
open Geometry Geometry.TameParameterSpace WorkingCollar Geometry.MicroRecipe
open TameSelectedQuantumChart
open FiniteSystem TameStateFamily TameSelectedTransportReadoutPath TameSelectedNearbyChannel
universe u v w vH wH uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {MH : Type vH} [TopologicalSpace MH] [ChartedSpace (EuclideanHalfSpace d) MH]
variable {NH : Type wH} [TopologicalSpace NH] [ChartedSpace (Ambient (d-1)) NH]
variable [IsManifold (𝓡∂ d) ∞ MH] [IsManifold (𝓡 (d-1)) ∞ NH]
variable [CompactSpace MH] [T2Space MH]
variable {b : SmoothBoundary d M N} {bH : SmoothBoundary d MH NH} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U X₀ : Set (Ambient d)}

variable {P : Type*} [TopologicalSpace P]
variable {f : Point bH R} {KH : Set NH} {hr : 0<r} {micro : ℝ}
variable {host : P → BufferedRelativePoint f KH (8*r) U} (hhost : Continuous host)
variable (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
variable (hmicro : 0<micro) (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R) (hKH : IsClopen KH)
variable (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R := R) hU σ)
  (standardScheduledConfigurations d micro r))

variable {ι : Type*} {K : ι → Set N} {X : ι → Set (Ambient d)}
variable (hK : ∀ i, IsClopen (K i)) (hX : ∀ i, Bornology.IsBounded (X i))
variable (hXU : ∀ i, X i ⊆ U)
variable (Y : ∀ i, Family (b := b) (H := H) (X₀ := X i) (hr := hr)
  (hw := MainScales.constants_working_width_lt hr hscale) host (K i))

open TameSelectedEmbeddedReferencePath MovingAnnuli ImmersedConstraints


open DoubledReadoutRecovery
variable {A Z B : Type*} [Fintype A] [DecidableEq A] [Fintype Z] [DecidableEq Z] [Fintype B] [DecidableEq B]
variable {p q : P} (γ : Path p q)
variable (hp : EmbeddedIn (H := H) (X₀ := U) KH hr (MainScales.constants_working_width_lt hr hscale) (host p).val)

variable (F : Factors (terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale).localBasis A Z B)
variable (hF : F.support ⊆ (terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale).regionSites
  (visibleRegion bH (8*r)))


private theorem readout_cast {Ω : Type*} [DecidableEq Ω] {D : Ω → Type*}
    [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] (m : Factors D A Z B) {V T : Finset Ω}
    (hm : m.support ⊆ V) (he : m.rightSites = T) (hT : T ⊆ V) (τ : QState (Basis D V)) :
    (QChannel.reindex (m.rightCoordinates'.symm.trans (DoubledReadoutRecovery.basisCast he))).mapState ((m.rightReadout hm).mapState τ) =
      restrictState hT τ := by
  apply QState.ext
  refine Eq.trans ?_ (basisCast_restriction he (m.right_subset.trans hm) hT τ.val)
  ext x y
  change (restrictState (m.right_subset.trans hm) τ).val
    (m.rightCoordinates'.symm (m.rightCoordinates' ((DoubledReadoutRecovery.basisCast he).symm x)))
    (m.rightCoordinates'.symm (m.rightCoordinates' ((DoubledReadoutRecovery.basisCast he).symm y))) = _
  simp only [Equiv.symm_apply_apply]
  rfl

include hK hX in
/-- On an embedded retained arm set the seed gives the literal physical
marginal of the input state. The site identity specifies precisely which
cap and weak-link occurrences were retained. -/
theorem hairpinSeed_physical_tube (i : ι) {T : Set (Completion bH (8*r))}
    (hT : T ⊆ (Y i).visibleImage q)
    (he : F.rightSites = (terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale).regionSites T) :
    let s := terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale
    let hTU := (image_mono hT).trans (((Y i).visibleImage_enclosed q).trans (hXU i))
    (FiniteEmbeddedWitness.toPhysical s (((Y i).visibleImage_embedded q).mono hT) (hU.subset hTU)).mapState
      ((QChannel.reindex (F.rightCoordinates'.symm.trans (DoubledReadoutRecovery.basisCast he))).mapState
        ((removeOutside Z A B).mapState (hairpinSeed hhost hU σ hmicro hsmall hscale hKH hdata γ hp F hF))) =
      (H.restriction (hU.subset hTU) hU hTU).mapState σ := by
  dsimp only
  rw [hairpinSeed,truncate_tube,readout_cast F hF he
    ((terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale).regionSites_mono (hT.trans ((Y i).large_visible q)))]
  have ht := transported_subregion hhost hU σ hmicro hsmall hscale hKH hdata hK hX hXU Y γ hp i hT
  exact (congrArg (FiniteEmbeddedWitness.toPhysical _ _ _).mapState ht).trans
    (FiniteEmbeddedWitness.toPhysical_toSource _ _ hU _ σ)

end ExtendibilityPaper.SectionNine.TransportedSeed
