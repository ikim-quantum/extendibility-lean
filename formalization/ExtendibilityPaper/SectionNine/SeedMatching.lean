import ExtendibilityPaper.SectionNine.PhysicalSeed
import ExtendibilityPaper.SectionNine.TubeCoordinates

/-! Match the retained terminal arm occurrences to the actual weak-link chain by site labels. -/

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
variable {n : ℕ}
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n+2)) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Geometry.Ambient ((n+2)-1)) N]
variable [IsManifold (𝓡∂ (n+2)) ∞ M] [IsManifold (𝓡 ((n+2)-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {MH : Type vH} [TopologicalSpace MH] [ChartedSpace (EuclideanHalfSpace (n+2)) MH]
variable {NH : Type wH} [TopologicalSpace NH] [ChartedSpace (Geometry.Ambient ((n+2)-1)) NH]
variable [IsManifold (𝓡∂ (n+2)) ∞ MH] [IsManifold (𝓡 ((n+2)-1)) ∞ NH]
variable [CompactSpace MH] [T2Space MH]
variable {b : SmoothBoundary (n+2) M N} {bH : SmoothBoundary (n+2) MH NH} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n+2))} {U X₀ : Set (Geometry.Ambient (n+2))}

variable {P : Type*} [TopologicalSpace P]
variable {f : Point bH R} {KH : Set NH} {hr : 0<r} {micro : ℝ}
variable {host : P → BufferedRelativePoint f KH (8*r) U} (hhost : Continuous host)
variable (hU : Bornology.IsBounded U) (g : GlobalState H.siteBasis)
variable (hmicro : 0<micro) (hsmall : micro ≤ (MainScales.constants (n+2)).microscopic*r)
variable (hscale : r ≤ (MainScales.constants (n+2)).macroscopic*R) (hKH : IsClopen KH)
variable (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R := R) hU (g.state (H.regionSites U hU)))
  (standardScheduledConfigurations (n+2) micro r))

variable {ι : Type*} {K : ι → Set N} {X : ι → Set (Geometry.Ambient (n+2))}
variable (hK : ∀ i, IsClopen (K i)) (hX : ∀ i, Bornology.IsBounded (X i))
variable (hXU : ∀ i, X i ⊆ U)
variable (Y : ∀ i, Family (b := b) (H := H) (X₀ := X i) (hr := hr)
  (hw := MainScales.constants_working_width_lt hr hscale) host (K i))

open TameSelectedEmbeddedReferencePath MovingAnnuli ImmersedConstraints



open DoubledReadoutRecovery Hairpin ExistenceSmallCMI MarkovTensor
variable {p q : P} (γ : Path p q)
variable (hp : EmbeddedIn (H := H) (X₀ := U) KH hr (MainScales.constants_working_width_lt hr hscale) (host p).val)
variable {W t : ℝ} (hw : 0 ≤ W) (obs : ℕ → Finset H.Site)
variable (behind : ∀ z x, x ∈ obs z → H.position x 0 ≤ firstCenter W z-W/2)
variable (m k : ℕ) {Z : Type*} [Fintype Z] [DecidableEq Z]
variable (F : Factors (terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale).localBasis (Basis H.siteBasis (outputSites H W t m k)) Z (Prefix (fun j => Basis H.siteBasis (linkSites H W t m j)) k))
variable (hF : F.support ⊆ (terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale).regionSites (visibleRegion bH (8*r)))

private theorem cast_global {Ω : Type*} [DecidableEq Ω] {D : Ω → Type*}
    [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] (g : GlobalState D) {T V : Finset Ω} (he : T = V) :
    (QChannel.reindex (DoubledReadoutRecovery.basisCast he)).mapState (g.state T) = g.state V := by
  subst V
  rfl

include hK hX in
/-- Eq. (cond_rho_n)'s exact input marginal. The matching hypotheses are
an equality of physical site sets and an equality of configuration labelings.
The two states themselves are built independently from the same global state. -/
theorem matched_source_marginal (i : ι) {T : Set (Completion bH (8*r))}
    (hT : T ⊆ (Y i).visibleImage q) (he : F.rightSites = (terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale).regionSites T)
    (himage : H.regionSites ((terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale).map '' T)
      (hU.subset ((image_mono hT).trans (((Y i).visibleImage_enclosed q).trans (hXU i)))) =
      retainedArmSites (S := H) (W := W) (r := t) m k)
    (labels : ((F.rightCoordinates'.symm.trans (DoubledReadoutRecovery.basisCast he)).trans
      (FiniteEmbeddedWitness.basisEquiv (terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale) (((Y i).visibleImage_embedded q).mono hT)
        (hU.subset ((image_mono hT).trans (((Y i).visibleImage_enclosed q).trans (hXU i)))))).symm =
      (DoubledReadoutRecovery.basisCast himage).trans (retainedArmCoordinates hw obs behind m k)) :
    (removeOutside Z (Basis H.siteBasis (outputSites H W t m k)) (Prefix (fun j => Basis H.siteBasis (linkSites H W t m j)) k)).mapState
      (hairpinSeed hhost hU (g.state (H.regionSites U hU)) hmicro hsmall hscale hKH hdata γ hp F hF) =
      marginalAB (physicalElongated (r := t) g hw obs behind m k) := by
  let hTU := (image_mono hT).trans (((Y i).visibleImage_enclosed q).trans (hXU i))
  let e := (F.rightCoordinates'.symm.trans (DoubledReadoutRecovery.basisCast he)).trans
    (FiniteEmbeddedWitness.basisEquiv (terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale) (((Y i).visibleImage_embedded q).mono hT) (hU.subset hTU))
  let sourceMarginal := (removeOutside Z (Basis H.siteBasis (outputSites H W t m k)) (Prefix (fun j => Basis H.siteBasis (linkSites H W t m j)) k)).mapState
    (hairpinSeed hhost hU (g.state (H.regionSites U hU)) hmicro hsmall hscale hKH hdata γ hp F hF)
  have hpushed : (QChannel.reindex e).mapState sourceMarginal = g.state (H.regionSites _ (hU.subset hTU)) :=
    (hairpinSeed_physical_tube hhost hU (g.state (H.regionSites U hU)) hmicro hsmall hscale hKH hdata hK hX hXU Y γ hp F hF i hT he).trans
      (g.consistent (H.regionSites_mono (hU.subset hTU) hU hTU))
  have hinv : sourceMarginal = (QChannel.reindex e.symm).mapState (g.state (H.regionSites _ (hU.subset hTU))) := by
    rw [←hpushed]
    exact QState.ext (reindex_inverse_apply e.symm sourceMarginal.val).symm
  change sourceMarginal = _
  rw [hinv,physicalElongated_marginal]
  change e.symm = _ at labels
  rw [labels]
  exact congrArg (QChannel.reindex (retainedArmCoordinates hw obs behind m k)).mapState (cast_global g himage)

end ExtendibilityPaper.SectionNine.TransportedSeed
