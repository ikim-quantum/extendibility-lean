import ExtendibilityPaper.SectionNine.SeedReadouts

/-! The state of the capped, deformed bridge, in the actual factor coordinates used for recovery. -/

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

abbrev terminalSource := workingSource H (host q).val (8*r) (by linarith only [hr])
  (MainScales.constants_working_width_lt hr hscale)

variable (F : Factors (terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale).localBasis A Z B)
variable (hF : F.support ⊆ (terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale).regionSites
  (visibleRegion bH (8*r)))

/-- Actual terminal density in the working source's occurrence coordinates. -/
def terminal :=
  (fromOriginal (H := H) (8*r) (by linarith only [hr]) (MainScales.constants_working_width_lt hr hscale)
    (host q).val).mapState (transported hhost hU σ hmicro hsmall hscale hKH hdata γ hp)

/-- The transported seed after removal of caps and erased occurrences. -/
def hairpinSeed : QState ((Z × A) × B) := truncate F hF (terminal hhost hU σ hmicro hsmall hscale hKH hdata γ hp)

include hK hX in
/-- On the two arms the seed is the restriction of the single input physical
density, including correlations between the arms and across cuts. -/
theorem hairpinSeed_tube (i : ι)
    (hcut : F.rightSites ⊆ (terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale).regionSites
      ((Y i).visibleImage q)) :
    (removeOutside Z A B).mapState (hairpinSeed hhost hU σ hmicro hsmall hscale hKH hdata γ hp F hF) =
      (QChannel.reindex F.rightCoordinates').mapState (restrictState (H := (terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale).localBasis) hcut
        ((FiniteEmbeddedWitness.toSource _ ((Y i).visibleImage_embedded q) hU
          (((Y i).visibleImage_enclosed q).trans (hXU i))).mapState σ)) := by
  rw [hairpinSeed,truncate_tube_of_larger F hF _ hcut
    ((terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale).regionSites_mono ((Y i).large_visible q))]
  exact congrArg (fun t => (QChannel.reindex F.rightCoordinates').mapState (restrictState (H := (terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale).localBasis) hcut t))
    (transported_occurrences hhost hU σ hmicro hsmall hscale hKH hdata hK hX hXU Y γ hp i)

/-- Every protected local branch has the exact original ball data after
truncation. Only support containment of the branch is required. -/
theorem hairpinSeed_protected_branch
    (bq : ReferenceQuery (terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale) U
      (visibleRegion bH (8*r)) R r)
    (hpatch : (terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale).regionSites bq.branch.patch ⊆ F.leftSites) :
    (protectedRestriction F hpatch).mapState ((QChannel.traceRight (Z × A) B).mapState
      (hairpinSeed hhost hU σ hmicro hsmall hscale hKH hdata γ hp F hF)) =
      bq.branch.reference (BallDataOn.ofFiniteState (R := R) hU σ)
        (MainScales.constants_reference_le_data hr hscale) bq.data_admitted := by
  exact truncate_protected_branch _ _ (visibleRegion_subset_selectedWitnessRegion bH (8*r) KH (2*r))
    _ F hF _ (transported_mem hhost hU σ hmicro hsmall hscale hKH hdata γ hp) bq hpatch

include hK hX in
/-- The retained joint annulus is the physical reference on its whole
embedded image even when it consists of two disconnected components. -/
theorem hairpinSeed_annulus (i : ι)
    (hcut : (terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale).regionSites ((Y i).visibleImage q) ⊆
      F.leftSites) :
    (protectedRestriction F hcut).mapState ((QChannel.traceRight (Z × A) B).mapState
      (hairpinSeed hhost hU σ hmicro hsmall hscale hKH hdata γ hp F hF)) =
      (FiniteEmbeddedWitness.toSource _ ((Y i).visibleImage_embedded q) hU
        (((Y i).visibleImage_enclosed q).trans (hXU i))).mapState σ := by
  rw [hairpinSeed,protectedRestriction_truncate]
  exact transported_occurrences hhost hU σ hmicro hsmall hscale hKH hdata hK hX hXU Y γ hp i

end ExtendibilityPaper.SectionNine.TransportedSeed
