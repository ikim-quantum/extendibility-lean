import ExtendibilityPaper.SectionNine.BridgeAttachmentSeam
import ExtendibilityPaper.SectionNine.BridgeHalfGeometry
import ExtendibilityPaper.SectionEight.GluedExtensionStatement
import ExtendibilityPaper.SectionEight.GluedExtensionSwap

/-! The bridge-side oriented shell lies inside both full positive witness
regions. Its one-sided reference circuit determines their common seam. -/
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3000000
attribute [local irreducible] ExtendibilityPaper.ImmersedConstraints.Source.regionSites
namespace ExtendibilityPaper.SectionNine
open SectionEight
open Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ExtensionSide
  ImmersedConstraints Set Metric Topology
open scoped Manifold ContDiff
variable {d : ℕ} [NeZero d]
variable {M S M' S' N : Type*}
variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [T2Space M]
  [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M'] [T2Space M']
  [TopologicalSpace S'] [ChartedSpace (Ambient (d-1)) S']
  [CompactSpace S] [T2Space S] [IsManifold (𝓡 (d-1)) ∞ S]
  [CompactSpace S'] [T2Space S'] [IsManifold (𝓡 (d-1)) ∞ S']
  [TopologicalSpace N] [CompactSpace N] [T2Space N]
variable {f : ImmersedRegion d M S} {g : ImmersedRegion d M' S'}
  {n : f.UnitNormal} {n' : g.UnitNormal} {R a r : ℝ}
variable (u : f.InnerNormalCollar n R) (v : g.InnerNormalCollar n' R)
  (hc : f.CurvatureBound n R) (hc' : g.CurvatureBound n' R)
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
  (ha : 0 < a) (haR : a < R)
  (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
  (opposite : ∀ z, n'.map (j' z) = -n.map (j z))
local notation "A" => immersedGluedAtlas u v hc hc' j j' hj hj' ha haR agree opposite
local notation "G₀" => parametrizedGluedRegion u v hc hc' j j' hj hj' ha haR agree opposite
local notation "B₀" => ImmersedRegion.boundary G₀
set_option quotPrecheck false

variable (hr : 0 < r) (hra : 2*r < a)

open Geometry.TameParameterSpace Geometry.TameGrowth Geometry.MicroRecipe TameStateFamily
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M']
variable (H : AmbientSpinSystem (Ambient d))
local notation "sL" => workingSource H (pointOfCollar u hc (ha.trans haR)) a ha.le haR
local notation "sR" => workingSource H (pointOfCollar v hc' (ha.trans haR)) a ha.le haR
local notation "sG" => gluedWorkingSource u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eL" => leftWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eR" => rightWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
variable (hseam : ∀ z i, f.boundaryMap (j z) ≠ H.position i)


open BridgeAttachment MarkovGluing MarkovTensor FiniteSystem
local notation "pActual" => actualBoundaryPlacement u v hc hc' j j' hj hj' ha haR agree opposite hr H hra
local notation "qActual" => BoundaryQuantum.Placement.swap pActual
local notation "nS" => actual_noSeam u v hc hc' j j' hj hj' ha haR agree opposite hr H hra hseam
local notation "WL" => witnessRegion f.boundary a (2*r)
local notation "WR" => witnessRegion g.boundary a (2*r)
local notation "VL" => visibleRegion f.boundary a
local notation "VG" => visibleRegion B₀ a
local notation "WG" => witnessRegion B₀ a (2*r)
local notation "D₊" => shellPlacement v ha '' (range j' ×ˢ Ioc 0 r)
local notation "gLeft" => (qActual).eL.map '' visibleRegion g.boundary a
local notation "extM" => (sG).RegionBasis (gLeft \ (qActual).B)

private theorem seam_reverse {E P : Type*} [MetricSpace E] {H₀ : AmbientSpinSystem E}
    [TopologicalSpace P] [CompactSpace P] {s : Source H₀ P} {X Y : Set P}
    (ρ : s.RegionState X) (σ : s.RegionState Y) (hm : s.SeamAgree X Y ρ σ) :
    s.SeamAgree Y X σ ρ := by
  have ho : Y ∩ X ⊆ X ∩ Y := (inter_comm Y X).subset
  have hh := congrArg (s.restriction ho).mapState hm
  unfold Source.SeamAgree
  simpa only [s.restriction_trans] using hh.symm

variable {micro : ℝ} {U : Set (Ambient d)} (hscale : 256*r ≤ R) (hμ : 0 < micro)
  (hmax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) (data : BallDataOn H U R)
  (ref : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
  (bf : (pointOfCollar u hc (ha.trans haR)).HasDataBuffer U a)
  (bg : (pointOfCollar v hc' (ha.trans haR)).HasDataBuffer U a)

def AdmitsBridgeAttachment.{z}
    (A₁ A₂ : Set (Completion f.boundary a))
    (hann : ∀ z (t : ℝ), 0<t → t≤r →
      original f.boundary a (u.chart (j z,inwardHalf t)) ∈ A₁∪A₂)
    (hA : InjOn (sL).map (A₁∪A₂)) (σ : GlobalState H.siteBasis)
    (bridgeState : (sL).RegionState VL) (hrR : r ≤ R) : Prop :=
    letI := (A).chartedSpace
    letI := (A).isManifold
    let hDA := manuscript_half_in_annuli u v hc hc' j j' hj hj' ha haR agree opposite hr hra A₁ A₂ hann
    let hd := embedded_subreadout eL eR hDA hA
    let hD := manuscript_half_in_witness v j' ha hr hra
    let bridgeVisible := ((eL).toTarget VL).mapState bridgeState
    ∃ Φ : QChannel ((sG).RegionBasis (qActual).B) ((sG).RegionBasis (qActual).B × (sG).RegionBasis (qActual).C ×
      (sG).RegionBasis (((eL).map '' VL) \ (qActual).C)),
    ∀ (Z : Type z) [Fintype Z] [DecidableEq Z] (ρ : QState (Z × (sR).RegionBasis WR)),
      IsConsistentOn sR data WR r hrR (Source.ptQ Z ρ) →
      (FiniteEmbeddedWitness.toPhysical sR hd (image_bounded sR D₊)).mapState
        (((sR).restriction hD).mapState (Source.ptQ Z ρ)) =
          σ.state (H.regionSites ((sR).map '' D₊) (image_bounded sR D₊)) →
      ∀ (fixed : Set (Completion B₀ a)) (hf : fixed ⊆ gLeft),
      ∃ τ : QState (Z × (sG).RegionBasis VG), τ ∈
        (constraints sG data WG r hrR).informationConvexWithAncilla Z
          ((sG).regionSites_mono (qActual).visible_subset_witness) ∧
        (((sG).restriction (hf.trans (qActual).leftCore_subset)).ancilla Z).mapState τ =
          (((sG).restriction hf).ancilla Z).mapState ((qActual).leftVisibleWith Z ρ) ∧
        (((sG).restriction (qActual).leftCore_subset).ancilla Z).mapState τ = (qActual).leftVisibleWith Z ρ ∧
        ((sG).restriction (qActual).rightCore_subset).mapState (Source.ptQ Z τ) = bridgeVisible ∧
        relabel ((qActual).visibleCoordinatesWith (nS).symm Z) τ =
          (Φ.ancilla (Z × extM)).mapState (relabel ((qActual).leftCoordinatesWith Z) ((qActual).leftVisibleWith Z ρ))

include hscale hμ hmax ref bf in
theorem attaching_from_gluing.{z}
    (A₁ A₂ : Set (Completion f.boundary a)) (hAV : A₁ ∪ A₂ ⊆ VL)
    (hann : ∀ z (t : ℝ), 0<t → t≤r →
      original f.boundary a (u.chart (j z,inwardHalf t)) ∈ A₁∪A₂)
    (hA : InjOn (sL).map (A₁∪A₂)) (σ : GlobalState H.siteBasis)
    (bridgeState : (sL).RegionState VL)
    (hsector : bridgeState ∈ Sigma11 sL data VL WL (A₁∪A₂) hAV
      (visibleRegion_subset_witnessRegion f.boundary a (by positivity)) (physicalJointAnchor sL _ hA σ) r (by linarith))
    (hUniform :
      letI := (A).chartedSpace
      letI := (A).isManifold
      BoundaryQuantum.UniformRelativeGluing.{_,_,_,_,z,_} qActual (nS).symm data (by linarith)) :
    AdmitsBridgeAttachment.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam data
      A₁ A₂ hann hA σ bridgeState (by linarith) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  unfold AdmitsBridgeAttachment
  intro hDA hd hD bridgeVisible
  obtain ⟨bridgeWitness,hb,hvis⟩ := hsector.1
  obtain ⟨G,hG⟩ := hUniform
  refine ⟨fromVisibleRight G (relabel (qActual).rightCoordinates ((qActual).rightVisible bridgeWitness)),?_⟩
  intro Z _ _ ρ hρ vac fixed hf
  have half := bridge_half_vacuum_agreement u v hc hc' j j' hj hj' ha haR agree opposite hr hra H
    hseam A₁ A₂ hAV hann hA σ data (by linarith) bridgeState bridgeWitness (Source.ptQ Z ρ)
    _ hvis hsector vac
  have hg := bridge_extension_match u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hμ hscale
    hmax hseam data ref bf bridgeWitness (Source.ptQ Z ρ) hb hρ (half _ _)
  have hs := seam_reverse _ _ hg
  have swapWitness : Source.ptQ Z ((qActual).leftWitnessWith Z ρ) = (pActual).rightWitness (Source.ptQ Z ρ) := by
    unfold BoundaryQuantum.Placement.leftWitnessWith
    rw [Source.ptQ_ancilla,Source.ptQ_ancilla]
    rfl
  have hv : (qActual).rightVisible bridgeWitness = bridgeVisible := congrArg ((eL).toTarget VL).mapState hvis
  obtain ⟨τ,hτ,hp,hl,hc₁,hform⟩ := hG Z ρ bridgeWitness hρ hb (swapWitness ▸ hs) hf
  exact ⟨τ,hτ,hp,hl,hc₁.trans hv,hform⟩

end ExtendibilityPaper.SectionNine
