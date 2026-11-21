import ExtendibilityPaper.SectionNine.BridgeAttachmentFromGluing
import ExtendibilityPaper.SectionEight.GluedExtensionFromReference

/-! The bridge-side oriented shell lies inside both full positive witness
regions. Its one-sided reference circuit determines their common seam. -/
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000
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
set_option quotPrecheck false

variable (hr : 0 < r) (hra : 2*r < a)

open Geometry.TameParameterSpace Geometry.TameGrowth Geometry.MicroRecipe TameStateFamily
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M']
variable (H : AmbientSpinSystem (Ambient d))
local notation "sL" => workingSource H (pointOfCollar u hc (ha.trans haR)) a ha.le haR
variable (hseam : ∀ z i, f.boundaryMap (j z) ≠ H.position i)


open BridgeAttachment MarkovGluing MarkovTensor FiniteSystem
local notation "WL" => witnessRegion f.boundary a (2*r)
local notation "VL" => visibleRegion f.boundary a

variable {micro : ℝ} {U : Set (Ambient d)} (hscale : 256*r ≤ R) (hμ : 0 < micro)
  (hmax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) (data : BallDataOn H U R)
  (ref : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
  (bf : (pointOfCollar u hc (ha.trans haR)).HasDataBuffer U a)
  (bg : (pointOfCollar v hc' (ha.trans haR)).HasDataBuffer U a)

include hscale hμ hmax ref bf bg hseam in
/-- Theorem 9.15, including relative witnesses. For each fixed visible bridge
state in the joint vacuum sector, choose one channel before quantifying over
the state of the other parent, its extension, and its correlated spectator. -/
theorem attaching_a_bridge.{z}
    (A₁ A₂ : Set (Completion f.boundary a)) (hAV : A₁ ∪ A₂ ⊆ VL)
    (hann : ∀ z (t : ℝ), 0<t → t≤r →
      original f.boundary a (u.chart (j z,inwardHalf t)) ∈ A₁∪A₂)
    (hA : InjOn (sL).map (A₁∪A₂)) (σ : GlobalState H.siteBasis)
    (bridgeState : (sL).RegionState VL)
    (hsector : bridgeState ∈ Sigma11 sL data VL WL (A₁∪A₂) hAV
      (visibleRegion_subset_witnessRegion f.boundary a (by positivity)) (physicalJointAnchor sL _ hA σ) r (by linarith)) :
    AdmitsBridgeAttachment.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam data
      A₁ A₂ hann hA σ bridgeState (by linarith) := by
  apply attaching_from_gluing u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam hscale hμ hmax
    data ref bf A₁ A₂ hAV hann hA σ bridgeState hsector
  exact right_relative_boundary_gluing_from_reference u v hc hc' j j' hj hj' ha haR
    agree opposite hr H hra hseam hscale hμ hmax data ref bf bg

end ExtendibilityPaper.SectionNine
