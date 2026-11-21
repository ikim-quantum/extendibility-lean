import ExtendibilityPaper.SectionNine.BridgeAttachmentTheorem
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorWindow
import ExtendibilityPaper.SectionNine.ReverseCollarPropositionArm
import ExtendibilityPaper.Quantum.GeometricGlobalSource
import ExtendibilityPaper.SectionEight.GluedExtensionFromReference

/-! Applying the attachment theorem directly to the geometric half-collars
of the bridge, with the ambient global state as reference. -/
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

open GeometricCollar
local notation "host" => pointOfCollar u hc (ha.trans haR)
local notation "foot" => occurrence (host) a
variable {micro : ℝ} (hscale : 256*r ≤ R) (hμ : 0 < micro)
  (hmax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
  (σ : GlobalState H.siteBasis)
local notation "globalData" => BallDataOn.ofGlobalState (H:=H) (U:=univ) (R:=R) σ

include hscale hr in
theorem seam_in_labeled_half_collars (ends : Bool → Set S)
    (marked : ∀ z, j z ∈ ends false ∪ ends true) (z : N) (t : ℝ) (ht : 0<t) (small : t≤r) :
    original f.boundary a (u.chart (j z,inwardHalf t))∈(foot (ends false)∪foot (ends true)) := by
  have hR : 0<R := ha.trans haR
  have h := ReversePhysical.pointOfCollar_chart_agrees u hc hR (j z) ht.le (by linarith)
  rw [←h]
  exact (marked z).elim
    (fun left => Or.inl (mem_image_of_mem _ (mem_materialBand left ht.le (by linarith : t<R/2))))
    (fun right => Or.inr (mem_image_of_mem _ (mem_materialBand right ht.le (by linarith : t<R/2))))

include hμ hmax hseam in
/-- Attach any specified member of the joint half-collar sector. -/
theorem attach_global_half_collar_state.{z} (localExt : MicroExtendible H σ micro r)
    (ends : Bool → Set S) (marked : ∀ x, j x ∈ ends false ∪ ends true)
    (hi : InjOn (sL).map (foot (ends false)∪foot (ends true))) (ρ : (sL).RegionState VL)
    (state : ρ∈globalJointSector σ (host) ha.le haR hr
      (show r≤R by linarith only [hscale,hr]) ends hi) :
    AdmitsBridgeAttachment.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam globalData
      (foot (ends false)) (foot (ends true)) (seam_in_labeled_half_collars u hc j ha haR hr hscale ends marked) hi σ ρ
      (show r≤R by linarith only [hscale,hr]) := by
  let visible := union_subset (occurrence_visible (host) a (ends false)) (occurrence_visible (host) a (ends true))
  apply attaching_a_bridge u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam hscale hμ hmax
    globalData (localExt.ofGlobalState R univ) (fun _ => subset_univ _) (fun _ => subset_univ _)
    _ _ visible _ hi σ ρ
  exact (mem_physical_joint_iff (s:=sL) visible _ hi σ globalData _ ρ).mpr state

include hμ hmax hseam in
/-- A nonempty joint sector on the geometric half-collars furnishes a
single bridge state and an attachment channel uniform in the spectator
and in the state presented by the other parent. -/
theorem attach_global_half_collars.{z} (localExt : MicroExtendible H σ micro r)
    (ends : Bool → Set S) (marked : ∀ x, j x ∈ ends false ∪ ends true)
    (nonempty : GlobalJointSectorNonempty (H:=H) σ (host) ha.le haR hr
      (show r≤R by linarith only [hscale,hr]) ends) :
    ∃ (hi : InjOn (sL).map (foot (ends false)∪foot (ends true))) (ρ : (sL).RegionState VL),
      ρ∈globalJointSector σ (host) ha.le haR hr (show r≤R by linarith only [hscale,hr]) ends hi ∧
      AdmitsBridgeAttachment.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam globalData
        (foot (ends false)) (foot (ends true)) (seam_in_labeled_half_collars u hc j ha haR hr hscale ends marked) hi σ ρ
        (show r≤R by linarith only [hscale,hr]) := by
  obtain ⟨hi,ρ,state⟩ := nonempty
  refine ⟨hi,ρ,state,?_⟩
  exact attach_global_half_collar_state u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam
    hscale hμ hmax σ localExt ends marked hi ρ state

end ExtendibilityPaper.SectionNine
#print axioms ExtendibilityPaper.SectionNine.attach_global_half_collars
