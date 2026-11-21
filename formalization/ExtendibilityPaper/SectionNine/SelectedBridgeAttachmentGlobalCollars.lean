import ExtendibilityPaper.SectionNine.SelectedBridgeAttachment
import ExtendibilityPaper.SectionNine.BridgeAttachmentGlobalCollars

/-! Selected-witness attachment on the geometric half-collars of the bridge,
with the ambient global state as reference. One channel serves old-parent
states on the full witness and old-parent states given only on the selected
witness. -/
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
local notation "A" => immersedGluedAtlas u v hc hc' j j' hj hj' ha haR agree opposite
set_option quotPrecheck false

variable (hr : 0 < r) (hra : 2*r < a)

open Geometry.TameParameterSpace Geometry.TameGrowth Geometry.MicroRecipe TameStateFamily
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M']
variable (H : AmbientSpinSystem (Ambient d))
local notation "sL" => workingSource H (pointOfCollar u hc (ha.trans haR)) a ha.le haR
variable (hseam : ∀ z i, f.boundaryMap (j z) ≠ H.position i)
variable (KL : Set S) (KR : Set S') (hKL : ∀ z, j z ∉ KL) (hKR : ∀ z, j' z ∉ KR)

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

include hμ hmax hseam in
/-- Attach any specified member of the joint half-collar sector. The same
channel serves the full and the selected witness of the other parent. -/
theorem attach_global_half_collar_state_selected.{z} (localExt : MicroExtendible H σ micro r)
    (ends : Bool → Set S) (marked : ∀ z, j z ∈ ends false ∪ ends true)
    (hi : InjOn (sL).map (foot (ends false)∪foot (ends true))) (ρ : (sL).RegionState VL)
    (state : ρ∈globalJointSector σ (host) ha.le haR hr
      (show r≤R by linarith only [hscale,hr]) ends hi) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    ∃ Φ, BridgeAttachmentWith.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam globalData
        (foot (ends false)) (foot (ends true)) (seam_in_labeled_half_collars u hc j ha haR hr hscale ends marked) hi σ ρ
        (show r≤R by linarith only [hscale,hr]) Φ ∧
      SelectedBridgeAttachmentWith.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam
        KL KR hKL hKR globalData
        (foot (ends false)) (foot (ends true)) (seam_in_labeled_half_collars u hc j ha haR hr hscale ends marked) hi σ ρ
        (show r≤R by linarith only [hscale,hr]) Φ := by
  let visible := union_subset (occurrence_visible (host) a (ends false)) (occurrence_visible (host) a (ends true))
  exact attaching_a_bridge_selected_common u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam
    KL KR hKL hKR hscale hμ hmax globalData (localExt.ofGlobalState R univ) (fun _ => subset_univ _)
    (fun _ => subset_univ _) _ _ visible _ hi σ ρ
    ((mem_physical_joint_iff (s:=sL) visible _ hi σ globalData _ ρ).mpr state)

include hμ hmax hseam in
/-- A nonempty joint sector on the geometric half-collars furnishes a
single bridge state and an attachment channel uniform in the spectator and
in the state presented by the other parent on its selected witness. -/
theorem attach_global_half_collars_selected.{z} (localExt : MicroExtendible H σ micro r)
    (ends : Bool → Set S) (marked : ∀ z, j z ∈ ends false ∪ ends true)
    (nonempty : GlobalJointSectorNonempty (H:=H) σ (host) ha.le haR hr
      (show r≤R by linarith only [hscale,hr]) ends) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    ∃ (hi : InjOn (sL).map (foot (ends false)∪foot (ends true))) (ρ : (sL).RegionState VL),
      ρ∈globalJointSector σ (host) ha.le haR hr (show r≤R by linarith only [hscale,hr]) ends hi ∧
      ∃ Φ, BridgeAttachmentWith.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam globalData
        (foot (ends false)) (foot (ends true)) (seam_in_labeled_half_collars u hc j ha haR hr hscale ends marked) hi σ ρ
        (show r≤R by linarith only [hscale,hr]) Φ ∧
      SelectedBridgeAttachmentWith.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam
        KL KR hKL hKR globalData
        (foot (ends false)) (foot (ends true)) (seam_in_labeled_half_collars u hc j ha haR hr hscale ends marked) hi σ ρ
        (show r≤R by linarith only [hscale,hr]) Φ := by
  obtain ⟨hi,ρ,state⟩ := nonempty
  exact ⟨hi,ρ,state,attach_global_half_collar_state_selected u v hc hc' j j' hj hj' ha haR agree opposite hr hra H
    hseam KL KR hKL hKR hscale hμ hmax σ localExt ends marked hi ρ state⟩

end ExtendibilityPaper.SectionNine

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.attach_global_half_collar_state_selected,
      ``ExtendibilityPaper.SectionNine.attach_global_half_collars_selected] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
