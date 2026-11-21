import ExtendibilityPaper.SectionNine.BridgeAttachmentGlobalCollars
import ExtendibilityPaper.SectionNine.BridgeChartedPhysicalNonemptiness

/-! # Attachment to a separated charted bridge, with its state constructed internally -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine
open ExtendibilityPaper.Geometry WorkingCollar TameParameterSpace TameStateFamily SectionEight
open ImmersedConstraints GeometricCollar BridgeSpine BridgeAttachment
universe vσ
variable {d : ℕ} {M S M' S' N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d+2)) M] [T2Space M] [CompactSpace M]
  [TopologicalSpace S] [ChartedSpace (Ambient ((d+2)-1)) S] [CompactSpace S] [T2Space S]
  [IsManifold (𝓡 ((d+2)-1)) ∞ S] [IsManifold (𝓡∂ (d+2)) ∞ M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (d+2)) M'] [T2Space M'] [CompactSpace M']
  [TopologicalSpace S'] [ChartedSpace (Ambient ((d+2)-1)) S'] [CompactSpace S'] [T2Space S']
  [IsManifold (𝓡 ((d+2)-1)) ∞ S'] [IsManifold (𝓡∂ (d+2)) ∞ M']
  [TopologicalSpace N] [CompactSpace N] [T2Space N]
  {f : ImmersedRegion (d+2) M S} {g : ImmersedRegion (d+2) M' S'}
  {n : f.UnitNormal} {n' : g.UnitNormal} {R r : ℝ}
  (u : f.InnerNormalCollar n R) (v : g.InnerNormalCollar n' R)
  (hc : f.CurvatureBound n R) (hc' : g.CurvatureBound n' R)
  (hr : 0<r) (hR : 0<R) (size : r≤(MainScales.constants (d+2)).macroscopic*(R/8))
  (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
  (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
  (opposite : ∀ z, n'.map (j' z) = -n.map (j z))
  (H : AmbientSpinSystem.{0,vσ} (Ambient (d+2))) (hseam : ∀ z i, f.boundaryMap (j z) ≠ H.position i)
local notation "host" => pointOfCollar u hc hR
local notation "width" => (8*r)
local notation "pos" => (show 0<8*r by positivity)
local notation "fit" => (show 8*r<R by linarith only [MainScales.constants_working_width_lt hr size,hR])
local notation "src" => workingSource H (host) width (pos).le fit

/-- The separated bridge supplies both the joint state on its marked
collars and the channel which attaches it to the other parent. Only the
material chart and the physical seam are taken as geometric data. -/
theorem charted_bridge_attachment.{z}
    (l h : Ambient (d+2)) (hl : ‖l‖≤1) (hh : ‖h‖≤1) (sep : 2≤dist l h)
    {s : ℝ} (hs : 0<s) (small : s<1/2) (k : ImmersedRegion (d+2) M S)
    (ik : Injective k.map) (model : range k.map=roundSource l h s)
    (F : Bool → SmoothDiskEmbedding (d+2)) (ft : ∀ i, (F i).IsTameBoundary R)
    (L : OuterFaceLabels k (host) l h s F)
    {δ : ℝ} (far : 16*r<δ) (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (marked : ∀ x, j x∈range (L.label false)∪range (L.label true))
    (σ : GlobalState H.siteBasis) {micro : ℝ} (hμ : 0 < micro) (ext : MicroExtendible H σ micro r)
    (microScale : micro≤(MainScales.constants (d+2)).microscopic*r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth d : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    let left := occurrence (host) width (range (L.label false))
    let right := occurrence (host) width (range (L.label true))
    ∃ (hi : InjOn (src).map (left∪right)) (ρ : (src).RegionState (visibleRegion f.boundary width))
      (reach : ∀ x (t : ℝ), 0<t → t≤r → original f.boundary width (u.chart (j x,inwardHalf t))∈left∪right),
      ρ∈globalJointSector σ (host) (pos).le fit hr (by linarith only [fit,hr]) (fun i => range (L.label i)) hi ∧
      AdmitsBridgeAttachment.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' (pos) fit agree opposite hr
        (by linarith only [hr]) H hseam (BallDataOn.ofGlobalState (U:=univ) (R:=R) σ)
        left right reach hi σ ρ (by linarith only [fit,hr]) := by
  intro left right
  have budget := MainScales.constants_transport_bound hr size
  have scale : 256*r≤R := by linarith only [MainScales.reconstruction_bound hr budget,hR,hr]
  have sectors := charted_bridge_physical_nonempty (host) l h hl hh sep hs small k ik model F ft L
    (by linarith only [far,hr] : 0≤δ) gap hr hμ size H σ ext microScale step D dim
  obtain ⟨hi,ρ,mem,attach⟩ := attach_global_half_collars.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' (pos) fit
    agree opposite hr (by linarith only [hr]) H hseam scale hμ (MainScales.microscopic_bound microScale) σ
    ext (fun i => range (L.label i)) marked (sectors.2 far)
  exact ⟨hi,ρ,_,mem,attach⟩
end ExtendibilityPaper.SectionNine
#print axioms ExtendibilityPaper.SectionNine.charted_bridge_attachment
