import ExtendibilityPaper.SectionNine.SelectedBridgeAttachmentGlobalCollars
import ExtendibilityPaper.SectionNine.BridgeChartedAttachment

/-! # Selected-witness attachment to a separated charted bridge

The bridge state is constructed internally, as in the ordinary statement.
The other parent may have fixed boundary labels `KR` off the attaching face.
Its spectator-correlated state is then given on its selected witness only. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 6400000
attribute [local irreducible] ExtendibilityPaper.ImmersedConstraints.Source.regionSites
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
  (KL : Set S) (KR : Set S') (hKL : ∀ z, j z ∉ KL) (hKR : ∀ z, j' z ∉ KR)
local notation "host" => pointOfCollar u hc hR
local notation "width" => (8*r)
local notation "pos" => (show 0<8*r by positivity)
local notation "fit" => (show 8*r<R by linarith only [MainScales.constants_working_width_lt hr size,hR])
local notation "src" => workingSource H (host) width (pos).le fit
local notation "A" => immersedGluedAtlas u v hc hc' j j' hj hj' (pos) fit agree opposite

/-- The separated bridge supplies the joint state on its marked collars and
one attachment channel for the other parent, both for states on its full
witness and for states given only on its selected witness. -/
theorem charted_bridge_attachment_selected.{z}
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
    letI := (A).chartedSpace
    letI := (A).isManifold
    let left := occurrence (host) width (range (L.label false))
    let right := occurrence (host) width (range (L.label true))
    ∃ (hi : InjOn (src).map (left∪right)) (ρ : (src).RegionState (visibleRegion f.boundary width))
      (reach : ∀ x (t : ℝ), 0<t → t≤r → original f.boundary width (u.chart (j x,inwardHalf t))∈left∪right),
      ρ∈globalJointSector σ (host) (pos).le fit hr (by linarith only [fit,hr]) (fun i => range (L.label i)) hi ∧
      ∃ Φ, BridgeAttachmentWith.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' (pos) fit agree opposite hr
          (by linarith only [hr]) H hseam (BallDataOn.ofGlobalState (U:=univ) (R:=R) σ)
          left right reach hi σ ρ (by linarith only [fit,hr]) Φ ∧
        SelectedBridgeAttachmentWith.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' (pos) fit agree opposite hr
          (by linarith only [hr]) H hseam KL KR hKL hKR (BallDataOn.ofGlobalState (U:=univ) (R:=R) σ)
          left right reach hi σ ρ (by linarith only [fit,hr]) Φ := by
  intro left right
  have budget := MainScales.constants_transport_bound hr size
  have scale : 256*r≤R := by linarith only [MainScales.reconstruction_bound hr budget,hR,hr]
  have sectors := charted_bridge_physical_nonempty (host) l h hl hh sep hs small k ik model F ft L
    (by linarith only [far,hr] : 0≤δ) gap hr hμ size H σ ext microScale step D dim
  obtain ⟨hi,ρ,mem,attach⟩ := attach_global_half_collars_selected.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' (pos) fit
    agree opposite hr (by linarith only [hr]) H hseam KL KR hKL hKR scale hμ
    (MainScales.microscopic_bound microScale) σ ext (fun i => range (L.label i)) marked (sectors.2 far)
  exact ⟨hi,ρ,_,mem,attach⟩

end ExtendibilityPaper.SectionNine

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.charted_bridge_attachment_selected] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
