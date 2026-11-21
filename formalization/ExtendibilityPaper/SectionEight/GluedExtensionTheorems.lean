import ExtendibilityPaper.SectionEight.GluedExtensionRecovery

/-! Boundary gluing on the compact immersed manifolds, with the genuine
2r working witness and the two concrete oriented collar identities. -/
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 512
namespace ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ExtensionSide ExtensionPair ImmersedConstraints
open TameParameterSpace TameStateFamily MarkovTensor MarkovGluing FiniteSystem
open scoped Manifold ContDiff
namespace BoundaryQuantum
variable {E P Q X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace X]
  [CompactSpace P] [CompactSpace Q] [CompactSpace X]
  {sL : Source H P} {sR : Source H Q} {s : Source H X}
  {VL WL : Set P} {VR WR : Set Q} {V W : Set X} {r R : ℝ} {U : Set E}
  (g : Placement sL sR s VL WL VR WR V W r)
local notation "CL" => (g.eL.map '' VL)
local notation "CR" => (g.eR.map '' VR)
local notation "ML" => (g.eL.map '' g.cutL)
local notation "MR" => (g.eR.map '' g.cutR)
local notation "A₀" => s.RegionBasis (CL \ g.B)
local notation "D₀" => s.RegionBasis (CR \ g.C)
variable (noSeam : Disjoint (s.regionSites (g.eL.map '' VL)) (s.regionSites (g.eR.map '' VR)))
def HasGluingChannels : Prop :=
  ∀ {U : Set E} {R : ℝ} (data : BallDataOn H U R) (hr : r ≤ R)
    (ρ : sL.RegionState WL) (σ : sR.RegionState WR)
    (hρ : IsConsistentOn sL data WL r hr ρ) (hσ : IsConsistentOn sR data WR r hr σ)
    (agree : s.SeamAgree ML MR (g.leftWitness ρ) (g.rightWitness σ))
    {F : QChannel (s.RegionBasis g.B) (s.RegionBasis g.B × s.RegionBasis g.C)}
    {G : QChannel (s.RegionBasis g.C) (s.RegionBasis g.C × s.RegionBasis g.B)}
    (forward : ForwardRecovers F (relabel (Source.leftEquiv g.split) (g.leftWitness ρ)))
    (backward : BackwardRecovers G (relabel (Source.rightEquiv g.split) (g.rightWitness σ))),
    ∃ τ : s.RegionState V, τ ∈ informationConvexOn s data V W g.visible_subset_witness r hr ∧
      (s.restriction g.leftCore_subset).mapState τ = g.leftVisible ρ ∧
      (s.restriction g.rightCore_subset).mapState τ = g.rightVisible σ ∧
      let ab := relabel g.leftCoordinates (g.leftVisible ρ)
      let cd := relabel g.rightCoordinates (g.rightVisible σ)
      let τ' := relabel (g.visibleCoordinates noSeam) τ
      τ' = ((fromVisibleRight G cd).ancilla A₀).mapState ab ∧
        groupLeft (groupLeft τ') = (amplifyLeft (C := D₀) (fromVisibleLeft F ab)).mapState cd

def HasRelativeGluingChannel : Prop :=
  ∀ {U : Set E} {R : ℝ} (data : BallDataOn H U R) (hr : r ≤ R)
    (Z : Type*) [Fintype Z] [DecidableEq Z] (ρ : QState (Z × sL.RegionBasis WL)) (σ : sR.RegionState WR)
    (hρ : IsConsistentOn sL data WL r hr (Source.ptQ Z ρ)) (hσ : IsConsistentOn sR data WR r hr σ)
    (agree : s.SeamAgree ML MR (Source.ptQ Z (g.leftWitnessWith Z ρ)) (g.rightWitness σ))
    {F : QChannel (s.RegionBasis g.B) (s.RegionBasis g.B × s.RegionBasis g.C)}
    {G : QChannel (s.RegionBasis g.C) (s.RegionBasis g.C × s.RegionBasis g.B)}
    (forward : ForwardRecovers F (relabel (Source.leftEquivAnc g.split Z) (g.leftWitnessWith Z ρ)))
    (backward : BackwardRecovers G (relabel (Source.rightEquiv g.split) (g.rightWitness σ)))
    {fixed : Set X} (hfixed : fixed ⊆ CL),
    ∃ τ : QState (Z × s.RegionBasis V), τ ∈
        (constraints s data W r hr).informationConvexWithAncilla Z (s.regionSites_mono g.visible_subset_witness) ∧
      ((s.restriction (hfixed.trans g.leftCore_subset)).ancilla Z).mapState τ =
        ((s.restriction hfixed).ancilla Z).mapState (g.leftVisibleWith Z ρ) ∧
      ((s.restriction g.leftCore_subset).ancilla Z).mapState τ = g.leftVisibleWith Z ρ ∧
      (s.restriction g.rightCore_subset).mapState (Source.ptQ Z τ) = g.rightVisible σ ∧
      relabel (g.visibleCoordinatesWith noSeam Z) τ =
        ((fromVisibleRight G (relabel g.rightCoordinates (g.rightVisible σ))).ancilla (Z × A₀)).mapState
          (relabel (g.leftCoordinatesWith Z) (g.leftVisibleWith Z ρ))

end BoundaryQuantum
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
  {n : f.UnitNormal} {n' : g.UnitNormal} {R a : ℝ}
variable (u : f.InnerNormalCollar n R) (v : g.InnerNormalCollar n' R)
  (hc : f.CurvatureBound n R) (hc' : g.CurvatureBound n' R)
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
  (ha : 0 < a) (haR : a < R)
  (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
  (opposite : ∀ z, n'.map (j' z) = -n.map (j z))

local notation "l" => boundaryMark (f := f) j
local notation "k" => boundaryMark (f := g) j'
local notation "A" => immersedGluedAtlas u v hc hc' j j' hj hj' ha haR agree opposite
local notation "G₀" => parametrizedGluedRegion u v hc hc' j j' hj hj' ha haR agree opposite
local notation "ν" => retainedUnitNormal u v hc hc' j j' hj hj' ha haR agree opposite
local notation "c" => immersedCollars u v j j' hj.continuous hj'.continuous ha.le haR
local notation "L" => ExtensionPair.left ha j j' c
local notation "T" => ExtensionPair.right ha j j' c

local notation "B₀" => ImmersedRegion.boundary G₀
set_option quotPrecheck false
local notation "ιL" => embedding (B := B₀) f.boundary L
local notation "ιR" => embedding (B := B₀) g.boundary T
variable {r : ℝ} (hr : 0 < r) (hra : r < a)
local notation "Wl" => truncated f.boundary (j := j) (a := a) (2*r) (fun t => -r < t)
local notation "Wr" => truncated g.boundary (j := j') (a := a) (2*r) (fun t => -r ≤ t)

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M']

local notation "pG" => gluedWorkingPoint u v hc hc' j j' hj hj' ha haR agree opposite
variable (H : AmbientSpinSystem (Ambient d))
local notation "sL" => workingSource H (pointOfCollar u hc (ha.trans haR)) a ha.le haR
local notation "sR" => workingSource H (pointOfCollar v hc' (ha.trans haR)) a ha.le haR

local notation "sG" => gluedWorkingSource u v hc hc' j j' hj hj' ha haR agree opposite H

local notation "eL" => leftWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eR" => rightWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H


variable (h₂ : 2*r < a)
local notation "pActual" => actualBoundaryPlacement u v hc hc' j j' hj hj' ha haR agree opposite hr H h₂

theorem actual_noSeam (hs : ∀ z i, f.boundaryMap (j z) ≠ H.position i) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    Disjoint ((sG).regionSites ((pActual).eL.map '' visibleRegion f.boundary a))
      ((sG).regionSites ((pActual).eR.map '' visibleRegion g.boundary a)) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  exact visible_parent_sites_disjoint u v hc hc' j j' hj hj' ha haR agree opposite sG (fun _ => rfl) hs

local notation "siteFree" => actual_noSeam u v hc hc' j j' hj hj' ha haR agree opposite hr H h₂

theorem actual_boundary_gluing_channels (hs : ∀ z i, f.boundaryMap (j z) ≠ H.position i) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    BoundaryQuantum.HasGluingChannels pActual (siteFree hs) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  intro U R
  exact BoundaryQuantum.boundary_gluing_channels pActual (siteFree hs)

theorem actual_relative_boundary_gluing_channel (hs : ∀ z i, f.boundaryMap (j z) ≠ H.position i) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    BoundaryQuantum.HasRelativeGluingChannel pActual (siteFree hs) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  intro U R
  exact BoundaryQuantum.relative_boundary_gluing_channel pActual (siteFree hs)

end ExtendibilityPaper.SectionEight
