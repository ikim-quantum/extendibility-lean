import ExtendibilityPaper.SectionEight.GluedExtensionSeam
import ExtendibilityPaper.SectionEight.GluedExtensionEmbeddings
import ExtendibilityPaper.Quantum.ImmersedSourceConsistency
import ExtendibilityPaper.Quantum.TameStateFamily

/-! The geometric placements induce channels on the spin-occurrence registers
of the actual parent and glued working sources and transport all admitted
ball constraints. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ExtensionSide ExtensionPair ImmersedConstraints
open TameParameterSpace TameStateFamily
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

def pointOfCollar (hR : 0 < R) : Point f.boundary R := ⟨f,rfl,n,hR,hc,⟨u⟩⟩

def gluedWorkingPoint :
    letI := (A).chartedSpace
    Point B₀ R := by
  letI := (A).chartedSpace
  exact ⟨G₀,rfl,ν,ha.trans haR,retainedCurvature u v hc hc' j j' hj hj' ha haR agree opposite,
    ⟨gluedInnerNormalCollar u v hc hc' j j' hj hj' ha haR agree opposite
      (fun x => Classical.choice (compact_boundary_point G₀ x))⟩⟩

local notation "pG" => gluedWorkingPoint u v hc hc' j j' hj hj' ha haR agree opposite
variable (H : AmbientSpinSystem (Ambient d))
local notation "sL" => workingSource H (pointOfCollar u hc (ha.trans haR)) a ha.le haR
local notation "sR" => workingSource H (pointOfCollar v hc' (ha.trans haR)) a ha.le haR

def gluedWorkingSource :
    letI := (A).chartedSpace
    Source H (Completion B₀ a) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  have hl := (f.boundary.inclusion.contMDiff.continuous.comp hj.continuous).isClosedEmbedding (l).injective
  have hk := (g.boundary.inclusion.contMDiff.continuous.comp hj'.continuous).isClosedEmbedding (k).injective
  letI := Glued.hausdorff l k hl hk
  exact workingSource H pG a ha.le haR

local notation "sG" => gluedWorkingSource u v hc hc' j j' hj hj' ha haR agree opposite H

def leftWorkingEmbedding :
    letI := (A).chartedSpace
    SourceEmbedding sL sG := by
  letI := (A).chartedSpace
  exact ⟨ιL,(ιL).injective,left_extension_physical u v hc hc' j j' hj hj' ha haR agree opposite⟩

def rightWorkingEmbedding :
    letI := (A).chartedSpace
    SourceEmbedding sR sG := by
  letI := (A).chartedSpace
  exact ⟨ιR,(ιR).injective,right_extension_physical u v hc hc' j j' hj hj' ha haR agree opposite⟩

namespace ExtensionSide
theorem visible_subset_truncated (b : SmoothBoundary d M S) (j : N ↪ S) (a w : ℝ) (cut : ℝ → Prop) :
    visibleRegion b a ⊆ truncated b (j := j) (a := a) w cut := by
  rintro _ ⟨x,rfl⟩
  exact ⟨.inl x,True.intro,rfl⟩

theorem truncated_subset_witness (b : SmoothBoundary d M S) (j : N ↪ S) (a w : ℝ) (hw : 0 < w) (cut : ℝ → Prop) :
    truncated b (j := j) (a := a) w cut ⊆ witnessRegion b a w := by
  rintro _ ⟨p,h,rfl⟩
  rcases p with x | (⟨s,t⟩|⟨s,t⟩)
  · exact neg_neg_of_pos hw
  · exact h
  · exact h.1
end ExtensionSide

local notation "eL" => leftWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eR" => rightWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H

theorem leftWorkingEmbedding_isEmbedding :
    letI := (A).chartedSpace
    IsEmbedding (eL).map :=
  (left_extension_closedEmbedding u v hc hc' j j' hj hj' ha haR agree opposite).isEmbedding

theorem rightWorkingEmbedding_isEmbedding :
    letI := (A).chartedSpace
    IsEmbedding (eR).map :=
  (right_extension_closedEmbedding u v hc hc' j j' hj hj' ha haR agree opposite).isEmbedding

/-- Restrict a full positive witness on one actual parent and transport it to
the common source by its occurrence relabeling channel. -/
theorem consistent_truncated_image {E P Q : Type*} [MetricSpace E] [ProperSpace E]
    {H₀ : AmbientSpinSystem E} [TopologicalSpace P] [TopologicalSpace Q]
    [CompactSpace P] [CompactSpace Q] {p : Source H₀ P} {q : Source H₀ Q}
    (e : SourceEmbedding p q) (he : IsEmbedding e.map) {W V : Set P} (hVW : V ⊆ W)
    {U : Set E} {R₀ r₀ : ℝ} (data : BallDataOn H₀ U R₀) (hr₀ : r₀ ≤ R₀)
    (ρ : p.RegionState W) (hρ : IsConsistentOn p data W r₀ hr₀ ρ) :
    IsConsistentOn q data (e.map '' V) r₀ hr₀
      ((e.toTarget V).mapState ((p.restriction hVW).mapState ρ)) :=
  (e.isConsistentOn_toTarget_iff he data V hr₀ _).mp (hρ.restrict p data hVW)

end ExtendibilityPaper.SectionEight
