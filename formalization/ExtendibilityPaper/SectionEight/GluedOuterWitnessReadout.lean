import ExtendibilityPaper.SectionEight.GluedSelectedPlacement
import ExtendibilityPaper.SectionEight.GluedExtensionFromReference

/-! # Keeping the old parent's outer layer during gluing

For a purification of a surrounding ball, the old host can have its boundary
slightly inside the ball. The old outer working collar can then be kept as
output beside its purifier. This changes the visible readout only. The
recovery channels and ball tests still use the original working witnesses.
-/
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ExtensionSide ExtensionPair
open ImmersedConstraints TameParameterSpace TameStateFamily MarkovTensor
open scoped Manifold ContDiff

namespace BoundaryQuantum.Placement
variable {E P Q X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace X]
  [CompactSpace P] [CompactSpace Q] [CompactSpace X]
  {sL : Source H P} {sR : Source H Q} {s : Source H X}
  {VL WL : Set P} {VR WR : Set Q} {V W : Set X} {r : ℝ}
  (g : Placement sL sR s VL WL VR WR V W r)

/-- Keep additional old-parent registers. The seam and the entire witness
placement are independent of how many of these registers remain visible. -/
def retainLeft {U : Set P} (more : VL ⊆ U) (inside : U ⊆ g.cutL) :
    Placement sL sR s U WL VR WR (g.eL.map '' U ∪ g.eR.map '' VR) W r :=
  { g with deepL := inside, visible := rfl, B_visible := g.B_visible.trans (image_mono more) }

end BoundaryQuantum.Placement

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



local notation "p₀" => actualBoundaryPlacement u v hc hc' j j' hj hj' ha haR agree opposite hr H
local notation "observed" => selectedWitnessRegion f.boundary a (range j) (2*r)
local notation "leftOld" => visibleRegion f.boundary a
local notation "rightOld" => visibleRegion g.boundary a

/-- All original points and all retained-boundary exterior strips of the
old parent are in its cut. The exterior over the gluing seam is omitted. -/
private theorem outer_readout_in_cut : observed ⊆ Wl := by
  intro x hx
  obtain ⟨p,rfl⟩ := (parentPoint_bijective f.boundary j a).2 x
  refine ⟨p,?_,rfl⟩
  rcases p with y | (⟨s,t⟩ | ⟨n,t⟩)
  · trivial
  · exact ((outer_mem_selectedWitnessRegion_iff ..).mp hx).resolve_left t.property.2.ne |>.2
  · exact (((outer_mem_selectedWitnessRegion_iff ..).mp hx).resolve_left t.property.2.ne).1
      (mem_range_self n) |>.elim

/-- Adding strictly exterior points on retained faces does not introduce
an occurrence in the opposite visible parent. -/
private theorem outer_readout_overlap :
    letI := (A).chartedSpace
    (ιL '' observed) ∩ (ιR '' rightOld) ⊆ (ιL '' leftOld) ∩ (ιR '' rightOld) := by
  letI := (A).chartedSpace
  rintro z ⟨⟨p,hp,rfl⟩,hright⟩
  refine ⟨⟨p,?_,rfl⟩,hright⟩
  obtain ⟨x,rfl⟩ := (parentPoint_bijective f.boundary j a).2 p
  rcases x with y | (⟨s,t⟩ | ⟨n,t⟩)
  · exact mem_range_self y
  · obtain ⟨_,⟨q,rfl⟩,eq⟩ := hright
    change embedding (B := B₀) g.boundary T (parentPoint g.boundary j' a (.inl q)) = _ at eq
    rw [embedding_parentPoint (B := B₀) f.boundary L,
      embedding_parentPoint (B := B₀) g.boundary T] at eq
    exact t.property.2.ne ((original_eq_outer_iff B₀ a _ _).mp eq).2 |>.elim
  · exact (((outer_mem_selectedWitnessRegion_iff ..).mp hp).resolve_left t.property.2.ne).1
      (mem_range_self n) |>.elim

open Geometry.MicroRecipe Geometry.TameGrowth
/-- The original gluing channel can keep the surrounding exterior strip
and its correlations with the purifying register. For a ball-shaped old
host, the outer radius can therefore be chosen at the end of the strip. -/
theorem gluing_with_outer_witness_readout.{z} (h2 : 2*r < a)
    (spinFree : ∀ z i, f.boundaryMap (j z) ≠ H.position i)
    {micro : ℝ} {U : Set (Ambient d)} (hscale : 256*r ≤ R) (hmicro : 0 < micro)
    (hmax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) (data : BallDataOn H U R)
    (ref : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (bufferL : (pointOfCollar u hc (ha.trans haR)).HasDataBuffer U a)
    (bufferR : (pointOfCollar v hc' (ha.trans haR)).HasDataBuffer U a) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    let g := (p₀ h2).retainLeft (visibleRegion_subset_selectedWitnessRegion f.boundary a (range j) (2*r))
      (outer_readout_in_cut (f := f) (j := j) (r := r) (a := a))
    ∃ noSeam : Disjoint ((sG).regionSites ((eL).map '' observed))
      ((sG).regionSites ((eR).map '' rightOld)), BoundaryQuantum.UniformRelativeGluing.{_,_,_,_,z,_} g noSeam data (by linarith) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  intro g
  have old := actual_noSeam u v hc hc' j j' hj hj' ha haR agree opposite hr H h2 spinFree
  have overlap := outer_readout_overlap (r := r) u v hc hc' j j' hj hj' ha haR agree opposite
  have noSeam : Disjoint ((sG).regionSites ((eL).map '' observed))
      ((sG).regionSites ((eR).map '' rightOld)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hjr
    have inBoth := overlap ⟨((sG).mem_regionSites _ _).mp hi, ((sG).mem_regionSites _ _).mp hjr⟩
    exact Finset.disjoint_left.mp old ((sG).mem_regionSites _ _ |>.mpr inBoth.1) hjr
  refine ⟨noSeam,?_⟩
  obtain ⟨Φ,left⟩ := leftShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr h2 H spinFree
    hscale hmicro hmax data ref bufferL
  obtain ⟨Ψ,right⟩ := rightShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr h2 H
    hscale hmicro hmax data ref bufferR
  apply BoundaryQuantum.uniform_relative_gluing g noSeam data _
    (leftShellContext u v hc hc' j j' hj hj' ha haR agree opposite hr h2 H spinFree)
    (rightShellContext u v hc hc' j j' hj hj' ha haR agree opposite hr h2 H) Φ Ψ
  · intro Z _ _
    exact left _
  · exact right _

end ExtendibilityPaper.SectionEight
#print axioms ExtendibilityPaper.SectionEight.gluing_with_outer_witness_readout
