import ExtendibilityPaper.SectionEight.GluedSelectedRegions
import ExtendibilityPaper.SectionEight.GluedExtensionProblem

/-! # Boundary gluing placement with fixed components

The quantum placement for selected parent witnesses has the same seam
registers, source embeddings and visible regions as ordinary gluing. Its
local tests cover only branches admitted on the selected glued witness.
-/
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ExtensionSide ExtensionPair
open ImmersedConstraints TameStateFamily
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

local notation "pG" => gluedWorkingPoint u v hc hc' j j' hj hj' ha haR agree opposite
variable (H : AmbientSpinSystem (Ambient d))
local notation "sL" => workingSource H (pointOfCollar u hc (ha.trans haR)) a ha.le haR
local notation "sR" => workingSource H (pointOfCollar v hc' (ha.trans haR)) a ha.le haR

local notation "sG" => gluedWorkingSource u v hc hc' j j' hj hj' ha haR agree opposite H

local notation "eL" => leftWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eR" => rightWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H


variable (KL : Set S) (KR : Set S')
local notation "F₀" => {z : Faces j j' | Sum.elim (fun s => s.val ∈ KL) (fun s => s.val ∈ KR) z}
local notation "SL" => selectedWitnessRegion f.boundary a KL (2*r)
local notation "SR" => selectedWitnessRegion g.boundary a KR (2*r)
local notation "SG" => selectedWitnessRegion B₀ a F₀ (2*r)
include hr in
def actualSelectedBoundaryPlacement (h2 : 2*r < a) (hL : ∀ z, j z ∉ KL) (hR : ∀ z, j' z ∉ KR) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    BoundaryQuantum.Placement sL sR sG (visibleRegion f.boundary a) SL
      (visibleRegion g.boundary a) SR (visibleRegion B₀ a) SG r := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  let strip := signedWorkingStrip u v hc hc' j j' hj hj' ha haR agree opposite
  have fit : r < a := by linarith
  obtain ⟨lc,rc⟩ := glued_selected_extension_cuts u v hc hc' j j' hj hj' ha haR agree opposite
    hr fit KL KR hL hR
  obtain ⟨fullL,fullR⟩ := glued_extension_cuts u v hc hc' j j' hj hj' ha haR agree opposite hr fit
  have common : (ιL '' (Wl ∩ SL)) ∩ (ιR '' (Wr ∩ SR)) = (ιL '' Wl) ∩ (ιR '' Wr) := by
    apply Subset.antisymm (inter_subset_inter (image_mono inter_subset_left) (image_mono inter_subset_left))
    intro z hz
    have inStrip := glued_extension_overlap u v hc hc' j j' hj hj' ha haR agree opposite hr fit ▸ hz
    obtain ⟨p,_,ident⟩ := inStrip
    have sel : z ∈ SG := ident ▸ original_mem_selectedWitnessRegion B₀ a F₀ (2*r) ((c).chart p)
    rw [lc,rc]
    rw [fullL,fullR] at hz
    exact ⟨⟨sel,hz.1.2⟩,sel,hz.2.2⟩
  have fullSplit := glued_extension_seamSplit u v hc hc' j j' hj hj' ha haR agree opposite hr fit sG
  obtain ⟨hb,hc₀⟩ := half_strips_visible (r := r) u v hc hc' j j' hj hj' ha haR agree opposite
  refine ⟨eL,eR,leftWorkingEmbedding_isEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H,
    rightWorkingEmbedding_isEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H,
    Wl ∩ SL, Wr ∩ SR, subset_inter (visible_subset_truncated _ _ _ _ _) (visibleRegion_subset_selectedWitnessRegion ..),
    subset_inter (visible_subset_truncated _ _ _ _ _) (visibleRegion_subset_selectedWitnessRegion ..),
    inter_subset_right,inter_subset_right,strip (-r) 0,strip 0 r,
    ⟨?_,fullSplit.disjoint⟩,glued_visible_union u v hc hc' j j' hj hj' ha haR agree opposite,
    glued_selected_extension_union u v hc hc' j j' hj hj' ha haR agree opposite hr fit KL KR hL hR,
    ?_,hb,hc₀⟩
  · exact common ▸ fullSplit.sites_eq
  · intro U dataR
    change AdmittedBallsInOnePart (sG) U dataR r (ιL '' (Wl ∩ SL)) (ιR '' (Wr ∩ SR))
    rw [lc,rc]
    exact completed_admitted_cut_cover u v hc hc' j j' hj hj' ha haR agree opposite hr h2 a
      (sG) ν (fun _ => rfl) U SG dataR

end ExtendibilityPaper.SectionEight
#print axioms ExtendibilityPaper.SectionEight.actualSelectedBoundaryPlacement
