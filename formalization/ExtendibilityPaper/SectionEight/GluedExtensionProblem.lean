import ExtendibilityPaper.SectionEight.GluedExtensionRegisters
import ExtendibilityPaper.SectionEight.GluedExtensionMarkov

/-! A common set of registers and inclusions for stating quantum gluing.
The constructor for the actual smooth glued region discharges all the
geometric fields, including coverage of the admitted ball branches. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ExtensionSide ExtensionPair ImmersedConstraints
open TameParameterSpace TameStateFamily MarkovTensor MarkovGluing
open scoped Manifold ContDiff
namespace BoundaryQuantum
variable {E P Q X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace X]
  [CompactSpace P] [CompactSpace Q] [CompactSpace X]
  (sL : Source H P) (sR : Source H Q) (s : Source H X)
  (VL WL : Set P) (VR WR : Set Q) (V W : Set X) (r : ℝ)

/-- Geometric data of the common working immersion at the witness scale. -/
structure Placement where
  eL : SourceEmbedding sL s
  eR : SourceEmbedding sR s
  embL : IsEmbedding eL.map
  embR : IsEmbedding eR.map
  cutL : Set P
  cutR : Set Q
  deepL : VL ⊆ cutL
  deepR : VR ⊆ cutR
  intoL : cutL ⊆ WL
  intoR : cutR ⊆ WR
  B : Set X
  C : Set X
  split : s.SeamSplit (eL.map '' cutL) (eR.map '' cutR) B C
  visible : (eL.map '' VL) ∪ (eR.map '' VR) = V
  witness : (eL.map '' cutL) ∪ (eR.map '' cutR) = W
  balls : ∀ U R, AdmittedBallsInOnePart s U R r (eL.map '' cutL) (eR.map '' cutR)
  B_visible : B ⊆ eL.map '' VL
  C_visible : C ⊆ eR.map '' VR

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

include hr in
def actualBoundaryPlacement (h2 : 2*r < a) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    BoundaryQuantum.Placement sL sR sG (visibleRegion f.boundary a)
      (witnessRegion f.boundary a (2*r)) (visibleRegion g.boundary a)
      (witnessRegion g.boundary a (2*r)) (visibleRegion B₀ a) (witnessRegion B₀ a (2*r)) r := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  let strip := signedWorkingStrip u v hc hc' j j' hj hj' ha haR agree opposite
  obtain ⟨hb,hc₀⟩ := half_strips_visible (r := r) u v hc hc' j j' hj hj' ha haR agree opposite
  exact ⟨eL,eR,leftWorkingEmbedding_isEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H,
    rightWorkingEmbedding_isEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H,
    Wl,Wr,visible_subset_truncated _ _ _ _ _,visible_subset_truncated _ _ _ _ _,
    truncated_subset_witness _ _ _ _ (by positivity) _,truncated_subset_witness _ _ _ _ (by positivity) _,
    strip (-r) 0,strip 0 r,
    glued_extension_seamSplit u v hc hc' j j' hj hj' ha haR agree opposite hr (by linarith) sG,
    glued_visible_union u v hc hc' j j' hj hj' ha haR agree opposite,
    glued_extension_union u v hc hc' j j' hj hj' ha haR agree opposite hr (by linarith),
    glued_truncated_ball_cover u v hc hc' j j' hj hj' ha haR agree opposite hr h2 sG (fun _ => rfl),
    hb,hc₀⟩

end ExtendibilityPaper.SectionEight
