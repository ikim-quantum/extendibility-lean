import ExtendibilityPaper.SectionNine.ReversePhysicalCapGluing

/-! The very same Section 8 shell recovery can retain any collection of
outer cap-witness sites disjoint from the visible bridge. In particular
the physical outer purification collar can be kept before it is moved
into the spectator. -/
noncomputable section
set_option Elab.async false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1300000
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open SectionEight SectionEight.BoundaryQuantum
open Set Topology ImmersedConstraints MarkovTensor MarkovGluing FiniteSystem
variable {E P Q X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace X]
  [CompactSpace P] [CompactSpace Q] [CompactSpace X]
  {sL : Source H P} {sR : Source H Q} {s : Source H X}
  {VL WL : Set P} {VR WR : Set Q} {V W : Set X} {r R : ℝ} {U : Set E}
  (g : Placement sL sR s VL WL VR WR V W r)

def enlargedCap (J : Set P) (hj : J⊆g.cutL) :
    Placement sL sR s (VL∪J) WL VR WR (g.eL.map '' (VL∪J) ∪ g.eR.map '' VR) W r where
  eL := g.eL
  eR := g.eR
  embL := g.embL
  embR := g.embR
  cutL := g.cutL
  cutR := g.cutR
  deepL := union_subset g.deepL hj
  deepR := g.deepR
  intoL := g.intoL
  intoR := g.intoR
  B := g.B
  C := g.C
  split := g.split
  visible := rfl
  witness := g.witness
  balls := g.balls
  B_visible := g.B_visible.trans (image_mono subset_union_left)
  C_visible := g.C_visible

theorem enlargedCap_free {J : Set P}
    (base : Disjoint (s.regionSites (g.eL.map '' VL)) (s.regionSites (g.eR.map '' VR)))
    (other : Disjoint (s.regionSites (g.eL.map '' J)) (s.regionSites (g.eR.map '' VR))) :
    Disjoint (s.regionSites (g.eL.map '' (VL∪J))) (s.regionSites (g.eR.map '' VR)) := by
  rw [Set.image_union,s.regionSites_union]
  exact Finset.disjoint_union_left.mpr ⟨base,other⟩
end ExtendibilityPaper.SectionNine.ReversePhysical
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ExtensionSide ExtensionPair ImmersedConstraints
open TameParameterSpace TameStateFamily Geometry.TameGrowth Geometry.MicroRecipe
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


variable (h₂ : 2*r < a)
local notation "pActual" => actualBoundaryPlacement u v hc hc' j j' hj hj' ha haR agree opposite hr H h₂

variable (hs : ∀ z i, f.boundaryMap (j z) ≠ H.position i)
  {micro : ℝ} {U : Set (Ambient d)} (hscale : 256*r ≤ R) (hμ : 0 < micro)
  (hmax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) (data : BallDataOn H U R)
  (ref : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
  (bufferL : (pointOfCollar u hc (ha.trans haR)).HasDataBuffer U a)
  (bufferR : (pointOfCollar v hc' (ha.trans haR)).HasDataBuffer U a)
local notation "siteFree" => actual_noSeam u v hc hc' j j' hj hj' ha haR agree opposite hr H h₂ hs
local notation "bL" => leftShellContext u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H hs
local notation "bR" => rightShellContext u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H

include hscale hμ hmax ref bufferL bufferR in
theorem cap_gluing_retaining_outer_from_reference.{z} :
    letI := (A).chartedSpace
    letI := (A).isManifold
    ∃ Φ : QChannel ((sG).RegionBasis (pActual).B) ((sG).RegionBasis (pActual).B × (sG).RegionBasis (pActual).C), ∀ (J : Set _) (hJ : J⊆(pActual).cutL)
      (hO : Disjoint ((sG).regionSites ((eL).map '' J)) ((sG).regionSites ((eR).map '' visibleRegion g.boundary a))),
    PurifiedCapGluingWith.{_,_,_,_,z,_} (enlargedCap pActual J hJ)
      (enlargedCap_free pActual siteFree hO) data (by linarith) Φ := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  obtain ⟨Φ,hΦ⟩ := leftShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H hs
    hscale hμ hmax data ref bufferL
  obtain ⟨Ψ,hΨ⟩ := rightShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H
    hscale hμ hmax data ref bufferR
  refine ⟨(pActual).forwardChannel bL Φ,?_⟩
  intro J hJ hO
  apply cap_gluing_with (enlargedCap pActual J hJ) (enlargedCap_free pActual siteFree hO) data _ bL bR Φ Ψ
  · intro Z _ _; exact hΦ _
  · exact hΨ _
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.cap_gluing_retaining_outer_from_reference do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
