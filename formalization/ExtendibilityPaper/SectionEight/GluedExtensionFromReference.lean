import ExtendibilityPaper.SectionEight.GluedExtensionCircuit
import ExtendibilityPaper.SectionEight.ShellGluedContext
import ExtendibilityPaper.SectionEight.GluedExtensionSwap

/-! The boundary gluing theorem and its protected relative version on the
actual glued immersion, from the standard reference recovery assumptions. -/
noncomputable section
attribute [local irreducible] ExtendibilityPaper.ImmersedConstraints.Source.regionSites
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 512
namespace ExtendibilityPaper.SectionEight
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
theorem boundary_gluing_from_reference :
    letI := (A).chartedSpace
    letI := (A).isManifold
    BoundaryQuantum.UniformGluing pActual siteFree data (by linarith) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  obtain ⟨Φ,hΦ⟩ := leftShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H hs
    hscale hμ hmax data ref bufferL
  obtain ⟨Ψ,hΨ⟩ := rightShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H
    hscale hμ hmax data ref bufferR
  apply BoundaryQuantum.uniform_gluing pActual siteFree data _ bL bR Φ Ψ
  · exact hΦ _
  · exact hΨ _

include hscale hμ hmax ref bufferL bufferR in
theorem relative_boundary_gluing_from_reference.{z} :
    letI := (A).chartedSpace
    letI := (A).isManifold
    BoundaryQuantum.UniformRelativeGluing.{_,_,_,_,z,_} pActual siteFree data (by linarith) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  obtain ⟨Φ,hΦ⟩ := leftShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H hs
    hscale hμ hmax data ref bufferL
  obtain ⟨Ψ,hΨ⟩ := rightShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H
    hscale hμ hmax data ref bufferR
  apply BoundaryQuantum.uniform_relative_gluing pActual siteFree data _ bL bR Φ Ψ
  · intro Z _ _; exact hΦ _
  · exact hΨ _

include hscale hμ hmax ref bufferL bufferR in
theorem right_relative_boundary_gluing_from_reference.{z} :
    letI := (A).chartedSpace
    letI := (A).isManifold
    BoundaryQuantum.UniformRelativeGluing.{_,_,_,_,z,_} (pActual).swap (siteFree).symm data (by linarith) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  obtain ⟨Φ,hΦ⟩ := leftShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H hs
    hscale hμ hmax data ref bufferL
  obtain ⟨Ψ,hΨ⟩ := rightShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H
    hscale hμ hmax data ref bufferR
  apply BoundaryQuantum.uniform_relative_gluing (pActual).swap (siteFree).symm data _ bR bL Ψ Φ
  · intro Z _ _; exact hΨ _
  · exact hΦ _

include hscale hμ hmax ref bufferL bufferR in
/-- The ordinary and the protected left-spectator assertions use the very
same right recovery channel, including for entangled spectators. -/
theorem common_boundary_gluing_from_reference.{z} :
    letI := (A).chartedSpace
    letI := (A).isManifold
    ∃ F G, BoundaryQuantum.GluingWith pActual siteFree data (by linarith) F G ∧
      BoundaryQuantum.RelativeGluingWith.{_,_,_,_,z,_} pActual siteFree data (by linarith) G := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  obtain ⟨Φ,hΦ⟩ := leftShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H hs
    hscale hμ hmax data ref bufferL
  obtain ⟨Ψ,hΨ⟩ := rightShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H
    hscale hμ hmax data ref bufferR
  obtain ⟨Φ',hΦ'⟩ := leftShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H hs
    hscale hμ hmax data ref bufferL
  refine ⟨(pActual).forwardChannel bL Φ,(pActual).backwardChannel bR Ψ,?_,?_⟩
  · exact BoundaryQuantum.gluing_with pActual siteFree data _ bL bR Φ Ψ (hΦ _) (hΨ _)
  · exact BoundaryQuantum.relative_gluing_with pActual siteFree data _ bL bR Φ' Ψ (fun Z _ _ => hΦ' _) (hΨ _)

end ExtendibilityPaper.SectionEight
