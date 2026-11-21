import ExtendibilityPaper.SectionNine.ReversePhysicalCapChannel

/-! The actual physical reference supplies a uniform channel for attaching the purified cap to a bridge, before choosing its incoming state. -/
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 512
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open SectionEight SectionEight.BoundaryQuantum
open Set Topology ImmersedConstraints MarkovTensor MarkovGluing FiniteSystem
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
local notation "hVW" => g.visible_subset_witness.trans_eq g.witness.symm

def PurifiedCapGluingWith.{z} (data : BallDataOn H U R) (hr : r ≤ R)
    (F : QChannel (s.RegionBasis g.B) (s.RegionBasis g.B × s.RegionBasis g.C)) : Prop :=
  ∀ (Z : Type z) [Fintype Z] [DecidableEq Z] (ρ : QState (Z × sL.RegionBasis WL)) (σ : sR.RegionState WR)
    (_hρ : IsConsistentOn sL data WL r hr (Source.ptQ Z ρ)) (_hσ : IsConsistentOn sR data WR r hr σ)
    (_agree : s.SeamAgree ML MR (Source.ptQ Z (g.leftWitnessWith Z ρ)) (g.rightWitness σ))
    {fixed : Set X} (hfixed : fixed ⊆ CL),
    ∃ τ : QState (Z × s.RegionBasis V), τ ∈
        (constraints s data W r hr).informationConvexWithAncilla Z (s.regionSites_mono g.visible_subset_witness) ∧
      ((s.restriction (hfixed.trans g.leftCore_subset)).ancilla Z).mapState τ =
        ((s.restriction hfixed).ancilla Z).mapState (g.leftVisibleWith Z ρ) ∧
      ((s.restriction g.leftCore_subset).ancilla Z).mapState τ = g.leftVisibleWith Z ρ ∧
      (s.restriction g.rightCore_subset).mapState (Source.ptQ Z τ) = g.rightVisible σ ∧
      let τ' := relabel (g.visibleCoordinatesWith noSeam Z) τ
      let cap := relabel (g.leftCoordinatesWith Z) (g.leftVisibleWith Z ρ)
      let bridge := relabel g.rightCoordinates (g.rightVisible σ)
      groupLeft (groupLeft τ') =
        (amplifyLeft (C:=D₀) (fromVisibleLeft F cap)).mapState bridge


theorem cap_gluing_with.{z} (data : BallDataOn H U R) (hr : r ≤ R)
    (b : ShellContext g.eL WL ML MR g.B) (c : ShellContext g.eR WR MR ML g.C)
    (Φ : QChannel (sL.RegionBasis b.I) (sL.RegionBasis b.O))
    (Ψ : QChannel (sR.RegionBasis c.I) (sR.RegionBasis c.O))
    (left : ∀ (Z : Type z) [Fintype Z] [DecidableEq Z], b.Admitted data hr Φ (Z × s.RegionBasis (ML \ MR)))
    (right : c.Admitted data hr Ψ (s.RegionBasis (MR \ ML))) :
    PurifiedCapGluingWith.{_,_,_,_,z,_} g noSeam data hr (g.forwardChannel b Φ) := by
  intro Z _ _ ρ σ hρ hσ hag fixed hfixed
  exact purified_cap_gluing_channel g noSeam data hr Z ρ σ hρ hσ hag
    (g.forward_rule_with data hr b Φ Z (left Z) ρ hρ) (g.backward_rule data hr c Ψ right σ hσ) hfixed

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
theorem purified_cap_gluing_from_reference.{z} :
    letI := (A).chartedSpace
    letI := (A).isManifold
    ∃ Φ, PurifiedCapGluingWith.{_,_,_,_,z,_} pActual siteFree data (by linarith) Φ := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  obtain ⟨Φ,hΦ⟩ := leftShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H hs
    hscale hμ hmax data ref bufferL
  obtain ⟨Ψ,hΨ⟩ := rightShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H
    hscale hμ hmax data ref bufferR
  refine ⟨(pActual).forwardChannel bL Φ,?_⟩
  apply cap_gluing_with pActual siteFree data _ bL bR Φ Ψ
  · intro Z _ _; exact hΦ _
  · exact hΨ _

end ExtendibilityPaper.SectionNine.ReversePhysical

open Lean Elab Command in
run_cmd do
  for ax in ←Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.purified_cap_gluing_from_reference do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
