import ExtendibilityPaper.SectionEight.ShellGluedRegisters
import ExtendibilityPaper.SectionEight.GluedExtensionShellContext

/-! The source-to-register identifications for both actual oriented collar
channels. Opposite orientations give opposite signed depths on the quotient. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ExtensionSide
  ImmersedConstraints Set Metric Topology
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
  {n : f.UnitNormal} {n' : g.UnitNormal} {R a r : ℝ}
variable (u : f.InnerNormalCollar n R) (v : g.InnerNormalCollar n' R)
  (hc : f.CurvatureBound n R) (hc' : g.CurvatureBound n' R)
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
  (ha : 0 < a) (haR : a < R)
  (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
  (opposite : ∀ z, n'.map (j' z) = -n.map (j z))
local notation "A" => immersedGluedAtlas u v hc hc' j j' hj hj' ha haR agree opposite
local notation "G₀" => parametrizedGluedRegion u v hc hc' j j' hj hj' ha haR agree opposite
local notation "c" => immersedCollars u v j j' hj.continuous hj'.continuous ha.le haR
local notation "B₀" => ImmersedRegion.boundary G₀
set_option quotPrecheck false
local notation "L" => ExtensionPair.left ha j j' c
local notation "Tᵣ" => ExtensionPair.right ha j j' c
local notation "ιL" => embedding (B := B₀) f.boundary L
local notation "ιR" => embedding (B := B₀) g.boundary Tᵣ

local notation "strip" => signedWorkingStrip u v hc hc' j j' hj hj' ha haR agree opposite
local notation "Vₗ" => range j ×ˢ Ico (-r) (2*r)
local notation "Vᵣ" => range j' ×ˢ Ioo (-r) (2*r)
local notation "Wl" => truncated f.boundary (j := j) (a := a) (2*r) (fun t => -r < t)
local notation "Wr" => truncated g.boundary (j := j') (a := a) (2*r) (fun t => -r ≤ t)
variable (hr : 0 < r) (hra : 2*r < a)

open Geometry.TameParameterSpace Geometry.TameGrowth Geometry.MicroRecipe TameStateFamily
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M']
variable (H : AmbientSpinSystem (Ambient d))
local notation "sL" => workingSource H (pointOfCollar u hc (ha.trans haR)) a ha.le haR
local notation "sR" => workingSource H (pointOfCollar v hc' (ha.trans haR)) a ha.le haR
local notation "sG" => gluedWorkingSource u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eL" => leftWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eR" => rightWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "ML" => ιL '' Wl
local notation "MR" => ιR '' Wr
local notation "Ctx" => BoundaryQuantum.ShellContext
variable (hseam : ∀ z i, f.boundaryMap (j z) ≠ H.position i)

include hr hra hseam in
def leftShellContext :
    letI := (A).chartedSpace
    ∀ [CompactSpace (Completion B₀ a)], Ctx eL (witnessRegion f.boundary a (2*r)) ML MR (strip (-r) 0) := by
  letI := (A).chartedSpace
  intro _
  refine { T := shellPlacement u ha '' Vₗ, I := shellCut Vₗ (shellPlacement u ha) 0,
           O := shellCut Vₗ (shellPlacement u ha) r,
           input := image_mono inter_subset_left, output := image_mono inter_subset_left,
           inside := (shell_parent_subsets u v j j' ha hr hra).1,
           input_sites := ?_, output_sites := ?_, half := ?_, exclusive := ?_ }
  · exact (left_shell_input_sites u v hc hc' j j' hj hj' ha haR agree opposite hr hra sG (fun _ => rfl) hseam).symm
  · apply (sG).regionSites_mono
    rw [glued_extension_overlap u v hc hc' j j' hj hj' ha haR agree opposite hr (by linarith)]
    exact left_shell_output_contains u v hc hc' j j' hj hj' ha haR agree opposite hr hra
  · rw [glued_extension_overlap u v hc hc' j j' hj hj' ha haR agree opposite hr (by linarith)]
    exact image_mono (fun _ h => ⟨h.1,h.2.trans hr⟩)
  · exact (shell_exclusive_disjoint u v hc hc' j j' hj hj' ha haR agree opposite hr hra).1

include hr hra in
def rightShellContext :
    letI := (A).chartedSpace
    ∀ [CompactSpace (Completion B₀ a)], Ctx eR (witnessRegion g.boundary a (2*r)) MR ML (strip 0 r) := by
  letI := (A).chartedSpace
  intro _
  refine { T := shellPlacement v ha '' Vᵣ, I := shellCut Vᵣ (shellPlacement v ha) 0,
           O := shellCut Vᵣ (shellPlacement v ha) r,
           input := image_mono inter_subset_left, output := image_mono inter_subset_left,
           inside := (shell_parent_subsets u v j j' ha hr hra).2,
           input_sites := ?_, output_sites := ?_, half := ?_, exclusive := ?_ }
  · exact congrArg (sG).regionSites (right_shell_cuts u v hc hc' j j' hj hj' ha haR agree opposite hr hra).1.symm
  · apply (sG).regionSites_mono
    rw [inter_comm,glued_extension_overlap u v hc hc' j j' hj hj' ha haR agree opposite hr (by linarith)]
    exact (right_shell_cuts u v hc hc' j j' hj hj' ha haR agree opposite hr hra).2.symm.subset
  · rw [inter_comm,glued_extension_overlap u v hc hc' j j' hj hj' ha haR agree opposite hr (by linarith)]
    exact image_mono (fun _ h => ⟨(neg_nonpos.mpr hr.le).trans h.1,h.2⟩)
  · exact (shell_exclusive_disjoint u v hc hc' j j' hj hj' ha haR agree opposite hr hra).2

variable {micro : ℝ} {U : Set (Ambient d)} (hscale : 256*r ≤ R) (hμ : 0 < micro)
  (hmax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) (data : BallDataOn H U R)
  (ref : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))

include hscale hμ hmax ref in
theorem leftShellContext_recovers (buffer : (pointOfCollar u hc (ha.trans haR)).HasDataBuffer U a) :
    letI := (A).chartedSpace
    ∀ [CompactSpace (Completion B₀ a)],
    let b := leftShellContext u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam
    ∃ Φ : QChannel ((sL).RegionBasis b.I) ((sL).RegionBasis b.O),
      ∀ (Q : Type*) [Fintype Q] [DecidableEq Q],
        Realizes ((constraints sL data b.T r (by linarith)).witnessStatesWithAncilla Q)
          (((sL).restriction b.input).ancilla Q) (((sL).restriction b.output).ancilla Q) (Φ.ancilla Q) := by
  letI := (A).chartedSpace
  intro _
  exact working_shell_recovery u hc H ha haR hr hra hscale hμ hmax data buffer ref
    (K := range j) ⟨(isCompact_range hj.continuous).isClosed,hj.isOpen_range⟩ Vₗ
    (fun _ h => ⟨h.1,h.2.1.le,h.2.2⟩)
    (fun _ h => ⟨h.1,by linarith [h.2.1],by linarith [h.2.2]⟩)

include hscale hμ hmax ref in
theorem rightShellContext_recovers (buffer : (pointOfCollar v hc' (ha.trans haR)).HasDataBuffer U a) :
    letI := (A).chartedSpace
    ∀ [CompactSpace (Completion B₀ a)],
    let b := rightShellContext u v hc hc' j j' hj hj' ha haR agree opposite hr hra H
    ∃ Φ : QChannel ((sR).RegionBasis b.I) ((sR).RegionBasis b.O),
      ∀ (Q : Type*) [Fintype Q] [DecidableEq Q],
        Realizes ((constraints sR data b.T r (by linarith)).witnessStatesWithAncilla Q)
          (((sR).restriction b.input).ancilla Q) (((sR).restriction b.output).ancilla Q) (Φ.ancilla Q) := by
  letI := (A).chartedSpace
  intro _
  exact working_shell_recovery v hc' H ha haR hr hra hscale hμ hmax data buffer ref
    (K := range j') ⟨(isCompact_range hj'.continuous).isClosed,hj'.isOpen_range⟩ Vᵣ
    Subset.rfl (fun _ h => ⟨h.1,by linarith [h.2.1],by linarith [h.2.2]⟩)

end ExtendibilityPaper.SectionEight
