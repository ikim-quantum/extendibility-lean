import ExtendibilityPaper.SectionNine.BridgeHalfRecovery
import ExtendibilityPaper.SectionEight.GluedExtensionQuantum

/-! The bridge-side oriented shell lies inside both full positive witness
regions. Its one-sided reference circuit determines their common seam. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine
open SectionEight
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
variable (hseam : ∀ z i, f.boundaryMap (j z) ≠ H.position i)

local notation "FL" => ιL '' witnessRegion f.boundary a (2*r)
local notation "FR" => ιR '' witnessRegion g.boundary a (2*r)
local notation "TS" => ιR '' (shellPlacement v ha '' Vᵣ)
local notation "IS" => ιR '' shellCut Vᵣ (shellPlacement v ha) 0
local notation "OS" => ιR '' shellCut Vᵣ (shellPlacement v ha) r

include hr hra in
theorem bridge_shell_in_both :
    letI := (A).chartedSpace
    TS ⊆ FL ∧ TS ⊆ FR := by
  letI := (A).chartedSpace
  refine ⟨?_,image_mono (shell_parent_subsets u v j j' ha hr hra).2⟩
  rintro _ ⟨_,⟨⟨_,t⟩,⟨⟨z,rfl⟩,ht⟩,rfl⟩,rfl⟩
  have band : t ∈ Icc (-a) a := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have other : -t ∈ Icc (-a) a := ⟨by linarith [band.2],by linarith [band.1]⟩
  refine ⟨shellPlacement u ha (j z,-t),?_,?_⟩
  · rw [shellPlacement_on_band u ha _ other,mem_witnessRegion,outwardPlacement_height,lt_min_iff]
    change -(2*r) < -(-t) ∧ -(2*r) < 0
    constructor <;> linarith [ht.1]
  · exact (left_shell_position u v hc hc' j j' hj hj' ha haR agree opposite z (-t) other).trans
      (right_shell_position u v hc hc' j j' hj hj' ha haR agree opposite z t band).symm

variable {micro : ℝ} {U : Set (Ambient d)} (hscale : 256*r ≤ R) (hμ : 0 < micro)
  (hmax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) (data : BallDataOn H U R)
  (ref : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
  (buffer : (pointOfCollar v hc' (ha.trans haR)).HasDataBuffer U a)

local notation "cutL" => image_mono (truncated_subset_witness f.boundary j a (2*r) (by linarith) (fun t => -r < t)) (f := ιL)
local notation "cutR" => image_mono (truncated_subset_witness g.boundary j' a (2*r) (by linarith) (fun t => -r ≤ t)) (f := ιR)
local notation "full" => bridge_shell_in_both u v hc hc' j j' hj hj' ha haR agree opposite hr hra
local notation "startSub" => image_mono (image_mono inter_subset_left (f := shellPlacement v ha)) (f := ιR)
local notation "bctx" => rightShellContext u v hc hc' j j' hj hj' ha haR agree opposite hr hra H

include hscale hμ hmax ref buffer in
theorem bridge_half_determines_seam :
    letI := (A).chartedSpace
    letI := (A).isManifold
    ∀ (ρ : (sG).RegionState FL) (σ : (sG).RegionState FR),
    IsConsistentOn sG data FL r (by linarith) ρ → IsConsistentOn sG data FR r (by linarith) σ →
    ((sG).restriction ((show IS ⊆ TS from startSub).trans (full).1)).mapState ρ =
      ((sG).restriction ((show IS ⊆ TS from startSub).trans (full).2)).mapState σ →
    (sG).SeamAgree ML MR (((sG).restriction cutL).mapState ρ) (((sG).restriction cutR).mapState σ) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  intro ρ σ hρ hσ half
  obtain ⟨Φ,hΦ⟩ := rightShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr hra H
    hscale hμ hmax data ref buffer
  have ruleOnHost := ShellReadout.transport_realizes eR
    (rightWorkingEmbedding_isEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H) data (by linarith : r ≤ R)
    (bctx).input (bctx).output Φ PUnit.{1} (hΦ PUnit.{1})
  have hm : ML ∩ MR ⊆ OS := by
    rw [glued_extension_overlap u v hc hc' j j' hj hj' ha haR agree opposite hr (by linarith),
      (right_shell_cuts u v hc hc' j j' hj hj' ha haR agree opposite hr hra).2]
  exact BridgeAttachment.agree_from_half data (by linarith) (image_mono (bctx).input) (image_mono (bctx).output)
    (full).1 (full).2 cutL cutR hm (ShellReadout.transport eR Φ) ruleOnHost ρ σ hρ hσ half

local notation "TLS" => ιL '' (shellPlacement u ha '' Vₗ)
local notation "ILS" => ιL '' shellCut Vₗ (shellPlacement u ha) 0
local notation "OLS" => ιL '' shellCut Vₗ (shellPlacement u ha) r

include hr hra in
theorem bridge_left_shell_in_both :
    letI := (A).chartedSpace
    TLS ⊆ FL ∧ TLS ⊆ FR := by
  letI := (A).chartedSpace
  refine ⟨image_mono (shell_parent_subsets u v j j' ha hr hra).1,?_⟩
  rintro _ ⟨_,⟨⟨_,t⟩,⟨⟨z,rfl⟩,ht⟩,rfl⟩,rfl⟩
  have band : t ∈ Icc (-a) a := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have other : -t ∈ Icc (-a) a := ⟨by linarith [band.2],by linarith [band.1]⟩
  refine ⟨shellPlacement v ha (j' z,-t),?_,?_⟩
  · rw [shellPlacement_on_band v ha _ other,mem_witnessRegion,outwardPlacement_height,lt_min_iff]
    change -(2*r) < -(-t) ∧ -(2*r) < 0
    constructor <;> linarith [ht.1]
  · rw [right_shell_position u v hc hc' j j' hj hj' ha haR agree opposite z (-t) other,
      left_shell_position u v hc hc' j j' hj hj' ha haR agree opposite z t band]
    congr 2
    exact Prod.ext rfl (Subtype.ext (neg_neg t))

local notation "fullL" => bridge_left_shell_in_both u v hc hc' j j' hj hj' ha haR agree opposite hr hra
local notation "startL" => image_mono (image_mono inter_subset_left (f := shellPlacement u ha)) (f := ιL)
local notation "lctx" => leftShellContext u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam
variable (bufferL : (pointOfCollar u hc (ha.trans haR)).HasDataBuffer U a)

include hscale hμ hmax ref bufferL hseam in
/-- Orient the quotient from the bridge into the original region. Its left
vacuum half has heights [-r,0), and its right input has heights [0,r).
This places the spins at both outer endpoints as specified by 9.15. -/
theorem bridge_left_half_determines_seam :
    letI := (A).chartedSpace
    letI := (A).isManifold
    ∀ (ρ : (sG).RegionState FL) (σ : (sG).RegionState FR),
    IsConsistentOn sG data FL r (by linarith) ρ → IsConsistentOn sG data FR r (by linarith) σ →
    ((sG).restriction ((show ILS ⊆ TLS from startL).trans (fullL).1)).mapState ρ =
      ((sG).restriction ((show ILS ⊆ TLS from startL).trans (fullL).2)).mapState σ →
    (sG).SeamAgree ML MR (((sG).restriction cutL).mapState ρ) (((sG).restriction cutR).mapState σ) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  intro ρ σ hρ hσ half
  obtain ⟨Φ,hΦ⟩ := leftShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam
    hscale hμ hmax data ref bufferL
  have ruleOnHost := ShellReadout.transport_realizes eL
    (leftWorkingEmbedding_isEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H) data (by linarith : r ≤ R)
    (lctx).input (lctx).output Φ PUnit.{1} (hΦ PUnit.{1})
  have hm : ML ∩ MR ⊆ OLS := by
    rw [glued_extension_overlap u v hc hc' j j' hj hj' ha haR agree opposite hr (by linarith)]
    exact left_shell_output_contains u v hc hc' j j' hj hj' ha haR agree opposite hr hra
  exact BridgeAttachment.agree_from_half data (by linarith) (image_mono (lctx).input) (image_mono (lctx).output)
    (fullL).1 (fullL).2 cutL cutR hm (ShellReadout.transport eL Φ) ruleOnHost ρ σ hρ hσ half

local notation "pActual" => actualBoundaryPlacement u v hc hc' j j' hj hj' ha haR agree opposite hr H hra
local notation "WL" => witnessRegion f.boundary a (2*r)
local notation "WR" => witnessRegion g.boundary a (2*r)

/-- Matching on the bridge-side input for the actual positive extensions
suffices for the seam hypothesis of boundary gluing on those extensions. -/
theorem bridge_extension_match (hμ₀ : 0 < micro) (hscale₀ : 256*r ≤ R)
    (hm₀ : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hsite : ∀ z i, f.boundaryMap (j z) ≠ H.position i)
    (data₀ : BallDataOn H U R) (ref₀ : Admission.IsReferenceExtendible data₀ (standardScheduledConfigurations d micro r))
    (bf : (pointOfCollar u hc (ha.trans haR)).HasDataBuffer U a) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    ∀ (bridgeState : (sL).RegionState WL) (ρ : (sR).RegionState WR),
    IsConsistentOn sL data₀ WL r (by linarith only [hscale₀,hr]) bridgeState → IsConsistentOn sR data₀ WR r (by linarith only [hscale₀,hr]) ρ →
    ((sG).restriction ((show ILS ⊆ TLS from startL).trans (fullL).1)).mapState (((eL).toTarget WL).mapState bridgeState) =
      ((sG).restriction ((show ILS ⊆ TLS from startL).trans (fullL).2)).mapState (((eR).toTarget WR).mapState ρ) →
    (sG).SeamAgree ML MR ((pActual).leftWitness bridgeState) ((pActual).rightWitness ρ) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  intro bridgeState ρ hbridgeState hρ half
  have he := bridge_left_half_determines_seam u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hsite
    hscale₀ hμ₀ hm₀ data₀ ref₀ bf _ _ (((eL).isConsistentOn_toTarget_iff (pActual).embL data₀ WL _ _).mp hbridgeState)
    (((eR).isConsistentOn_toTarget_iff (pActual).embR data₀ WR _ _).mp hρ) half
  have hleft : ((sG).restriction cutL).mapState (((eL).toTarget WL).mapState bridgeState) =
      (pActual).leftWitness bridgeState := (eL).restriction_toTarget_state (pActual).intoL bridgeState
  have hright : ((sG).restriction cutR).mapState (((eR).toTarget WR).mapState ρ) =
      (pActual).rightWitness ρ := (eR).restriction_toTarget_state (pActual).intoR ρ
  exact hleft ▸ hright ▸ he

end ExtendibilityPaper.SectionNine
