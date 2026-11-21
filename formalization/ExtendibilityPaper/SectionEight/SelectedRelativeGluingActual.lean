import ExtendibilityPaper.SectionEight.GluedSelectedPlacement
import ExtendibilityPaper.SectionEight.SelectedRelativeGluing
import ExtendibilityPaper.SectionEight.GluedExtensionFromReference

/-! # Corollary 8.7 on the actual selected witnesses

Fixed boundary labels `KL`, `KR` off the seam receive no exterior collar on
either parent or on the glued region. The two oriented seam shells lie over
seam labels, hence inside both selected parent witnesses, and the selected
cuts retain the whole seam overlap. The actual selected placement is the
shortening of the ordinary one, so the gluing theorems hold for states given
on the selected witnesses only, with the recovery channels of the ordinary
placement. No state is extended across a fixed boundary component. -/
noncomputable section
attribute [local irreducible] ExtendibilityPaper.ImmersedConstraints.Source.regionSites
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 512
namespace ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ExtensionSide ExtensionPair ImmersedConstraints
open TameParameterSpace TameStateFamily Geometry.TameGrowth Geometry.MicroRecipe
open scoped Manifold ContDiff
variable {d : ℕ} [NeZero d]

section Shell
variable {P D : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace d) P]
  [TopologicalSpace D] [ChartedSpace (Ambient (d-1)) D] {f₀ : ImmersedRegion d P D}
  {n₀ : f₀.UnitNormal} {R₀ a₀ w : ℝ}

/-- A shell over unfixed boundary labels, of outward height less than the
witness width, lies in the selected witness. -/
theorem shell_inside_selected (u₀ : f₀.InnerNormalCollar n₀ R₀) (ha₀ : 0 < a₀) (K : Set D)
    (V : Set (D × ℝ)) (hV : ∀ p ∈ V, p.1 ∉ K ∧ p.2 ∈ Icc (-a₀) a₀ ∧ p.2 < w) :
    shellPlacement u₀ ha₀ '' V ⊆ selectedWitnessRegion f₀.boundary a₀ K w := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨hK,band,ht⟩ := hV p hp
  rw [shellPlacement_on_band u₀ ha₀ p band]
  unfold outwardPlacement
  by_cases h0 : 0 ≤ p.2
  · rw [signedChart_of_nonpos u₀ a₀ a₀ _ (show -p.2 ≤ 0 by linarith)]
    exact (outer_mem_selectedWitnessRegion_iff ..).mpr (Or.inr ⟨hK,show -w < -p.2 by linarith⟩)
  · rw [signedChart_of_nonneg u₀ a₀ a₀ _ (show 0 ≤ -p.2 by linarith)]
    exact original_mem_selectedWitnessRegion ..

end Shell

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

local notation "A" => immersedGluedAtlas u v hc hc' j j' hj hj' ha haR agree opposite
local notation "G₀" => parametrizedGluedRegion u v hc hc' j j' hj hj' ha haR agree opposite
local notation "c" => immersedCollars u v j j' hj.continuous hj'.continuous ha.le haR
local notation "L" => ExtensionPair.left ha j j' c
local notation "T" => ExtensionPair.right ha j j' c

local notation "B₀" => ImmersedRegion.boundary G₀
set_option quotPrecheck false
local notation "ιL" => embedding (B := B₀) f.boundary L
local notation "ιR" => embedding (B := B₀) g.boundary T
variable {r : ℝ} (hr : 0 < r)
local notation "Wl" => truncated f.boundary (j := j) (a := a) (2*r) (fun t => -r < t)
local notation "Wr" => truncated g.boundary (j := j') (a := a) (2*r) (fun t => -r ≤ t)
local notation "Vₗ" => range j ×ˢ Ico (-r) (2*r)
local notation "Vᵣ" => range j' ×ˢ Ioo (-r) (2*r)

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M']

variable (H : AmbientSpinSystem (Ambient d))
local notation "sL" => workingSource H (pointOfCollar u hc (ha.trans haR)) a ha.le haR
local notation "sR" => workingSource H (pointOfCollar v hc' (ha.trans haR)) a ha.le haR
local notation "sG" => gluedWorkingSource u v hc hc' j j' hj hj' ha haR agree opposite H

variable (KL : Set S) (KR : Set S')
local notation "F₀" => {z : Faces j j' | Sum.elim (fun s => s.val ∈ KL) (fun s => s.val ∈ KR) z}
local notation "SL" => selectedWitnessRegion f.boundary a KL (2*r)
local notation "SR" => selectedWitnessRegion g.boundary a KR (2*r)
local notation "SG" => selectedWitnessRegion B₀ a F₀ (2*r)

variable (h₂ : 2*r < a) (hL : ∀ z, j z ∉ KL) (hR : ∀ z, j' z ∉ KR)
local notation "pActual" => actualBoundaryPlacement u v hc hc' j j' hj hj' ha haR agree opposite hr H h₂
local notation "pSel" =>
  actualSelectedBoundaryPlacement u v hc hc' j j' hj hj' ha haR agree opposite hr H KL KR h₂ hL hR

include hr h₂ hL hR in
omit [T2Space M] [CompactSpace S] [T2Space S] [IsManifold (𝓡 (d-1)) ∞ S] [T2Space M']
  [CompactSpace S'] [T2Space S'] [IsManifold (𝓡 (d-1)) ∞ S'] [TopologicalSpace N] [CompactSpace N]
  [T2Space N] [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M'] in
/-- Both oriented seam shells lie in the selected parent witnesses. -/
theorem selected_shell_parent_subsets :
    shellPlacement u ha '' Vₗ ⊆ SL ∧ shellPlacement v ha '' Vᵣ ⊆ SR := by
  constructor
  · apply shell_inside_selected u ha KL
    rintro ⟨_,t⟩ ⟨⟨z,rfl⟩,ht⟩
    exact ⟨hL z,⟨by linarith [ht.1],by linarith [ht.2]⟩,ht.2⟩
  · apply shell_inside_selected v ha KR
    rintro ⟨_,t⟩ ⟨⟨z,rfl⟩,ht⟩
    exact ⟨hR z,⟨by linarith [ht.1],by linarith [ht.2]⟩,ht.2⟩

include hL hR in
/-- The selected parent witnesses and the selected glued witness shorten
the ordinary placement without removing any point of the seam overlap. -/
theorem actual_selection :
    letI := (A).chartedSpace
    letI := (A).isManifold
    (pActual).Selection SL SR SG := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  have fit : r < a := by linarith
  obtain ⟨lc,rc⟩ := glued_selected_extension_cuts u v hc hc' j j' hj hj' ha haR agree opposite
    hr fit KL KR hL hR
  obtain ⟨fullL,fullR⟩ := glued_extension_cuts u v hc hc' j j' hj hj' ha haR agree opposite hr fit
  have sel : (ιL '' Wl) ∩ (ιR '' Wr) ⊆ SG := by
    intro z hz
    have inStrip := glued_extension_overlap u v hc hc' j j' hj hj' ha haR agree opposite hr fit ▸ hz
    obtain ⟨p,_,ident⟩ := inStrip
    exact ident ▸ original_mem_selectedWitnessRegion B₀ a F₀ (2*r) ((c).chart p)
  refine ⟨visibleRegion_subset_selectedWitnessRegion .., visibleRegion_subset_selectedWitnessRegion ..,
    ?_,?_,glued_selected_extension_union u v hc hc' j j' hj hj' ha haR agree opposite hr fit KL KR hL hR⟩
  · intro z hz
    change z ∈ ιL '' (Wl ∩ SL)
    have hz' : z ∈ (ιL '' Wl) ∩ (ιR '' Wr) := hz
    rw [lc]
    rw [fullL,fullR] at hz'
    exact ⟨sel hz,hz'.1.2⟩
  · intro z hz
    change z ∈ ιR '' (Wr ∩ SR)
    have hz' : z ∈ (ιL '' Wl) ∩ (ιR '' Wr) := hz
    rw [rc]
    rw [fullL,fullR] at hz'
    exact ⟨sel hz,hz'.2.2⟩

local notation "hSel" => actual_selection u v hc hc' j j' hj hj' ha haR agree opposite hr H KL KR h₂ hL hR

/-- The actual selected placement is the shortening of the ordinary one. -/
theorem actualSelected_eq_select :
    letI := (A).chartedSpace
    letI := (A).isManifold
    pSel = (pActual).select hSel := rfl

variable (hs : ∀ z i, f.boundaryMap (j z) ≠ H.position i)
  {micro : ℝ} {U : Set (Ambient d)} (hscale : 256*r ≤ R) (hμ : 0 < micro)
  (hmax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) (data : BallDataOn H U R)
  (ref : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
  (bufferL : (pointOfCollar u hc (ha.trans haR)).HasDataBuffer U a)
  (bufferR : (pointOfCollar v hc' (ha.trans haR)).HasDataBuffer U a)
local notation "siteFree" => actual_noSeam u v hc hc' j j' hj hj' ha haR agree opposite hr H h₂ hs
local notation "bL" => leftShellContext u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H hs
local notation "bR" => rightShellContext u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H
local notation "inSel" => selected_shell_parent_subsets u v j j' ha hr KL KR h₂ hL hR

include hscale hμ hmax ref bufferL bufferR in
/-- Corollary 8.7 with the spectator-correlated state on the selected left
witness. The same right recovery channel serves the full left witness. -/
theorem selected_relative_boundary_gluing_common.{z} :
    letI := (A).chartedSpace
    letI := (A).isManifold
    ∃ G, BoundaryQuantum.RelativeGluingWith.{_,_,_,_,z,_} pActual siteFree data (by linarith) G ∧
      BoundaryQuantum.RelativeGluingWith.{_,_,_,_,z,_} pSel siteFree data (by linarith) G := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  obtain ⟨Φ,hΦ⟩ := leftShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H hs
    hscale hμ hmax data ref bufferL
  obtain ⟨Ψ,hΨ⟩ := rightShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H
    hscale hμ hmax data ref bufferR
  refine ⟨(pActual).backwardChannel bR Ψ,?_,?_⟩
  · exact BoundaryQuantum.relative_gluing_with pActual siteFree data _ bL bR Φ Ψ (fun Z _ _ => hΦ _) (hΨ _)
  · exact BoundaryQuantum.selected_relative_gluing_with pActual hSel siteFree data _ bL bR
      (inSel).1 (inSel).2 Φ Ψ (fun Z _ _ => hΦ _) (hΨ _)

include hscale hμ hmax ref bufferL bufferR in
/-- The same statement with the two parents interchanged: the spectator is
correlated with the right parent and given on its selected witness. -/
theorem right_selected_relative_boundary_gluing_common.{z} :
    letI := (A).chartedSpace
    letI := (A).isManifold
    ∃ G, BoundaryQuantum.RelativeGluingWith.{_,_,_,_,z,_} (pActual).swap (siteFree).symm data (by linarith) G ∧
      BoundaryQuantum.RelativeGluingWith.{_,_,_,_,z,_} (pSel).swap (siteFree).symm data (by linarith) G := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  obtain ⟨Φ,hΦ⟩ := leftShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H hs
    hscale hμ hmax data ref bufferL
  obtain ⟨Ψ,hΨ⟩ := rightShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H
    hscale hμ hmax data ref bufferR
  refine ⟨((pActual).swap).backwardChannel bL Φ,?_,?_⟩
  · exact BoundaryQuantum.relative_gluing_with (pActual).swap (siteFree).symm data _ bR bL Ψ Φ
      (fun Z _ _ => hΨ _) (hΦ _)
  · exact BoundaryQuantum.selected_relative_gluing_with (pActual).swap (hSel).swap (siteFree).symm data _
      bR bL (inSel).2 (inSel).1 Ψ Φ (fun Z _ _ => hΨ _) (hΦ _)

include hscale hμ hmax ref bufferL bufferR in
theorem selected_relative_boundary_gluing_from_reference.{z} :
    letI := (A).chartedSpace
    letI := (A).isManifold
    BoundaryQuantum.UniformRelativeGluing.{_,_,_,_,z,_} pSel siteFree data (by linarith) := by
  exact (selected_relative_boundary_gluing_common u v hc hc' j j' hj hj' ha haR
    agree opposite hr H KL KR h₂ hL hR hs hscale hμ hmax data ref bufferL bufferR).elim
    fun G hG => ⟨G,hG.2⟩

include hscale hμ hmax ref bufferL bufferR in
theorem right_selected_relative_boundary_gluing_from_reference.{z} :
    letI := (A).chartedSpace
    letI := (A).isManifold
    BoundaryQuantum.UniformRelativeGluing.{_,_,_,_,z,_} (pSel).swap (siteFree).symm data (by linarith) := by
  exact (right_selected_relative_boundary_gluing_common u v hc hc' j j' hj hj' ha haR
    agree opposite hr H KL KR h₂ hL hR hs hscale hμ hmax data ref bufferL bufferR).elim
    fun G hG => ⟨G,hG.2⟩

include hscale hμ hmax ref bufferL bufferR in
/-- Theorem 8.6 for witnesses given on the selected regions only. -/
theorem selected_boundary_gluing_from_reference :
    letI := (A).chartedSpace
    letI := (A).isManifold
    BoundaryQuantum.UniformGluing pSel siteFree data (by linarith) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  obtain ⟨Φ,hΦ⟩ := leftShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H hs
    hscale hμ hmax data ref bufferL
  obtain ⟨Ψ,hΨ⟩ := rightShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr h₂ H
    hscale hμ hmax data ref bufferR
  exact ⟨_,_,BoundaryQuantum.selected_gluing_with pActual hSel siteFree data _ bL bR
    (inSel).1 (inSel).2 Φ Ψ (hΦ _) (hΨ _)⟩

end ExtendibilityPaper.SectionEight

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionEight.actual_selection,
      ``ExtendibilityPaper.SectionEight.actualSelected_eq_select,
      ``ExtendibilityPaper.SectionEight.selected_relative_boundary_gluing_common,
      ``ExtendibilityPaper.SectionEight.right_selected_relative_boundary_gluing_common,
      ``ExtendibilityPaper.SectionEight.selected_boundary_gluing_from_reference] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
