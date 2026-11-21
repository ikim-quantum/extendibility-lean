import ExtendibilityPaper.SectionNine.MergingManuscriptTheorem
import ExtendibilityPaper.SectionNine.MergingNativeThirdFilling

/-! # Theorem 9.16 from the third filling

`merging_standard_of_third_filling` is Theorem 9.16 for the standard merging
configurations at thickness `a ≤ s/640`, with the single hypothesis
`NativeThirdFilling (d+1)` beyond the manuscript statement. The proof is that
of `merging_standard_of_native_presentation`, on the bridge of
`bridge_with_native_presentation`. A proof of `NativeThirdFilling` closes the
theorem with no further assembly. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
open _root_.ExtendibilityPaper.Geometry Geometry.MicroRecipe TameParameterSpace
  GeometricCollar ImmersedConstraints BridgeSpine PuncturedOldHost SectionEight
  WorkingCollar ImmersedRegion TameStateFamily SectionEight.ExtensionSide BridgeAttachment
  ImmersedHalfSpaceAtlas MaterialCollar InnerCap
open FiniteSystem FiniteEmbeddedWitness MarkovTensor LocalPurifiabilityEntropy
universe q

/-- **Theorem 9.16 for the standard merging configurations, given the third
filling.** -/
theorem merging_standard_of_third_filling {d : ℕ} (third : NativeThirdFilling (d+1))
    (F : SmoothDiskEmbedding (d+2))
    (i : Fin (d+2)) {s a : ℝ} (fam : Family F i s) (ha : 0 < a) (small : a ≤ ratio (d+2) * s)
    (H : AmbientSpinSystem.{0,q} (Ambient (d+2))) (σ : GlobalState H.siteBasis)
    {micro r R : ℝ} (hm : 0 < micro) (hr : 0 < r)
    (microscopic : micro ≤ (MainScales.constants (d+2)).microscopic*r)
    (ext : MicroExtendible H σ micro r) (outer : r ≤ R)
    (thick : mergingThicknessMultiplier d * R ≤ a) (D : ℕ)
    (dimD : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D) :
    ∀ hb : Bornology.IsBounded (configuration F i a).support,
      let regs := (configuration F i a).ambientConfiguration H hb
      ∃ T : QChannel (Basis H.siteBasis regs.B × Basis H.siteBasis regs.E)
          (Basis H.siteBasis regs.B × Basis H.siteBasis regs.C),
        Merges ((QChannel.reindex (regs.supportCoordinates H.siteBasis)).mapState
          (σ.state regs.support)) T := by
  intro hb
  obtain ⟨ν,tube,O,I,Q,present,sheet,seams,coreC,inside,host⟩ :=
    bridge_with_native_presentation (m:=d+1) third F i fam ha small (range H.position)
      (countable_range_position H)
  obtain ⟨μ,t,hμ,ht,ext',micro',step,hmacro,-,-,sc,-⟩ :=
    exists_common_working_scales H σ hm hr microscopic ext outer thick
  have hR' : 0 < a/16384000 := by positivity
  have fitR : 16384000*(a/16384000) ≤ a := le_of_eq (by ring)
  obtain ⟨L₁,-,chanAll⟩ := exists_workingAttachmentChannelAt.{q,0,0,0} F i fam (by omega) ha
    small ht hR' fitR hmacro hμ micro' (0 : Ambient (d+2))
  obtain ⟨L₂,hostAll⟩ := host 0
  obtain ⟨P,geom⟩ := hostAll (max L₁ L₂) (le_max_right _ _)
  have chan := chanAll (max L₁ L₂) (le_max_left _ _)
  obtain ⟨AQ,A,edge,-,rest⟩ := geom
  letI := AQ.chartedSpace
  letI := AQ.boundaryChartedSpace
  letI := AQ.isManifold
  letI := AQ.boundary_isManifold
  letI := AQ.compactSpace_boundary
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  letI := A.isManifold
  letI := A.boundary_isManifold
  letI := A.compactSpace_boundary
  obtain ⟨n,u,n',v,E,hc,hc',onOcc,-,-,-,-,-⟩ := rest
  obtain ⟨model⟩ := present AQ
  have hτ : (0:ℝ) < a/2048000 := by positivity
  have h8 : 8*t < a/2048000 := by linarith
  have opp := opposite_marks P A edge E u hτ v hτ
  have att := selected_attachment_on_placed_ends.{q,q} u v hc hc' P E (hostMark P A edge)
    (hostMark_isOpenEmbedding P A edge) (agree_marks P A edge E) opp H σ
    (range (outerLabel P A edge)) (hostMark_notMem_outerLabel P A edge) ht sc model ha small
    hmacro fitR hμ ext' micro' step D dimD (fun j => (seams j).1)
  obtain ⟨sec,-,-,right,vis,core,bridge,inB,-,hW,hWY,-⟩ := retained_working_section F i ν
    fam.tame.1 tube O I Q AQ P A edge H sheet coreC (fun side => (seams side).2) inside E
    (fun j x => (onOcc j x).1) u hc v hc' (by positivity : 0 < 8*t) h8 ht
    (by linarith : 2*t < 8*t) (by linarith : t ≤ a/8) (by linarith : a/2048000 ≤ a/512) ∅
    (range (outerLabel P A edge)) (fun _ => Set.notMem_empty _)
    (hostMark_notMem_outerLabel P A edge) subset_rfl
  obtain ⟨inY,T,merges⟩ := placed_merging_channel u v hc hc' P E (hostMark P A edge)
    (hostMark_isOpenEmbedding P A edge) (agree_marks P A edge E) opp H σ
    (range (outerLabel P A edge)) (hostMark_notMem_outerLabel P A edge) ht sc F i chan ext' att
    hW hWY _ right vis core bridge inB
  exact ⟨T,merges⟩

end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.merging_standard_of_third_filling] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
