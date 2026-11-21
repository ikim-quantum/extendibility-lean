import ExtendibilityPaper.SectionNine.MergingConstructedChannel
import ExtendibilityPaper.SectionNine.MergingSelectedRetainedSectionHost
import ExtendibilityPaper.SectionNine.MergingPhysicalCapBridge
import ExtendibilityPaper.SectionNine.MergingCommonWorkingScales

/-! # Theorem 9.16 for the standard merging configurations

`merging_standard_of_native_presentation` assembles the merging channel for
a sphere of the manuscript family `Δ_m(s)` at thickness `a ≤ ratio * s`,
for a global state that is extendible at microscopic scales `micro`, `r`
with `mergingThicknessMultiplier d * R ≤ a`, `r ≤ R`, and has bounded local
dimension.

The proof fixes the placed cap bridge `Q` of `bridge_with_native_fillings`
with spin-free end spheres, passes to the common working scales, takes a
host ball large enough for the channel statement and for the placement of
the old host, and applies on the glued working source of the bridge and the
old host: the selected attachment at the placed ends, the retained working
section, and `placed_merging_channel`.

The only hypothesis that is not part of the manuscript statement is the
punctured presentation of the constructed bridge `Q` in each of its smooth
atlases. By `NativeDiskFillings Q O`, which is proved, it follows from the
third disk filling of the native chart of `Q`. -/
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

/-- The spin positions of an ambient spin system form a countable set. -/
theorem countable_range_position {n : ℕ} (H : AmbientSpinSystem.{0,q} (Ambient n)) :
    (range H.position).Countable := by
  have cover : range H.position ⊆
      ⋃ k : ℕ, H.position '' {i | H.position i ∈ closedBall (0 : Ambient n) k} := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨k,hk⟩ := exists_nat_ge (dist (H.position i) 0)
    exact mem_iUnion.mpr ⟨k,i,mem_closedBall.mpr hk,rfl⟩
  exact (countable_iUnion fun k : ℕ =>
    ((H.finite_on_compact _ (isCompact_closedBall 0 k)).image _).countable).mono cover

/-- **Theorem 9.16 for the standard merging configurations, given the
punctured presentation of the constructed bridge.** -/
theorem merging_standard_of_native_presentation {d : ℕ} (F : SmoothDiskEmbedding (d+2))
    (i : Fin (d+2)) {s a : ℝ} (fam : Family F i s) (ha : 0 < a) (small : a ≤ ratio (d+2) * s)
    (H : AmbientSpinSystem.{0,q} (Ambient (d+2))) (σ : GlobalState H.siteBasis)
    {micro r R : ℝ} (hm : 0 < micro) (hr : 0 < r)
    (microscopic : micro ≤ (MainScales.constants (d+2)).microscopic*r)
    (ext : MicroExtendible H σ micro r) (outer : r ≤ R)
    (thick : mergingThicknessMultiplier d * R ≤ a) (D : ℕ)
    (dimD : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D) :
    ∃ (ν : F.toImmersedRegion.UnitNormal)
      (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
      (O I : Bool → SmoothDiskEmbedding (d+2))
      (Q : MaterialCollar.Overlap (roundedTubeBody F i ν fam.tame.1 tube (a/8) (1/256))
        (⋃ j,(O j).image \ interior (I j).image) (⋃ j,windowCore F i ν fam.tame.1 tube j (a/8))
        (⋃ j,faceWindow F i ν fam.tame.1 tube j (a/8))
        (⋃ j,{z | reentrantTrench F (F.outwardNormal ν fam.tame.1 tube)
            (F.outwardNormal_normalTube_injOn ν fam.tame.1 tube) (F.boundaryMap '' rim i j)
            (a/8) (1/256) z ≤ 0} ∩ faceWindow F i ν fam.tame.1 tube j (a/8)) (a/8/1024)),
      NativeDiskFillings Q O ∧
      ((∀ A : AtlasData Q.phys,
          letI := A.chartedSpace
          letI := A.boundaryChartedSpace
          Nonempty (PuncturedPresentation (d+2) Q.Bridge A.Boundary)) →
        ∀ hb : Bornology.IsBounded (configuration F i a).support,
          let regs := (configuration F i a).ambientConfiguration H hb
          ∃ T : QChannel (Basis H.siteBasis regs.B × Basis H.siteBasis regs.E)
              (Basis H.siteBasis regs.B × Basis H.siteBasis regs.C),
            Merges ((QChannel.reindex (regs.supportCoordinates H.siteBasis)).mapState
              (σ.state regs.support)) T) := by
  obtain ⟨ν,tube,O,I,Q,native,sheet,seams,coreC,inside,host⟩ :=
    bridge_with_native_fillings (m:=d+1) F i fam ha small (range H.position)
      (countable_range_position H)
  refine ⟨ν,tube,O,I,Q,native,fun present hb => ?_⟩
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
  for decl in #[``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.merging_standard_of_native_presentation] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
