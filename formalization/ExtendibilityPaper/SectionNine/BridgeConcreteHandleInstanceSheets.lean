import ExtendibilityPaper.SectionNine.BridgeConcreteHandleInstance
import ExtendibilityPaper.SectionNine.BridgeConcreteHandleInstanceRounding
import ExtendibilityPaper.SectionNine.BridgeCapOriginalRealizationEndpoint
import ExtendibilityPaper.SectionNine.HairpinFixedBridgeSmoothRegion
import ExtendibilityPaper.SectionNine.BridgeHandleFilletRecognition
import ExtendibilityPaper.SectionNine.BridgeHandleUnmarkedRecognitionRim

/-! A nonvacuous handle input with full cap sheets.

The source is the literal round ball with two round holes, a regular
sublevel with its constructed manifold structure. It is placed on the body
of the additive rim rounding of the concrete chord handle. The physical
immersion is the glued map of the two annular charts and of the explicit
tube map, so it is not injective: both ends are mapped onto the same round
shell. Its material sheets are those of the placement.

Because the rounding contains the whole cap-and-handle union, each cap
sheet is mapped onto the whole physical shell and the whole closed handle
cylinder is attained through the handle chart, where the immersion is the
tube map. The puncture identity, the position of the holes and the disk
realization of the capped set hold. All hypotheses of
`MaterialSheets.puncturedPresentation_of_disk` are therefore satisfied by
an actual attached handle. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]

section Realized
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {S : StandardAttachment F G c} {R : RimRounding S} {k : ImmersedRegion (m+1) M N}

omit [NeZero m] in
/-- A shell point in the annular chart lies in the body of an additive
rounding. -/
theorem shell_mem_body (round : S.Round) (additive : handleBody m ⊆ R.capped) (i : Bool)
    {y : ℝ × Ambient m} (hy : y∈S.placement i '' closedBall 0 1 \ interior (S.hole i)) :
    y∈R.body := by
  have ball := (round.mem_ball_iff i y).mp hy.1
  have caps : y∈roundCaps m := ⟨i,ball⟩
  rw [roundCaps_eq] at caps
  refine ⟨additive (Or.inr caps),?_⟩
  have other {j : Bool} (ne : i≠j) : y∉interior (S.hole j) := by
    intro h
    have inJ : y∈S.capOpen j := S.filled_cap_inside j
      (image_mono (closedBall_subset_closedBall (by norm_num : (1/2:ℝ)≤1)) (interior_subset h))
    have inI : y∈S.capOpen i := S.filled_cap_inside i hy.1
    cases i <;> cases j
    · exact ne rfl
    · exact disjoint_left.mp S.cap_disjoint inI inJ
    · exact disjoint_left.mp S.cap_disjoint inJ inI
    · exact ne rfl
  rintro (h|h)
  · cases i
    · exact hy.2 h
    · exact other (by decide) h
  · cases i
    · exact other (by decide) h
    · exact hy.2 h

omit [NeZero m] in
/-- Over an additive rounding each cap sheet of the realized bridge is
mapped onto the whole physical shell. -/
theorem full_caps (Y : BodyPlacement R k) (round : S.Round) (T : PhysicalTube S)
    (additive : handleBody m ⊆ R.capped) (i : Bool) :
    (F i).image \ interior (G i).image ⊆
      (Y.region round T).map '' (Y.sheets round T).cap i := by
  intro z hz
  have shell : S.annulus i z∈S.placement i '' closedBall 0 1 \ interior (S.hole i) := by
    have h := mem_image_of_mem (S.annulus i) hz
    rwa [S.shell_image] at h
  obtain ⟨x,hx,eq,_⟩ := Y.shell_attained round T i hz (shell_mem_body round additive i shell)
  exact ⟨x,hx,eq⟩

omit [NeZero m] in
/-- Over an additive rounding the whole closed handle cylinder is attained
in the tube sheet, and there the immersion is the tube map. -/
theorem full_handle (Y : BodyPlacement R k) (round : S.Round) (T : PhysicalTube S)
    (additive : handleBody m ⊆ R.capped) {q : ℝ × Ambient m} (hq : q∈handleCylinder m) :
    ∃ x∈(Y.sheets round T).tube, S.tubeChart ((Y.sheets round T).coord x)=physicalHandle q ∧
      (Y.region round T).map x=T.map q := by
  have inBody : physicalHandle q∈R.body := by
    refine ⟨additive (Or.inl ⟨q,hq,rfl⟩),?_⟩
    have low := physicalHandle_height_le (q:=q) (abs_le.mpr hq.1) (mem_closedBall_zero_iff.mp hq.2)
    rintro (h|h)
    · have high := (S.holes_away false (interior_subset h)).1
      linarith
    · have high := (S.holes_away true (interior_subset h)).1
      linarith
  obtain ⟨x,eq,val⟩ := Y.handle_attained round T hq inBody
  have inTube : Y.position x∈S.tubeOpen := eq ▸ round.handle_inside ⟨q,hq,rfl⟩
  refine ⟨x,inTube,?_,val⟩
  change S.tubeChart (S.tubeChart.symm (Y.position x))=physicalHandle q
  rw [S.tubeChart.right_inv (S.tube_target inTube),eq]

end Realized

/-- An actual handle input. On the round ball with two round holes there
are a standard attachment in round normal form, a smooth immersion and
material sheets with the following properties. Each cap sheet is embedded
onto the whole shell between the nested disks of its end. The whole closed
handle cylinder is attained in the tube sheet, where the immersion is the
explicit tube map. The capped set contains the unrounded cap-and-handle
union, is the image of the unit ball under an ambient diffeomorphism,
contains both labeled holes in its interior, and removing their interiors
gives the occupied set. The unmarked presentation follows. -/
theorem exists_concrete_handle_input (m : ℕ) [NeZero m] :
    ∃ (M N : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace (m+1)) M)
      (_ : TopologicalSpace N) (_ : ChartedSpace (Ambient ((m+1)-1)) N)
      (_ : CompactSpace M) (_ : T2Space M)
      (S : StandardAttachment (outer (m:=m)) inner collarChart) (_ : S.Round)
      (f : ImmersedRegion (m+1) M N) (L : MaterialSheets S f),
      (∀ i, (outer (m:=m) i).image \ interior (inner (m:=m) i).image ⊆ f.map '' L.cap i) ∧
      (∀ i, InjOn f.map (L.cap i)) ∧
      (∀ q∈handleCylinder m, ∃ x∈L.tube, S.tubeChart (L.coord x)=physicalHandle q ∧
        f.map x=tubeMap q) ∧
      handleBody m ⊆ L.capped ∧
      (∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=L.capped) ∧
      (∀ i, S.hole i ⊆ interior L.capped) ∧
      L.capped \ (interior (S.hole false) ∪ interior (S.hole true))=L.occupied ∧
      Nonempty (PuncturedPresentation (m+1) M N) := by
  obtain ⟨S,round,⟨T,hT⟩⟩ : ∃ S : StandardAttachment (outer (m:=m)) inner collarChart,
      S.Round ∧ ∃ T : PhysicalTube S, T.map=tubeMap := by
    obtain ⟨S,round⟩ := standard_attachment_exists_round (outer (m:=m)) inner nested collarChart
      (fun i => by
        change _ ⊆ ((portAffine i).trans tubeMap).toHomeomorph.toOpenPartialHomeomorph.source
        rw [Homeomorph.toOpenPartialHomeomorph_source]
        exact subset_univ _)
      (fun i => ((portAffine i).trans tubeMap).contDiff.contDiffOn)
      (fun i => ((portAffine i).trans tubeMap).symm.contDiff.contDiffOn) face side
    exact ⟨S,round,{ map := tubeMap
                     smooth := tubeMap.contDiff
                     regular := fun q _ =>
                       chart_fderiv_injective tubeMap.toHomeomorph.toOpenPartialHomeomorph
                         tubeMap.contDiff.contDiffOn tubeMap.symm.contDiff.contDiffOn (mem_univ _)
                     collar := fun i p _ _ => rfl },rfl⟩
  obtain ⟨R,additive⟩ := exists_additive_rounding round
  let u : Ambient (m+1) := RoundBall.e0 (m+1)
  have unit : ‖u‖=1 := RoundBall.norm_e0 (m+1)
  have hu : ‖u‖≤1 := unit.le
  have hv : ‖-u‖≤1 := by rw [norm_neg,unit]
  have sep : 2≤dist u (-u) := by
    rw [dist_eq_norm,sub_neg_eq_add,←two_smul ℝ u,norm_smul,unit]
    norm_num
  have small : (1/4:ℝ)<1/2 := by norm_num
  have hr : (0:ℝ)<1/4 := by norm_num
  have hg := HairpinJoin.holeFunction_smooth u (-u) (1/4)
  have hL : (0:ℝ)<3 := by norm_num
  have hhole := HairpinJoin.holeFunction_hole hu hv sep small hr
  have hreg := HairpinJoin.holeFunction_regular (u:=u) (v:=-u) sep small hr
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
  haveI : IsManifold (𝓡∂ (m+1)) ∞ (SmoothHoledBall.Source (HairpinJoin.holeFunction u (-u) (1/4)) 0
      (0:Ambient (m+1)) 3) := SmoothHoledBall.source_isManifold hg hL hhole hreg
  haveI : IsManifold (𝓡 ((m+1)-1)) ∞ (SmoothHoledBall.Boundary (HairpinJoin.holeFunction u (-u) (1/4)) 0
      (0:Ambient (m+1)) 3) := SmoothHoledBall.boundary_isManifold hg hL hhole hreg
  haveI : CompactSpace (SmoothHoledBall.Source (HairpinJoin.holeFunction u (-u) (1/4)) 0
      (0:Ambient (m+1)) 3) := isCompact_iff_compactSpace.mp
      (SmoothHoledBall.isCompact_source hg hL hhole)
  have spec := HairpinJoin.roundChart_spec hu hv sep small hr
  obtain ⟨Y,_⟩ := exists_round_placement R (SmoothHoledBall.immersedRegion hg hL hhole hreg)
    spec.1 u (-u) hu hv sep hr small spec.2
  have capped := Y.capped_eq round T
  refine ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    S,round,Y.region round T,Y.sheets round T,
    fun i => full_caps Y round T additive i,(Y.sheets round T).cap_injective,
    fun q hq => ?_,?_,Y.capped_disk round T,Y.holes_inside round T,Y.puncture round T,
    (Y.sheets round T).puncturedPresentation_of_disk (Y.puncture round T) (Y.holes_inside round T)
      (Y.capped_disk round T)⟩
  · obtain ⟨x,hx,eq,val⟩ := full_handle Y round T additive hq
    exact ⟨x,hx,eq,val.trans (congrFun hT q)⟩
  · rw [capped]
    exact additive

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle.full_caps,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle.full_handle,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle.exists_concrete_handle_input] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle.exists_concrete_handle_input
