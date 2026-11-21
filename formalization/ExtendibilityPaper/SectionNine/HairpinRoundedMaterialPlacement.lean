import ExtendibilityPaper.SectionNine.HairpinMaterialRoundingWindow

/-! # The smooth fixed bridge on the actual hairpin sheets

The same rounding gives the immersion on the two-holed round source and
an injective placement of that source in the buffered material. The
labeled hole spheres land on their designated narrow annular sheets. -/
noncomputable section
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder ExtendibilityPaper.Geometry MovingAnnuli SectionEight GlobalSeed
open BridgeSpine BridgeSpine.CapHandle
variable {d : ℕ} (S : BridgeShape d)
local notation "V" => Hairpin.Ambient d
local notation "P" => ℝ × Geometry.Ambient (d+1)

theorem exists_buffered_round_bridge (hw : S.w≤1) (localShape : IsLocallyInjective S.shapeMap)
    (u v : V) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (small : r<1/2) :
    ∃ (ψ : V → V) (place : ↥(roundSource u v r) → S.Material) (η : ℝ) (hη : 0<η),
      Continuous place ∧ Injective place ∧ (∀ x, S.shapeMap (place x)=ψ x.val) ∧
      (∀ x, BufferedAt S.shapeMap (place x) η hη.le) ∧
      (∀ z∈roundSource u v r, ∃ O : Set V, IsOpen O ∧ z∈O ∧ ∃ g : V → V, ContDiffOn ℝ ∞ g O ∧
        (∀ y∈O, Injective (fderiv ℝ g y)) ∧ ∀ y∈O∩roundSource u v r, ψ y=g y) ∧
      (∀ i, ψ '' sphere (if i then v else u) r=frontier (S.outerDisk i).image ∧
        InjOn ψ (sphere (if i then v else u) r)) ∧
      (∀ i, ∃ U : Set V, IsOpen U ∧ sphere (if i then v else u) r ⊆ U ∧
        InjOn ψ (U ∩ roundSource u v r) ∧ MapsTo ψ (U ∩ roundSource u v r) (S.outerDisk i).image) ∧
      ∀ i (x : ↥(roundSource u v r)), x.val∈sphere (if i then v else u) r →
        ∃ z : NarrowRingPoints d, z.val.1=i ∧ place x=S.ringPoint z.val := by
  obtain ⟨A,round⟩ := S.exists_standardAttachment hw
  obtain ⟨Nb,Φ,openN,_,target,onN,capN,onRing,onHandle,regular⟩ := S.exists_physical_immersion A round
  obtain ⟨O,put,η,hη,op,inc,cp,one,physical,buffer,base⟩ := S.material_rounding_window A round localShape Nb Φ
    openN target onN capN (fun i w h => (onRing i w h).2) onHandle
  have rimIn := S.rim_in_cap_neighborhoods A capN
  obtain ⟨w,hw',thick⟩ := (attachingRims_compact (d:=d)).exists_cthickening_subset_open
    (op.inter ((openN false).union (openN true))) (subset_inter inc rimIn)
  let U := thickening w (attachingRims (d+1))
  have close : closure U⊆O∩(Nb false∪Nb true) := (closure_thickening_subset_cthickening _ _).trans thick
  obtain ⟨Ω,Z,_,agree,cut,labels⟩ := A.localized_round_source U isOpen_thickening
    (self_subset_thickening hw' _) u v hu hv sep hr small
  let K := range (S.rawCoord A)
  let Y := Ω \ (interior (A.hole false)∪interior (A.hole true))
  have back {z} (hz : z∈roundSource u v r) : Z.symm z∈Y := by
    rw [←cut] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    rwa [Z.symm_apply_apply]
  have cover {y} (hy : y∈Y) : y∈K∪O := by
    by_cases hit : y∈U
    · exact Or.inr (close (subset_closure hit)).1
    · exact Or.inl (S.raw_contains_punctured_body A round ⟨(agree _ hit).mp hy.1,hy.2⟩)
  let read (x : ↥(roundSource u v r)) : ↥(K∪O) := ⟨Z.symm x.val,cover (back x.property)⟩
  have cr : Continuous read := (Z.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have ir : Injective read := fun x y eq => Subtype.ext (Z.symm.injective (congrArg (fun t : ↥(K∪O) => t.val) eq))
  let ψ := Φ ∘ Z.symm
  have front (i) : frontier (S.outerDisk i).image ⊆ (S.outerDisk i).image \ interior (S.holeDisk i).image :=
    fun _ h => ⟨(S.outerDisk i).isClosed_image.frontier_subset h,fun hin => h.2 (S.disks_nested i (interior_subset hin))⟩
  have atFace (i) {a} (ha : a∈frontier (S.outerDisk i).image) : ψ (Z (A.annulus i a))=a := by
    change Φ (Z.symm (Z (A.annulus i a)))=a
    rw [Z.symm_apply_apply]
    exact (onRing i a (front i ha)).2
  refine ⟨ψ,put ∘ read,η,hη,cp.comp cr,one.comp ir,fun x => physical _,fun x => buffer _,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨D,opD,mem,g,sm,reg,eq⟩ := regular Ω U (close.trans inter_subset_right) agree _ (back hz)
    refine ⟨Z.symm ⁻¹' D,opD.preimage Z.symm.continuous,mem,g ∘ Z.symm,
      sm.comp Z.symm.contDiff.contDiffOn (fun _ h => h),?_,fun y hy => eq _ ⟨hy.1,back hy.2⟩⟩
    intro y hy
    rw [fderiv_comp y ((sm.contDiffAt (opD.mem_nhds hy)).differentiableAt (by simp))
      (Z.symm.contDiff.differentiable (by simp) _)]
    exact (reg _ hy).comp (diffeo_fderiv_injective Z.symm y)
  · intro i
    rw [←labels i]
    constructor
    · ext a
      constructor
      · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
        exact (atFace i hw).symm ▸ hw
      · intro aIn
        exact ⟨Z (A.annulus i a),⟨a,aIn,rfl⟩,atFace i aIn⟩
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ eq
      change ψ (Z (A.annulus i a))=ψ (Z (A.annulus i b)) at eq
      rw [atFace i ha,atFace i hb] at eq
      rw [eq]
  · intro i
    let D := (A.placement i) '' ball (0:V) 1
    have opD : IsOpen D := (A.placement i).toHomeomorph.isOpenMap _ isOpen_ball
    have inside : A.hole i ⊆ D := image_mono (closedBall_subset_ball (by norm_num))
    refine ⟨Z.symm ⁻¹' D,opD.preimage Z.symm.continuous,?_,?_⟩
    · rw [←labels i]
      rintro _ ⟨w,hw,rfl⟩
      change Z.symm (Z (A.annulus i w))∈D
      rw [Z.symm_apply_apply]
      apply inside ((A.compact_hole i).isClosed.frontier_subset ?_)
      rw [StandardAttachment.hole,←A.outer_label]
      exact mem_image_of_mem _ hw
    · have chart {z : V} (hz : z∈(Z.symm ⁻¹' D)∩roundSource u v r) :
          ψ z∈(S.outerDisk i).image ∧ A.annulus i (ψ z)=Z.symm z := by
        have avoid := (back hz.2).2
        have sh : Z.symm z∈(A.placement i '' closedBall 0 1) \ interior (A.hole i) := by
          refine ⟨image_mono ball_subset_closedBall hz.1,?_⟩
          intro h
          cases i
          · exact avoid (Or.inl h)
          · exact avoid (Or.inr h)
        rw [StandardAttachment.hole,←A.shell_image] at sh
        obtain ⟨w,mem,eq⟩ := sh
        have val : ψ z=w := by
          change Φ (Z.symm z)=w
          rw [←eq]
          exact (onRing i w mem).2
        exact ⟨val.symm ▸ mem.1,val.symm ▸ eq⟩
      exact ⟨fun x hx y hy eq => Z.symm.injective
        ((chart hx).2.symm.trans ((congrArg (A.annulus i) eq).trans (chart hy).2)),fun _ hz => (chart hz).1⟩
  · intro i x hx
    rw [←labels i] at hx
    obtain ⟨w,frontierW,hx⟩ := hx
    obtain ⟨z,lab,phy⟩ := S.narrow_ring_range i (front i frontierW)
    have h : S.rawCoord A (Sum.inr z)=Z.symm x.val := by
      change A.annulus z.val.1 (S.ringMap z.val)=_
      rw [lab,phy,←hx]
      exact (Z.symm_apply_apply _).symm
    have src : read x=⟨_,Or.inl (mem_range_self (f:=S.rawCoord A) (Sum.inr z))⟩ := Subtype.ext h.symm
    exact ⟨z,lab,(congrArg put src).trans (base (Sum.inr z))⟩

end ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
#print axioms ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape.exists_buffered_round_bridge
