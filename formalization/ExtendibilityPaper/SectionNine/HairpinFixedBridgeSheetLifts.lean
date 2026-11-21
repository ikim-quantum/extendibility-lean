import ExtendibilityPaper.SectionNine.HairpinFixedBridgeSmoothStandard
import ExtendibilityPaper.SectionNine.HairpinFixedBridgeMaterial

/-! # The actual material lifts of the normalized shell and tube

The narrow tube lifts to the handle register. Each physical annulus lifts
to its own ring register. On the entire open rim neighborhood both
registers give the same continuous lift. This identifies the sheets even
when a distant part of the hairpin returns to the same physical point. -/
noncomputable section
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder ExtendibilityPaper.Geometry MovingAnnuli SectionEight
variable {d : ℕ} (S : BridgeShape d)
local notation "V" => Hairpin.Ambient d
local notation "P" => ℝ × Geometry.Ambient (d+1)

def ringCoordinate : range S.ringMap → Rings d :=
  (S.continuous_ringMap.isClosedEmbedding S.ringMap_injective).isEmbedding.toHomeomorph.symm

theorem ringCoordinate_apply (y : range S.ringMap) : S.ringMap (S.ringCoordinate y)=y.val :=
  congrArg Subtype.val ((S.continuous_ringMap.isClosedEmbedding S.ringMap_injective).isEmbedding.toHomeomorph.apply_symm_apply y)

/-- The physical ring coordinates have exactly one lift on the two broad annular sheets. -/
def ringLift (y : range S.ringMap) : S.Material := S.ringPoint (S.ringCoordinate y)

theorem continuous_ringLift : Continuous S.ringLift := S.continuous_ringPoint.comp
  (S.continuous_ringMap.isClosedEmbedding S.ringMap_injective).isEmbedding.toHomeomorph.symm.continuous

theorem shapeMap_ringLift (y : range S.ringMap) : S.shapeMap (S.ringLift y)=y.val := S.ringCoordinate_apply y

/-- The entire narrow shell belongs to the window on its designated material sheet. -/
theorem shell_ringLift (i : Bool) {y : V} (hy : y∈(S.outerDisk i).image \ interior (S.holeDisk i).image) :
    ∃ h : y∈range S.ringMap, S.ringLift ⟨y,h⟩∈S.window ∧ (S.ringCoordinate ⟨y,h⟩).1=i := by
  rw [S.shell_eq] at hy
  obtain ⟨_,⟨z,rfl⟩,rfl⟩ := hy
  obtain ⟨η,pos,inc⟩ := innerRing_buffer d
  obtain ⟨v,hv⟩ := inc z (mem_closedBall_self pos.le)
  let y := placedMap d 1 S.K S.q i ((innerRing d).map z)
  have eq : S.ringMap (i,v)=y := congrArg (placedMap d 1 S.K S.q i) hv
  let h : y∈range S.ringMap := ⟨(i,v),eq⟩
  have inv : S.ringCoordinate ⟨y,h⟩=(i,v) := S.ringMap_injective ((S.ringCoordinate_apply _).trans eq.symm)
  refine ⟨h,?_,congrArg Prod.fst inv⟩
  change S.ringPoint (S.ringCoordinate ⟨y,h⟩)∈S.window
  rw [inv]
  exact Or.inr ⟨(i,v),⟨z,hv.symm⟩,rfl⟩

private theorem cylinder_mem {q : P} (hq : q∈Icc (-1:ℝ) 1 ×ˢ closedBall (0:Geometry.Ambient (d+1)) 1) :
    S.tubeCoord q∈handleDomain d S.K S.q (S.w/2) :=
  S.tubeCoord_mem (abs_le.mpr hq.1) (mem_closedBall_zero_iff.mp hq.2)

/-- The narrow tube in the physical handle register of the same bridge material. -/
def tubeLift (q : ↥(Icc (-1:ℝ) 1 ×ˢ closedBall (0:Geometry.Ambient (d+1)) 1)) : S.Material :=
  S.handlePoint ⟨S.tubeCoord q.val,S.handleDomain_subset_bridgeDomain (S.cylinder_mem q.property)⟩

theorem continuous_tubeLift : Continuous S.tubeLift :=
  S.continuous_handlePoint.comp ((S.tubeCoord.continuous.comp continuous_subtype_val).subtype_mk _)

theorem tubeLift_window (q) : S.tubeLift q∈S.window :=
  Or.inl ⟨_,S.cylinder_mem q.property,rfl⟩

theorem shapeMap_tubeLift (q) : S.shapeMap (S.tubeLift q)=S.tubeMap q.val := rfl

/-- Across an open rim neighborhood the two lifts agree throughout the
overlap, including both sides of the attaching disk. -/
theorem rim_handle_eq_ring (i : Bool) {x : V} (hx : x∈S.rimDomain i) :
    let a : S.Handle := ⟨x,(S.rimDomain_height i hx).1⟩
    ∃ h : S.handleMap a∈range S.ringMap, S.handlePoint a=S.ringLift ⟨_,h⟩ ∧
      (S.ringCoordinate ⟨_,h⟩).1=i := by
  obtain ⟨hd,h,hh,ht⟩ := S.rimDomain_height i hx
  obtain ⟨v,hv,eq⟩ := S.slice_collar i hh.le hd ht
  obtain ⟨y,z,_,hy,hz⟩ := S.material v h hv hh.le
  let a : S.Handle := ⟨x,hd⟩
  have same : S.handleMap a=S.ringMap (i,y) := eq.trans (congrArg (placedMap d 1 S.K S.q i) hy.symm)
  let mem : S.handleMap a∈range S.ringMap := ⟨(i,y),same.symm⟩
  have inv : S.ringCoordinate ⟨_,mem⟩=(i,y) := S.ringMap_injective ((S.ringCoordinate_apply _).trans same)
  refine ⟨mem,?_,congrArg Prod.fst inv⟩
  change S.handlePoint a=S.ringPoint (S.ringCoordinate ⟨_,mem⟩)
  rw [inv]
  exact S.handlePoint_eq_ringPoint.mpr ⟨same,z,(hz 0 le_rfl).trans hy.symm⟩

/-- Continuous inverse on the actual material sheet over the rim. -/
def rimHandle (i : Bool) (y : S.rimNeighborhood i) : S.Handle := by
  refine ⟨S.handleOPH.symm y.val,?_⟩
  obtain ⟨x,hx,eq⟩ := y.property
  have hd := (S.rimDomain_height i hx).1
  change S.handleOPH x=y.val at eq
  rw [←eq,S.handleOPH.left_inv (S.handleOPH_source hd)]
  exact hd

theorem rimHandle_coord (i : Bool) (y : S.rimNeighborhood i) :
    (S.rimHandle i y).val∈S.rimDomain i ∧ S.handleMap (S.rimHandle i y)=y.val := by
  obtain ⟨x,hx,eq⟩ := y.property
  change S.handleOPH x=y.val at eq
  change S.handleOPH.symm y.val∈_ ∧ S.handleOPH (S.handleOPH.symm y.val)=_
  rw [←eq,S.handleOPH.left_inv (S.handleOPH_source (S.rimDomain_height i hx).1)]
  exact ⟨hx,rfl⟩

def rimLift (i : Bool) (y : S.rimNeighborhood i) := S.handlePoint (S.rimHandle i y)

theorem continuous_rimLift (i : Bool) : Continuous (S.rimLift i) := by
  apply S.continuous_handlePoint.comp
  apply Continuous.subtype_mk
  apply S.handleOPH.continuousOn_symm.comp_continuous continuous_subtype_val
  rintro ⟨_,x,hx,rfl⟩
  exact S.handleOPH.map_source (S.handleOPH_source (S.rimDomain_height i hx).1)

theorem rimLift_section (i : Bool) (y : S.rimNeighborhood i) :
    S.shapeMap (S.rimLift i y)=y.val ∧
      ∃ h : y.val∈range S.ringMap, S.rimLift i y=S.ringLift ⟨_,h⟩ ∧ (S.ringCoordinate ⟨_,h⟩).1=i := by
  obtain ⟨hr,phys⟩ := S.rimHandle_coord i y
  obtain ⟨h,eq,label⟩ := S.rim_handle_eq_ring i hr
  have mem : y.val∈range S.ringMap := phys ▸ h
  have same : (⟨S.handleMap (S.rimHandle i y),h⟩ : range S.ringMap)=⟨y.val,mem⟩ := Subtype.ext phys
  exact ⟨phys,mem,eq.trans (congrArg S.ringLift same),(congrArg (fun z => (S.ringCoordinate z).1) same).symm.trans label⟩

/-- The material inverse through each rounded rim has a positive buffer
even for points of the rounding beyond the narrow unrounded window. -/
theorem rimLift_buffer (i : Bool) (y : S.rimNeighborhood i) :
    ∃ η : ℝ, ∃ hη : 0<η, ∃ σ : C(closedBall y.val η,S.Material),
      (∀ z, S.shapeMap (σ z)=z.val) ∧ σ ⟨y.val,mem_closedBall_self hη.le⟩=S.rimLift i y := by
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp (S.rimNeighborhood_open i) y.val y.property
  let inside (z : closedBall y.val (r/2)) : S.rimNeighborhood i :=
    ⟨z.val,sub (closedBall_subset_ball (half_lt_self hr) z.property)⟩
  have cont : Continuous inside := continuous_subtype_val.subtype_mk _
  exact ⟨r/2,half_pos hr,⟨S.rimLift i ∘ inside,(S.continuous_rimLift i).comp cont⟩,
    fun z => (S.rimLift_section i (inside z)).1,rfl⟩

end ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
#print axioms ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape.rim_handle_eq_ring
