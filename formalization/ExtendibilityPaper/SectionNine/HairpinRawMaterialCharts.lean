import ExtendibilityPaper.SectionNine.HairpinMaterialAttachmentFace

/-! # The normalized cap and handle charts agree exactly on material identifications

The model coordinate and the lifted material coordinate on the three
compact pieces have the same fibers. Thus a physical self-intersection
away from the attaching disk does not identify two source points. -/
noncomputable section
open Set Metric Function Topology Real
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder ExtendibilityPaper.Geometry MovingAnnuli SectionEight
open BridgeSpine.CapHandle
variable {d : ℕ} (S : BridgeShape d)
local notation "V" => Hairpin.Ambient d
local notation "P" => ℝ × Geometry.Ambient (d+1)

abbrev NarrowRingPoints (d : ℕ) := ↥{r : Rings d | (markedRing d).map r.2∈range (innerRing d).map}
abbrev NarrowHandlePoints (d : ℕ) := ↥(Icc (-1:ℝ) 1 ×ˢ closedBall (0:Geometry.Ambient (d+1)) 1)

instance : CompactSpace (NarrowRingPoints d) := isCompact_iff_compactSpace.mp
  (((isCompact_range (innerRing d).map.contMDiff.continuous).isClosed.preimage
    ((markedRing d).map.contMDiff.continuous.comp continuous_snd))).isCompact

instance : CompactSpace (NarrowHandlePoints d) :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.prod (isCompact_closedBall _ _))

variable (A : StandardAttachment S.outerDisk S.holeDisk S.collarGerm)

theorem narrow_ring_on_shell (r : NarrowRingPoints d) :
    S.ringMap r.val∈(S.outerDisk r.val.1).image \ interior (S.holeDisk r.val.1).image := by
  rw [S.shell_eq]
  exact mem_image_of_mem _ r.property

private theorem ring_cap (round : A.Round) (r : NarrowRingPoints d) :
    A.annulus r.val.1 (S.ringMap r.val)∈capBall d r.val.1 := by
  have h := mem_image_of_mem (A.annulus r.val.1) (S.narrow_ring_on_shell r)
  rw [A.shell_image] at h
  obtain ⟨z,hz,eq⟩ := h.1
  rw [←eq]
  exact (round.round_cap _ _).mpr hz

private theorem end_chart (q : NarrowHandlePoints d) (i : Bool) (he : q.val.1=portSign i) :
    S.tubeMap q.val∈(A.annulus i).source ∧ A.annulus i (S.tubeMap q.val)=physicalHandle q.val := by
  have face := A.material_end i (0,q.val.2) (A.closed_face i ⟨rfl,q.property.2⟩) q.property.2
  have eq : (portSign i*(1+(0:ℝ)),q.val.2)=q.val := Prod.ext (by simp [he]) rfl
  simpa only [S.collarGerm_apply,eq] using face

private theorem end_material (q : NarrowHandlePoints d) (r : NarrowRingPoints d)
    (he : q.val.1=portSign r.val.1) (physical : S.tubeMap q.val=S.ringMap r.val) :
    S.tubeLift q=S.ringPoint r.val := by
  obtain ⟨v,hv,eq⟩ := S.collarGerm_slice r.val.1 (t:=0) (by norm_num)
    (by simp [S.depth_pos.le]) (mem_closedBall_zero_iff.mp q.property.2)
  have par : (portSign r.val.1*(1+(0:ℝ)),q.val.2)=q.val := Prod.ext (by simp [he]) rfl
  rw [S.collarGerm_apply,par] at eq
  norm_num at eq
  obtain ⟨y,z,_,hy,hz⟩ := S.material v 0 hv (by simpa using S.depth_pos.le)
  have same : (markedRing d).map r.val.2=attachmentChart d (v,0) :=
    placedMap_one_injective _ _ _ (physical.symm.trans eq)
  apply S.handlePoint_eq_ringPoint.mpr
  exact ⟨physical,z,(hz 0 le_rfl).trans same.symm⟩

theorem narrow_attachment_iff (round : A.Round) (q : NarrowHandlePoints d) (r : NarrowRingPoints d) :
    S.tubeLift q=S.ringPoint r.val ↔ physicalHandle q.val=A.annulus r.val.1 (S.ringMap r.val) := by
  constructor
  · intro h
    obtain ⟨same,core⟩ := S.handlePoint_eq_ringPoint.mp h
    have he := S.material_attachment_parameter r.val.1 q.property core r.property same
    have endpt := (S.end_chart A q r.val.1 he).2
    change S.tubeMap q.val=S.ringMap r.val at same
    rw [same] at endpt
    exact endpt.symm
  · intro h
    have face := handle_capBall r.val.1 q.property (h ▸ S.ring_cap A round r)
    have he : q.val.1=portSign r.val.1 := by
      cases hr : r.val.1 <;> simp [hr,portSign] at face ⊢ <;> linarith
    obtain ⟨inChart,atEnd⟩ := S.end_chart A q r.val.1 he
    apply S.end_material q r he
    exact (A.annulus r.val.1).injOn inChart (A.shell_source _ (S.narrow_ring_on_shell r)) (atEnd.trans h)

end ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
#print axioms ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape.narrow_attachment_iff
