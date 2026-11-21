import ExtendibilityPaper.SectionNine.HairpinFixedBridgeAttachment
import ExtendibilityPaper.SectionNine.HairpinEmbeddedWindow
import ExtendibilityPaper.SectionEight.GluedTopology

/-! The fixed material of the standard bridge with its collar. Two broad
marked annuli are glued to the deep, wide handle along every material
coincidence at the two attachments. The resulting compact Hausdorff space
and its normalized physical map depend only on the shape. The bridge
itself is the union of the two narrow annuli and the handle between the
attaching faces; a fixed metric neighborhood of it, on its own sheets,
stays inside this material. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder Geometry MovingAnnuli SectionEight Set Metric Topology
variable {d : ℕ}

/-- Source labels of the two annuli. -/
abbrev Rings (d : ℕ) := Bool × RoundAnnulus.Source (d+2)

theorem markedRing_injective (d : ℕ) : Function.Injective (markedRing d).map :=
  (templateChart d).injective.comp
    (RoundAnnulus.physicalMap_injective (d+2) (shellCenter d) 9 (5/2) (by norm_num) (by norm_num))

theorem markedRing_template (y : RoundAnnulus.Source (d+2)) :
    (markedRing d).map y=(template d).map (ringOccurrence d y) := by
  rw [←inserted_zero,inserted_ring]

theorem ringOccurrence_injective (d : ℕ) : Function.Injective (ringOccurrence d) := by
  intro x y h
  apply markedRing_injective d
  rw [markedRing_template,markedRing_template,h]

theorem core_template (z : RoundBall.Source (d+2)) :
    (Shoulder.core d (le_refl (0:ℝ))).map z=(template d).map (coreOccurrence d z) := by
  rw [←inserted_zero,inserted_core]

/-- A point of the broad annulus which lies on the initial finger is the
same material point of the host. -/
theorem ring_eq_core {y : RoundAnnulus.Source (d+2)} {z : RoundBall.Source (d+2)}
    (h : (Shoulder.core d (le_refl (0:ℝ))).map z=(markedRing d).map y) :
    ringOccurrence d y=coreOccurrence d z := by
  apply initial_injective
  rw [inserted_core,inserted_ring]
  exact h.symm

theorem placedMap_scale (s K q : ℝ) (i : Bool) (u : Hairpin.Ambient d) :
    placedMap d s K (s*q) i u=s • placedMap d 1 K q i u := by
  cases i <;> simp only [placedMap,ordinate,plane,ite_true,Bool.false_eq_true,ite_false] <;> module

namespace BridgeShape
variable (S : BridgeShape d)

abbrev Handle := ↥(bridgeDomain d S.K S.q S.w S.e)

def handleMap (x : S.Handle) : Hairpin.Ambient d := handleChart d (3/4) S.q x.val

def ringMap (p : Rings d) : Hairpin.Ambient d := placedMap d 1 S.K S.q p.1 ((markedRing d).map p.2)

theorem continuous_handleMap : Continuous S.handleMap :=
  (handleChart_smooth (d:=d) (3/4) S.q).continuous.comp continuous_subtype_val

theorem continuous_ringMap : Continuous S.ringMap := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  have hm : Continuous (fun y : RoundAnnulus.Source (d+2) => (markedRing d).map y) :=
    (markedRing d).map.contMDiff.continuous
  change Continuous (fun y : RoundAnnulus.Source (d+2) =>
    plane d (-1*(S.K+1)) (ordinate S.q i)+(1:ℝ) • (markedRing d).map y)
  exact continuous_const.add (hm.const_smul (1:ℝ))

theorem handleMap_injective : Function.Injective S.handleMap :=
  fun x y h => Subtype.ext (S.injOn x.property y.property h)

theorem markedRing_norm (y : RoundAnnulus.Source (d+2)) : ‖(markedRing d).map y‖≤S.K := by
  rw [markedRing_template]; exact S.templateBound _

/-- The two placed annuli are disjoint, and each is embedded. -/
theorem ringMap_injective : Function.Injective S.ringMap := by
  rintro ⟨i,y⟩ ⟨j,z⟩ h
  have hy := (PiLp.norm_apply_le ((markedRing d).map y) (1 : Fin (d+2))).trans (S.markedRing_norm y)
  have hz := (PiLp.norm_apply_le ((markedRing d).map z) (1 : Fin (d+2))).trans (S.markedRing_norm z)
  rw [Real.norm_eq_abs] at hy hz
  have h₁ := congrArg (fun u : Hairpin.Ambient d => u 1) h
  simp only [ringMap,placedMap,PiLp.add_apply,plane_one,PiLp.smul_apply,smul_eq_mul,one_mul] at h₁
  have hq := S.separated
  have hK := S.bound
  have hij : i=j := by
    cases i <;> cases j <;> simp only [ordinate,ite_true,Bool.false_eq_true,ite_false] at h₁
    · rfl
    · linarith [(abs_le.mp hy).1,(abs_le.mp hz).2]
    · linarith [(abs_le.mp hy).2,(abs_le.mp hz).1]
    · rfl
  subst hij
  have h₂ : (markedRing d).map y=(markedRing d).map z := by
    simpa [ringMap,placedMap] using h
  rw [markedRing_injective d h₂]

/-- Material coincidences of the handle with either annulus. The second
condition excludes the later crossing of the far side of the annulus. -/
def seam : Set (S.Handle × Rings d) :=
  {z | S.handleMap z.1=S.ringMap z.2 ∧
    (markedRing d).map z.2.2∈(Shoulder.core d (le_refl (0:ℝ))).image}

theorem seam_closed : IsClosed S.seam :=
  (isClosed_eq (S.continuous_handleMap.comp continuous_fst) (S.continuous_ringMap.comp continuous_snd)).inter
    ((Shoulder.core d (le_refl (0:ℝ))).isClosed_image.preimage
      ((markedRing d).map.contMDiff.continuous.comp (continuous_snd.comp continuous_snd)))

def toHandle : ↥S.seam ↪ S.Handle where
  toFun z := z.val.1
  inj' a b h := by
    apply Subtype.ext
    apply Prod.ext h
    apply S.ringMap_injective
    rw [←a.property.1,←b.property.1]
    exact congrArg S.handleMap h

def toRings : ↥S.seam ↪ Rings d where
  toFun z := z.val.2
  inj' a b h := by
    apply Subtype.ext
    refine Prod.ext ?_ h
    apply S.handleMap_injective
    rw [a.property.1,b.property.1]
    exact congrArg S.ringMap h

instance : CompactSpace S.Handle := isCompact_iff_compactSpace.mp (bridgeDomain_compact d S.K S.q S.w S.e)
instance : CompactSpace ↥S.seam := isCompact_iff_compactSpace.mp S.seam_closed.isCompact

theorem toHandle_closedEmbedding : IsClosedEmbedding S.toHandle :=
  (continuous_fst.comp continuous_subtype_val).isClosedEmbedding S.toHandle.injective

theorem toRings_closedEmbedding : IsClosedEmbedding S.toRings :=
  (continuous_snd.comp continuous_subtype_val).isClosedEmbedding S.toRings.injective

/-- The single fixed material: two broad annuli and the deep wide handle. -/
abbrev Material := Glued S.toHandle S.toRings

instance : T2Space S.Material := Glued.hausdorff _ _ S.toHandle_closedEmbedding S.toRings_closedEmbedding
instance : CompactSpace S.Material := Glued.compact_glued _ _

/-- The normalized physical map of the whole material. -/
def shapeMap : S.Material → Hairpin.Ambient d :=
  Glued.physicalMap S.toHandle S.toRings S.handleMap S.ringMap (fun z => z.property.1)

theorem continuous_shapeMap : Continuous S.shapeMap :=
  Glued.continuous_physicalMap _ _ _ _ _ S.continuous_handleMap S.continuous_ringMap

def handlePoint (x : S.Handle) : S.Material := Glued.left S.toHandle S.toRings x
def ringPoint (p : Rings d) : S.Material := Glued.right S.toHandle S.toRings p

@[simp] theorem shapeMap_handle (x : S.Handle) : S.shapeMap (S.handlePoint x)=S.handleMap x := rfl
@[simp] theorem shapeMap_ring (p : Rings d) : S.shapeMap (S.ringPoint p)=S.ringMap p := rfl

theorem continuous_handlePoint : Continuous S.handlePoint := continuous_quot_mk.comp continuous_inl
theorem continuous_ringPoint : Continuous S.ringPoint := continuous_quot_mk.comp continuous_inr

theorem handlePoint_eq_ringPoint {x : S.Handle} {p : Rings d} :
    S.handlePoint x=S.ringPoint p ↔ (x,p)∈S.seam := by
  unfold handlePoint ringPoint
  rw [Glued.left_eq_right_iff]
  constructor
  · rintro ⟨z,rfl,rfl⟩; exact z.property
  · exact fun h => ⟨⟨(x,p),h⟩,rfl,rfl⟩

theorem material_cover (b : S.Material) : (∃ x, S.handlePoint x=b) ∨ ∃ p, S.ringPoint p=b := by
  induction b using Quotient.inductionOn with
  | _ z => cases z with
           | inl x => exact Or.inl ⟨x,rfl⟩
           | inr y => exact Or.inr ⟨y,rfl⟩

/-- Both entire product collars are part of the seam: the handle chart
and the annulus chart name the same material there. -/
theorem collar_glued (i : Bool) (v : PortPlane d) (hv : ‖v‖≤S.w) {h : ℝ} (hh : |h|≤S.e) :
    ∃ (x : S.Handle) (y : RoundAnnulus.Source (d+2)), x.val 0=portParameter S.K S.q h i ∧
      (markedRing d).map y=attachmentChart d (v,h) ∧ S.handlePoint x=S.ringPoint (i,y) := by
  obtain ⟨x,hx,ht,eq⟩ := S.collar_point i v hv hh
  obtain ⟨y,z,_,hy,hz⟩ := S.material v h hv hh
  refine ⟨⟨x,hx⟩,y,ht,hy,S.handlePoint_eq_ringPoint.mpr ⟨?_,?_⟩⟩
  · change handleChart d (3/4) S.q x=placedMap d 1 S.K S.q i ((markedRing d).map y)
    rw [eq,hy]
  · exact ⟨z,(hz 0 le_rfl).trans hy.symm⟩

/-- The bridge: the two narrow annuli, and the handle of half the width
between the two attaching faces. -/
def window : Set S.Material :=
  S.handlePoint '' {x | x.val∈handleDomain d S.K S.q (S.w/2)} ∪
    S.ringPoint '' {p | (markedRing d).map p.2∈range (innerRing d).map}

/-- Physically the bridge is the handle between the two faces together
with the two placed narrow annuli. -/
theorem shapeMap_window : S.shapeMap '' S.window =
    handleChart d (3/4) S.q '' (handleDomain d S.K S.q (S.w/2) ∩ bridgeDomain d S.K S.q S.w S.e) ∪
      ⋃ i : Bool, placedMap d 1 S.K S.q i '' range (innerRing d).map := by
  ext y
  constructor
  · rintro ⟨_,(⟨x,hx,rfl⟩|⟨⟨i,z⟩,hz,rfl⟩),rfl⟩
    · exact Or.inl ⟨x.val,⟨hx,x.property⟩,rfl⟩
    · exact Or.inr (mem_iUnion.mpr ⟨i,_,hz,rfl⟩)
  · rintro (⟨x,⟨hx,hD⟩,rfl⟩|h)
    · exact ⟨S.handlePoint ⟨x,hD⟩,Or.inl ⟨⟨x,hD⟩,hx,rfl⟩,rfl⟩
    · obtain ⟨i,_,⟨u,rfl⟩,rfl⟩ := mem_iUnion.mp h
      obtain ⟨η,hη,hh⟩ := innerRing_buffer d
      obtain ⟨z,hz⟩ := hh u (mem_closedBall_self hη.le)
      exact ⟨S.ringPoint (i,z),Or.inr ⟨(i,z),⟨u,hz.symm⟩,rfl⟩,by
        change placedMap d 1 S.K S.q i ((markedRing d).map z)=_
        rw [hz]⟩

private theorem image_open_of_regular {f : Hairpin.Ambient d → Hairpin.Ambient d} (hf : ContDiff ℝ ∞ f)
    {U : Set (Hairpin.Ambient d)} (hU : IsOpen U)
    (hreg : ∀ x∈U, Function.Injective (fderiv ℝ f x)) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  let B := fderiv ℝ f x
  let e := (B.toLinearMap.linearEquivOfInjective (hreg x hx) rfl).toContinuousLinearEquiv
  have hdiff : HasStrictFDerivAt f (e : Hairpin.Ambient d →L[ℝ] Hairpin.Ambient d) x :=
    hf.contDiffAt.hasStrictFDerivAt (by simp)
  rw [←hdiff.map_nhds_eq_of_equiv]
  exact Filter.image_mem_map (hU.mem_nhds hx)

/-- A fixed metric collar of the narrow handle, between the two faces,
lies in the deep wide handle. -/
theorem exists_handle_buffer : ∃ η>0, ∀ x∈handleDomain d S.K S.q (S.w/2),
    closedBall (handleChart d (3/4) S.q x) η ⊆ handleChart d (3/4) S.q '' bridgeDomain d S.K S.q S.w S.e := by
  let f := handleChart d (3/4) S.q
  let U : Set (Hairpin.Ambient d) :=
    {x | x 0∈Ioo (portParameter S.K S.q (-S.e) true) (portParameter S.K S.q (-S.e) false) ∧
      ‖transverse d x‖<S.w}
  have h₀ : Continuous (fun x : Hairpin.Ambient d => x 0) := by fun_prop
  have ht : Continuous (fun x : Hairpin.Ambient d => ‖transverse d x‖) := by
    unfold transverse plane; fun_prop
  have hU : IsOpen U := (isOpen_Ioo.preimage h₀).inter (isOpen_lt ht continuous_const)
  have hUD : U⊆bridgeDomain d S.K S.q S.w S.e := fun x hx => ⟨⟨hx.1.1.le,hx.1.2.le⟩,hx.2.le⟩
  have hopen : IsOpen (f '' U) :=
    image_open_of_regular (handleChart_smooth (d:=d) (3/4) S.q) hU (fun x hx => S.regular x (hUD hx))
  have hK : IsCompact (f '' handleDomain d S.K S.q (S.w/2)) :=
    (slab_compact d _ _ _).image (handleChart_smooth (d:=d) (3/4) S.q).continuous
  have hsub : f '' handleDomain d S.K S.q (S.w/2)⊆f '' U := by
    apply image_mono
    intro x hx
    exact handleDomain_subset_interior S.bound S.q_pos S.depth_pos (by linarith [S.width_pos]) hx
  obtain ⟨η,hη,hthick⟩ := hK.exists_cthickening_subset_open hopen hsub
  refine ⟨η,hη,fun x hx y hy => ?_⟩
  exact image_mono hUD (hthick (mem_cthickening_of_dist_le y _ _ _ (mem_image_of_mem f hx) hy))

/-- A fixed metric collar of each narrow annulus lies in the broad annulus
with the same label. -/
theorem exists_ring_buffer : ∃ η>0, ∀ (i : Bool) (y : RoundAnnulus.Source (d+2)),
    (markedRing d).map y∈range (innerRing d).map →
      closedBall (S.ringMap (i,y)) η ⊆ range (fun z => S.ringMap (i,z)) := by
  obtain ⟨η,hη,hh⟩ := innerRing_buffer d
  refine ⟨η,hη,?_⟩
  rintro i y ⟨x,hx⟩ p hp
  let c := plane d (-1*(S.K+1)) (ordinate S.q i)
  have hd : dist (p-c) ((innerRing d).map x)≤η := by
    have h := mem_closedBall.mp hp
    rw [hx]
    simpa [ringMap,placedMap,c,dist_eq_norm,sub_sub] using h
  obtain ⟨z,hz⟩ := hh x (mem_closedBall.mpr hd)
  refine ⟨z,?_⟩
  change placedMap d 1 S.K S.q i ((markedRing d).map z)=p
  rw [hz]
  simp [placedMap,c]

/-- The whole fixed collar of the bridge, as continuous local sections of
the normalized physical map through every bridge point. -/
theorem exists_window_buffer : ∃ η : ℝ, ∃ hη : 0<η, ∀ b∈S.window,
    ∃ σ : C(closedBall (S.shapeMap b) η,S.Material), (∀ p, S.shapeMap (σ p)=p.val) ∧
      σ ⟨S.shapeMap b,mem_closedBall_self hη.le⟩=b := by
  obtain ⟨η₁,hη₁,hH⟩ := S.exists_handle_buffer
  obtain ⟨η₂,hη₂,hR⟩ := S.exists_ring_buffer
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,?_⟩
  rintro b (⟨x,hx,rfl⟩|⟨⟨i,y⟩,hy,rfl⟩)
  · let E := (S.continuous_handleMap.isClosedEmbedding S.handleMap_injective).isEmbedding.toHomeomorph
    have hin (p : closedBall (S.handleMap x) (min η₁ η₂)) : p.val∈range S.handleMap := by
      obtain ⟨z,hz,eq⟩ := hH x.val hx (closedBall_subset_closedBall (min_le_left _ _) p.property)
      exact ⟨⟨z,hz⟩,eq⟩
    let m : closedBall (S.handleMap x) (min η₁ η₂) → range S.handleMap := fun p => ⟨p.val,hin p⟩
    have hm : Continuous m := continuous_subtype_val.subtype_mk _
    refine ⟨⟨fun p => S.handlePoint (E.symm (m p)),S.continuous_handlePoint.comp (E.symm.continuous.comp hm)⟩,
      fun p => congrArg Subtype.val (E.apply_symm_apply (m p)),?_⟩
    change S.handlePoint (E.symm (m _))=S.handlePoint x
    congr 1
    exact E.symm_apply_eq.mpr (Subtype.ext rfl)
  · let g := fun z : RoundAnnulus.Source (d+2) => S.ringMap (i,z)
    have hg : Continuous g := S.continuous_ringMap.comp (continuous_const.prodMk continuous_id)
    have hgi : Function.Injective g := fun a c h => (Prod.ext_iff.mp (S.ringMap_injective h)).2
    let E := (hg.isClosedEmbedding hgi).isEmbedding.toHomeomorph
    have hin (p : closedBall (S.ringMap (i,y)) (min η₁ η₂)) : p.val∈range g :=
      hR i y hy (closedBall_subset_closedBall (min_le_right _ _) p.property)
    let m : closedBall (S.ringMap (i,y)) (min η₁ η₂) → range g := fun p => ⟨p.val,hin p⟩
    have hm : Continuous m := continuous_subtype_val.subtype_mk _
    refine ⟨⟨fun p => S.ringPoint (i,E.symm (m p)),S.continuous_ringPoint.comp
      (continuous_const.prodMk (E.symm.continuous.comp hm))⟩,
      fun p => congrArg Subtype.val (E.apply_symm_apply (m p)),?_⟩
    change S.ringPoint (i,E.symm (m _))=S.ringPoint (i,y)
    congr 2
    exact E.symm_apply_eq.mpr (Subtype.ext rfl)

end BridgeShape
end ExtendibilityPaper.SectionNine.HairpinJoin
