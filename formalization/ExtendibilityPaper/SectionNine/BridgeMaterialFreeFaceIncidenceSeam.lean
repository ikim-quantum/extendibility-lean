import ExtendibilityPaper.SectionNine.BridgeMaterialFreeFaceIncidence
import ExtendibilityPaper.Geometry.SmoothDiskOuterNeighborhood

/-! The relative interior of the attaching disk consists of interior points
of the source.

At a point `y` of the annular piece whose physical position lies in the
relative interior of the attaching disk on the inner sphere, a seam chart
is built on a compact set `K` containing `y`: `K` is the annular piece
together with the image under the handle of the cone
`{(1-t)ŵ : ŵ in the face, 0 ≤ t ≤ t₀}` over the face. On the annular piece
the chart is the physical position. On the cone it sends `(1-t)ŵ` to the
point at depth `t` below the sphere point `pos (tube ŵ)` along the normal
of the inner sphere. The two agree on the face, the chart is continuous and
injective on `K`, and its image contains a neighbourhood of the position of
`y`: outside the inner disk by the annular piece, inside by the normal
coordinates of the inner sphere. By `boundary_no_euclidean_nhds`, `y` is
not a boundary point.

Only continuity and injectivity of the handle are used. The physical
position of the handle away from the face does not enter. -/
noncomputable section
open Set Metric Topology Function Filter
open scoped Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.FreeFaceIncidence
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

section Rays
variable {d : ℕ} [NeZero d] (G : SmoothDiskEmbedding d) (ν : G.toImmersedRegion.UnitNormal)
  {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube G.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

/-- Below the sphere the normal ray is in the open disk. -/
theorem normalRay_mem_interior (q : RoundBall.Boundary d) {τ : ℝ} (neg : τ < 0) (hτ : |τ| < s) :
    G.normalRay (G.outwardNormal ν hs tube) q τ∈interior G.image := by
  have inImage := (G.outwardNormal_mem_image_iff ν hs tube q hτ).mpr neg.le
  have depth := G.toImmersedRegion.normalTube_infDist (G.outwardNormal ν hs tube)
    (G.outwardNormal_normalTube_injOn ν hs tube) q τ hτ
  change infDist (G.normalRay (G.outwardNormal ν hs tube) q τ) (range G.boundaryMap)=|τ| at depth
  by_contra notInt
  have front : G.normalRay (G.outwardNormal ν hs tube) q τ∈frontier G.image :=
    ⟨subset_closure inImage,notInt⟩
  rw [←G.boundaryMap_range_eq_frontier] at front
  rw [infDist_zero_of_mem front] at depth
  exact (abs_pos.mpr neg.ne).ne depth

/-- Normal coordinates of a point of the open disk near the sphere. -/
theorem exists_normalRay_of_interior {u σ₀ : Ambient d} (hu : u∈interior G.image)
    (hσ₀ : σ₀∈frontier G.image) {ε : ℝ} (near : dist u σ₀ < ε) (εs : ε ≤ s) :
    ∃ (q : RoundBall.Boundary d) (τ : ℝ), -ε < τ ∧ τ ≤ 0 ∧
      G.normalRay (G.outwardNormal ν hs tube) q τ=u ∧ dist (G.boundaryMap q) σ₀ < 2*ε := by
  rw [←G.boundaryMap_range_eq_frontier] at hσ₀
  have hz : u∈thickening s (range G.boundaryMap) :=
    mem_thickening_iff.mpr ⟨σ₀,hσ₀,by linarith⟩
  let e := G.outwardTubeProductHomeomorph ν hs tube
  let c := e.symm ⟨u,hz⟩
  have he : G.normalRay (G.outwardNormal ν hs tube) c.1 c.2.val=u :=
    congrArg Subtype.val (e.apply_symm_apply ⟨u,hz⟩)
  have ht : |c.2.val| < s := abs_lt.mpr c.2.property
  have le0 : c.2.val ≤ 0 := (G.outwardNormal_mem_image_iff ν hs tube c.1 ht).mp
    (by rw [he]; exact interior_subset hu)
  have depth := G.toImmersedRegion.normalTube_infDist (G.outwardNormal ν hs tube)
    (G.outwardNormal_normalTube_injOn ν hs tube) c.1 c.2.val ht
  change infDist (G.normalRay (G.outwardNormal ν hs tube) c.1 c.2.val)
    (range G.boundaryMap)=|c.2.val| at depth
  rw [he] at depth
  have small : |c.2.val| < ε := by
    rw [←depth]
    exact (infDist_le_dist_of_mem hσ₀).trans_lt near
  have foot := G.toImmersedRegion.normalTube_dist (G.outwardNormal ν hs tube) c.1 c.2.val
  change dist (G.normalRay (G.outwardNormal ν hs tube) c.1 c.2.val) (G.boundaryMap c.1)=
    |c.2.val| at foot
  rw [he] at foot
  refine ⟨c.1,c.2.val,by linarith [(abs_lt.mp small).1],le0,he,?_⟩
  have tri := dist_triangle (G.boundaryMap c.1) u σ₀
  rw [dist_comm (G.boundaryMap c.1) u,foot] at tri
  linarith

end Rays

variable {m : ℕ} [NeZero m] {M : Type*} [TopologicalSpace M]

instance : Nonempty (RoundBall.Source (m+1)) := ⟨⟨0,mem_closedBall_self zero_le_one⟩⟩
instance : Nonempty (RoundBall.Boundary (m+1)) := ⟨RoundBall.boundaryBasepoint (m+1)⟩

/-- The radial projection of the closed ball to its sphere. -/
def unitPt (w : RoundBall.Source (m+1)) : RoundBall.Source (m+1) :=
  ⟨‖w.val‖⁻¹ • w.val,by
    rw [mem_closedBall_zero_iff,norm_smul,norm_inv,norm_norm]
    by_cases h : ‖w.val‖=0
    · rw [h]
      simp
    · rw [inv_mul_cancel₀ h]⟩

theorem unitPt_of_norm_one {w : RoundBall.Source (m+1)} (h : ‖w.val‖=1) : unitPt w=w := by
  apply Subtype.ext
  change ‖w.val‖⁻¹ • w.val=w.val
  rw [h,inv_one,one_smul]

variable (T : ThreePieceSource m M) (i : Bool)

theorem norm_of_tube_mem {w : RoundBall.Source (m+1)} (h : T.tube w∈T.ann i) : ‖w.val‖=1 := by
  obtain ⟨x,rfl⟩ := (T.meet i w).mp h
  exact mem_sphere_zero_iff_norm.mp (T.face i x).property

theorem pos_tube_mem_frontier {w : RoundBall.Source (m+1)} (h : T.tube w∈T.ann i) :
    T.pos (T.tube w)∈frontier (T.inner i).image := by
  obtain ⟨x,rfl⟩ := (T.meet i w).mp h
  exact T.attached i x

variable (ν : (T.inner i).toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tubeG : InjOn (WorkingCollar.normalTube (T.inner i).toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

/-- The seam chart on the handle, in the parameter of the handle. -/
def seamInner (w : RoundBall.Source (m+1)) : Ambient (m+1) :=
  T.pos (T.tube (unitPt w))+(‖w.val‖-1) • ((T.inner i).outwardNormal ν hs tubeG).map
    (invFunOn (T.inner i).boundaryMap univ (T.pos (T.tube (unitPt w))))

open Classical in
/-- The seam chart. -/
def seamMap (x : M) : Ambient (m+1) :=
  if x∈range T.tube then seamInner T i ν hs tubeG (invFunOn T.tube univ x) else T.pos x

/-- The cone over the face in the parameter ball of the handle. -/
def seamCone (t₀ : ℝ) : Set (RoundBall.Source (m+1)) :=
  {w | 1-t₀ ≤ ‖w.val‖ ∧ T.tube (unitPt w)∈T.ann i}

theorem seamInner_of_face {w : RoundBall.Source (m+1)} (h : T.tube w∈T.ann i) :
    seamInner T i ν hs tubeG w=T.pos (T.tube w) := by
  have one := norm_of_tube_mem T i h
  simp only [seamInner]
  rw [unitPt_of_norm_one one,one,sub_self,zero_smul,add_zero]

theorem seamMap_tube (w : RoundBall.Source (m+1)) :
    seamMap T i ν hs tubeG (T.tube w)=seamInner T i ν hs tubeG w := by
  simp only [seamMap]
  rw [if_pos (mem_range_self w),T.injective_tube.injOn.leftInvOn_invFunOn (mem_univ w)]

theorem seamMap_ann {x : M} (hx : x∈T.ann i) : seamMap T i ν hs tubeG x=T.pos x := by
  by_cases h : x∈range T.tube
  · obtain ⟨w,rfl⟩ := h
    rw [seamMap_tube,seamInner_of_face T i ν hs tubeG hx]
  · simp only [seamMap]
    rw [if_neg h]

theorem seamInner_ray {t₀ : ℝ} {w : RoundBall.Source (m+1)} (hw : w∈seamCone T i t₀) :
    ∃ q : RoundBall.Boundary (m+1), (T.inner i).boundaryMap q=T.pos (T.tube (unitPt w)) ∧
      seamInner T i ν hs tubeG w=
        (T.inner i).normalRay ((T.inner i).outwardNormal ν hs tubeG) q (‖w.val‖-1) := by
  have front := pos_tube_mem_frontier T i hw.2
  rw [←(T.inner i).boundaryMap_range_eq_frontier] at front
  obtain ⟨q,hq⟩ := front
  refine ⟨q,hq,?_⟩
  simp only [seamInner]
  rw [←hq,(T.inner i).boundaryMap_injective.injOn.leftInvOn_invFunOn (mem_univ q)]
  rfl

theorem cone_scale {t₀ : ℝ} (ht₀1 : t₀ < 1) {w : RoundBall.Source (m+1)}
    (hw : w∈seamCone T i t₀) : w.val=‖w.val‖ • (unitPt w).val := by
  have pos : ‖w.val‖ ≠ 0 := by
    have := hw.1
    intro zero
    rw [zero] at this
    linarith
  change w.val=‖w.val‖ • (‖w.val‖⁻¹ • w.val)
  rw [smul_smul,mul_inv_cancel₀ pos,one_smul]

include tubeG in
theorem seam_cone_inj {t₀ : ℝ} (ht₀s : t₀ < s) (ht₀1 : t₀ < 1)
    {w w' : RoundBall.Source (m+1)} (hw : w∈seamCone T i t₀) (hw' : w'∈seamCone T i t₀)
    (eq : seamInner T i ν hs tubeG w=seamInner T i ν hs tubeG w') : w=w' := by
  obtain ⟨q,hq,ray⟩ := seamInner_ray T i ν hs tubeG hw
  obtain ⟨q',hq',ray'⟩ := seamInner_ray T i ν hs tubeG hw'
  rw [ray,ray'] at eq
  have le := mem_closedBall_zero_iff.mp w.property
  have le' := mem_closedBall_zero_iff.mp w'.property
  have inj := (T.inner i).outwardNormal_normalTube_injOn ν hs tubeG
    (x₁:=(q,‖w.val‖-1)) (x₂:=(q',‖w'.val‖-1))
    ⟨mem_univ _,by linarith [hw.1],by linarith⟩ ⟨mem_univ _,by linarith [hw'.1],by linarith⟩ eq
  have qq : q=q' := (Prod.ext_iff.mp inj).1
  have nn : ‖w.val‖=‖w'.val‖ := by
    have := (Prod.ext_iff.mp inj).2
    simp only at this
    linarith
  have same : T.pos (T.tube (unitPt w))=T.pos (T.tube (unitPt w')) := by rw [←hq,←hq',qq]
  have units : unitPt w=unitPt w' := T.injective_tube (T.injOn_ann i hw.2 hw'.2 same)
  apply Subtype.ext
  rw [cone_scale T i ht₀1 hw,cone_scale T i ht₀1 hw',nn,units]

include tubeG in
theorem seam_mixed {t₀ : ℝ} (ht₀s : t₀ < s) {x : M} (hx : x∈T.ann i)
    {w : RoundBall.Source (m+1)} (hw : w∈seamCone T i t₀)
    (eq : T.pos x=seamInner T i ν hs tubeG w) : x=T.tube w := by
  obtain ⟨q,hq,ray⟩ := seamInner_ray T i ν hs tubeG hw
  have le := mem_closedBall_zero_iff.mp w.property
  have one : ‖w.val‖=1 := by
    by_contra ne
    have neg : ‖w.val‖-1 < 0 := by
      have := lt_of_le_of_ne le ne
      linarith
    have inInt := normalRay_mem_interior (T.inner i) ν hs tubeG q neg
      (by rw [abs_of_neg neg]; linarith [hw.1])
    rw [←ray,←eq] at inInt
    have shell : T.pos x∈(T.outer i).image \ interior (T.inner i).image := by
      rw [←T.shell i]
      exact mem_image_of_mem _ hx
    exact shell.2 inInt
  have self : unitPt w=w := unitPt_of_norm_one one
  have face : T.tube w∈T.ann i := by
    have := hw.2
    rwa [self] at this
  rw [seamInner_of_face T i ν hs tubeG face] at eq
  exact T.injOn_ann i hx face eq

include tubeG in
theorem seamMap_injOn {t₀ : ℝ} (ht₀s : t₀ < s) (ht₀1 : t₀ < 1) :
    InjOn (seamMap T i ν hs tubeG) (T.ann i ∪ T.tube '' seamCone T i t₀) := by
  rintro x (hx|⟨w,hw,rfl⟩) x' (hx'|⟨w',hw',rfl⟩) eq
  · rw [seamMap_ann T i ν hs tubeG hx,seamMap_ann T i ν hs tubeG hx'] at eq
    exact T.injOn_ann i hx hx' eq
  · rw [seamMap_ann T i ν hs tubeG hx,seamMap_tube] at eq
    exact seam_mixed T i ν hs tubeG ht₀s hx hw' eq
  · rw [seamMap_ann T i ν hs tubeG hx',seamMap_tube] at eq
    exact (seam_mixed T i ν hs tubeG ht₀s hx' hw eq.symm).symm
  · rw [seamMap_tube,seamMap_tube] at eq
    rw [seam_cone_inj T i ν hs tubeG ht₀s ht₀1 hw hw' eq]

theorem continuousOn_unitPt {t₀ : ℝ} (ht₀1 : t₀ < 1) :
    ContinuousOn (unitPt (m:=m)) {w | 1-t₀ ≤ ‖w.val‖} := by
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  have cn : ContinuousOn (fun w : RoundBall.Source (m+1) => ‖w.val‖⁻¹)
      {w | 1-t₀ ≤ ‖w.val‖} := by
    apply ContinuousOn.inv₀ continuous_subtype_val.norm.continuousOn
    intro w hw zero
    have : 1-t₀ ≤ ‖w.val‖ := hw
    rw [zero] at this
    linarith
  exact cn.smul continuous_subtype_val.continuousOn

variable [T2Space M]

theorem isCompact_seamCone {t₀ : ℝ} (ht₀1 : t₀ < 1) : IsCompact (seamCone T i t₀) := by
  haveI : CompactSpace (RoundBall.Source (m+1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have closed0 : IsClosed {w : RoundBall.Source (m+1) | 1-t₀ ≤ ‖w.val‖} :=
    isClosed_le continuous_const continuous_subtype_val.norm
  have cf : ContinuousOn (fun w : RoundBall.Source (m+1) => T.tube (unitPt w))
      {w | 1-t₀ ≤ ‖w.val‖} := T.continuous_tube.comp_continuousOn (continuousOn_unitPt ht₀1)
  exact (cf.preimage_isClosed_of_isClosed closed0 (T.isCompact_ann i).isClosed).isCompact

theorem continuousOn_seamMap {t₀ : ℝ} (ht₀1 : t₀ < 1) :
    ContinuousOn (seamMap T i ν hs tubeG) (T.ann i ∪ T.tube '' seamCone T i t₀) := by
  haveI : CompactSpace (RoundBall.Source (m+1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have compCone := isCompact_seamCone T i ht₀1
  apply ContinuousOn.union_of_isClosed _ _ (T.isCompact_ann i).isClosed
    (compCone.image T.continuous_tube).isClosed
  · exact T.continuous_pos.continuousOn.congr (fun x hx => seamMap_ann T i ν hs tubeG hx)
  · have cunit : ContinuousOn (unitPt (m:=m)) (seamCone T i t₀) :=
      (continuousOn_unitPt ht₀1).mono (fun w hw => hw.1)
    have cbase : ContinuousOn (fun w : RoundBall.Source (m+1) => T.pos (T.tube (unitPt w)))
        (seamCone T i t₀) := (T.continuous_pos.comp T.continuous_tube).comp_continuousOn cunit
    have cGinv : ContinuousOn (invFunOn (T.inner i).boundaryMap univ)
        (frontier (T.inner i).image) := by
      have := continuousOn_invFunOn isCompact_univ
        (T.inner i).boundaryMap.contMDiff.continuous.continuousOn
        (T.inner i).boundaryMap_injective.injOn
      rwa [image_univ,(T.inner i).boundaryMap_range_eq_frontier] at this
    have cnormal : ContinuousOn (fun w : RoundBall.Source (m+1) =>
        ((T.inner i).outwardNormal ν hs tubeG).map
          (invFunOn (T.inner i).boundaryMap univ (T.pos (T.tube (unitPt w)))))
        (seamCone T i t₀) :=
      ((T.inner i).outwardNormal ν hs tubeG).map.contMDiff.continuous.comp_continuousOn
        (cGinv.comp cbase (fun w hw => pos_tube_mem_frontier T i hw.2))
    have cinner : ContinuousOn (seamInner T i ν hs tubeG) (seamCone T i t₀) :=
      cbase.add ((continuous_subtype_val.norm.sub continuous_const).continuousOn.smul cnormal)
    have ctinv : ContinuousOn (invFunOn T.tube univ) (range T.tube) := by
      have := continuousOn_invFunOn isCompact_univ T.continuous_tube.continuousOn
        T.injective_tube.injOn
      rwa [image_univ] at this
    have comp : ContinuousOn (fun x => seamInner T i ν hs tubeG (invFunOn T.tube univ x))
        (T.tube '' seamCone T i t₀) := by
      apply cinner.comp (ctinv.mono (image_subset_range _ _))
      rintro _ ⟨w,hw,rfl⟩
      change invFunOn T.tube univ (T.tube w)∈seamCone T i t₀
      rw [T.injective_tube.injOn.leftInvOn_invFunOn (mem_univ w)]
      exact hw
    apply comp.congr
    rintro _ ⟨w,-,rfl⟩
    simp only [seamMap]
    rw [if_pos (mem_range_self w)]

variable [ChartedSpace (EuclideanHalfSpace (m+1)) M]

include hs tubeG in
/-- **The relative interior of the attaching disk is interior to the
source.** -/
theorem notMem_boundary_of_faceInterior {y : M} (hy : y∈T.ann i)
    (hint : T.pos y∈faceInterior T i) : y∉(𝓡∂ (m+1)).boundary M := by
  intro hB
  obtain ⟨hS,O,openO,σO,subD⟩ := hint
  obtain ⟨t₀,ht₀,ht₀s,ht₀1⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < s ∧ t₀ < 1 :=
    ⟨min s 1/2,by have := lt_min hs one_pos; linarith,
      by have := lt_min hs one_pos; linarith [min_le_left s 1],
      by have := lt_min hs one_pos; linarith [min_le_right s 1]⟩
  have compK : IsCompact (T.ann i ∪ T.tube '' seamCone T i t₀) :=
    (T.isCompact_ann i).union ((isCompact_seamCone T i ht₀1).image T.continuous_tube)
  refine boundary_no_euclidean_nhds hB compK (Or.inl hy)
    (continuousOn_seamMap T i ν hs tubeG ht₀1) (seamMap_injOn T i ν hs tubeG ht₀s ht₀1) ?_
  rw [seamMap_ann T i ν hs tubeG hy]
  have inOuter : T.pos y∈interior (T.outer i).image :=
    T.nested i ((T.inner i).isClosed_image.frontier_subset hS)
  obtain ⟨r,hr,ball_sub⟩ := Metric.isOpen_iff.mp (openO.inter isOpen_interior) (T.pos y)
    ⟨σO,inOuter⟩
  obtain ⟨ε,hε,εr,εt⟩ : ∃ ε : ℝ, 0 < ε ∧ 2*ε ≤ r ∧ ε ≤ t₀ :=
    ⟨min (r/2) t₀,lt_min (by positivity) ht₀,by linarith [min_le_left (r/2) t₀],min_le_right _ _⟩
  refine mem_of_superset (ball_mem_nhds (T.pos y) hε) ?_
  intro u hu
  have du : dist u (T.pos y) < ε := hu
  by_cases inInt : u∈interior (T.inner i).image
  swap
  · have inO : u∈(T.outer i).image :=
      interior_subset (ball_sub (mem_ball.mpr (by linarith))).2
    have shell : u∈T.pos '' T.ann i := by
      rw [T.shell i]
      exact ⟨inO,inInt⟩
    obtain ⟨x',hx',rfl⟩ := shell
    exact ⟨x',Or.inl hx',seamMap_ann T i ν hs tubeG hx'⟩
  obtain ⟨q,τ,τlow,τle,ray,nearq⟩ := exists_normalRay_of_interior (T.inner i) ν hs tubeG inInt hS
    du (by linarith)
  have onSphere : (T.inner i).boundaryMap q∈frontier (T.inner i).image := by
    rw [←(T.inner i).boundaryMap_range_eq_frontier]
    exact mem_range_self q
  have inD : (T.inner i).boundaryMap q∈faceDisk T i :=
    subD ⟨(ball_sub (mem_ball.mpr (by linarith))).1,onSphere⟩
  obtain ⟨x'',⟨annx,⟨z,rfl⟩⟩,eq⟩ := inD
  have one := norm_of_tube_mem T i annx
  have scale : 0 < 1+τ := by linarith
  let w : RoundBall.Source (m+1) := ⟨(1+τ) • z.val,by
    rw [mem_closedBall_zero_iff,norm_smul,one,mul_one,Real.norm_of_nonneg scale.le]
    linarith⟩
  have normw : ‖w.val‖=1+τ := by
    change ‖(1+τ) • z.val‖=1+τ
    rw [norm_smul,one,mul_one,Real.norm_of_nonneg scale.le]
  have unitw : unitPt w=z := by
    apply Subtype.ext
    change ‖w.val‖⁻¹ • ((1+τ) • z.val)=z.val
    rw [normw,smul_smul,inv_mul_cancel₀ scale.ne',one_smul]
  have wcone : w∈seamCone T i t₀ := ⟨by rw [normw]; linarith,by rw [unitw]; exact annx⟩
  have value : seamInner T i ν hs tubeG w=u := by
    simp only [seamInner]
    rw [unitw,eq,normw,(T.inner i).boundaryMap_injective.injOn.leftInvOn_invFunOn (mem_univ q),
      ←ray,show 1+τ-1=τ by ring]
    rfl
  exact ⟨T.tube w,Or.inr ⟨w,wcone,rfl⟩,by rw [seamMap_tube,value]⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.FreeFaceIncidence
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.FreeFaceIncidence.notMem_boundary_of_faceInterior
