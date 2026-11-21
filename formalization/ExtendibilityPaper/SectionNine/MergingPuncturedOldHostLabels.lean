import ExtendibilityPaper.SectionNine.MergingPuncturedOldHost
import ExtendibilityPaper.SectionNine.MergingPhysicalOuterLabels
import ExtendibilityPaper.SectionNine.BridgeFrameEndNormalMatch
import ExtendibilityPaper.SectionNine.BridgeSpineFaceSide

/-! # The three labeled boundary spheres of the old host

The intrinsic boundary of the old host consists of three spheres: the two
boundary spheres of the physical disks, labeled by the sphere parameter of
`(O j).boundaryMap`, and the outer sphere of the ball, labeled by the round
parametrization. The three labels are smooth open embeddings with pairwise
disjoint ranges which cover the boundary.

For every unit normal of the host that has an inward normal collar, the
normal at a hole label is minus the outward normal of the disk, and at the
outer label it is the radial unit vector. Hence the inward collar of the host
over `∂(O j)` is the outer half of the normal tube of `O j`, and over the outer
sphere it is the round shell. No particular tameness witness is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology Function Filter
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost
open ExtendibilityPaper.Geometry MaterialCollar ImmersedHalfSpaceAtlas ReverseActualArmSource
  ImmersedRegion

variable {d : ℕ} [NeZero d]

/-- The counterpart of `BridgeFrame.matched_outer_normal` for a region lying
outside a filling: if the inward rays from a labeled face avoid the open
filling, the normal is minus the outward normal of the filling. -/
theorem matched_inner_normal {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
    {f : ImmersedRegion d M N} (F : SmoothDiskEmbedding d) (j : RoundBall.Boundary d → N)
    (jo : IsOpen (range j)) (face : range (f.boundaryMap ∘ j)=frontier F.image)
    (v : f.UnitNormal)
    (inward : ∀ n, ∀ᶠ s in 𝓝[>] (0:ℝ), f.boundaryMap (j n)-s • v.map (j n) ∉ interior F.image)
    (nF : F.toImmersedRegion.UnitNormal) {R : ℝ} (hR : 0 < R)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion nF) (univ ×ˢ Ioo (-R) R))
    (x n : RoundBall.Boundary d) (hx : F.boundaryMap x=f.boundaryMap (j n)) :
    v.map (j n)= -(F.outwardNormal nF hR tube).map x := by
  let n' := F.outwardNormal nF hR tube
  let b := R/2
  have bp : 0 < b := half_pos hR
  have small : |b| < R := (abs_of_pos bp).trans_lt (half_lt_self hR)
  let z := F.normalRay n' x b
  have minF := F.toImmersedRegion.normalTube_isNearest n'
    (F.outwardNormal_normalTube_injOn _ _ _) x b small
  have localMin : IsLocalMin (fun k => dist z (f.boundaryMap k)) (j n) := by
    filter_upwards [jo.mem_nhds (mem_range_self n)] with k hk
    obtain ⟨n₁,rfl⟩ := hk
    have mem : f.boundaryMap (j n₁) ∈ range F.boundaryMap := by
      rw [F.boundaryMap_range_eq_frontier,←face]
      exact mem_range_self n₁
    obtain ⟨x₁,eq⟩ := mem
    change dist z (f.boundaryMap (j n)) ≤ dist z (f.boundaryMap (j n₁))
    rw [←hx,←eq]
    exact minF x₁
  obtain ⟨t,hit,len⟩ := f.normal_direction_of_isLocalMin_dist v z (j n) localMin
  have distEq : dist z (f.boundaryMap (j n))=b :=
    hx ▸ (F.toImmersedRegion.normalTube_dist n' x b).trans (abs_of_pos bp)
  have scaled : b • n'.map x=t • v.map (j n) := by
    change F.boundaryMap x+b • n'.map x=_ at hit
    rw [hx] at hit
    exact add_left_cancel hit
  rcases abs_choice t with sgn|sgn
  · rw [sgn,distEq] at len
    rw [len] at scaled
    have same : n'.map x=v.map (j n) := smul_right_injective (Ambient d) bp.ne' scaled
    have ev : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ s < R := by
      filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),
        (gt_mem_nhds hR).filter_mono nhdsWithin_le_nhds] with s lo hi
      exact ⟨lo,hi⟩
    obtain ⟨s,hs,hpos,hsmall⟩ := ((inward n).and ev).exists
    have mem : F.normalRay n' x (-s) ∈ interior F.image :=
      (F.outwardNormal_mem_interior_iff nF hR tube x
        (by rw [abs_neg,abs_of_pos hpos]; exact hsmall)).mpr (neg_lt_zero.mpr hpos)
    exfalso
    apply hs
    change F.boundaryMap x+(-s) • n'.map x ∈ interior F.image at mem
    rw [hx,same,neg_smul,←sub_eq_add_neg] at mem
    exact mem
  · rw [sgn,distEq] at len
    have neg : t= -b := by linarith
    rw [neg,neg_smul,←smul_neg] at scaled
    have flip : n'.map x= -v.map (j n) := smul_right_injective (Ambient d) bp.ne' scaled
    change v.map (j n)= -n'.map x
    rw [flip,neg_neg]

omit [NeZero d] in
/-- The outward normal of a round ball is radial. -/
theorem closedBall_isOutwardNormal (c : Ambient d) {L : ℝ} (hL : 0 < L) {w : Ambient d}
    (hw : ‖w‖=1) : IsOutwardNormal (closedBall c L) (c+L • w) w := by
  refine ⟨hw,fun z => ‖z-c‖^2-L^2,2*L,by positivity,?_,?_,Eventually.of_forall fun z => ?_⟩
  · have h1 : HasFDerivAt (fun z : Ambient d => z-c) (ContinuousLinearMap.id ℝ (Ambient d))
        (c+L • w) := (hasFDerivAt_id _).sub_const c
    have h2 := (hasStrictFDerivAt_norm_sq (c+L • w-c)).hasFDerivAt
    have h3 := (h2.comp (c+L • w) h1).sub_const (L^2)
    refine h3.congr_fderiv ?_
    ext y
    simp only [add_sub_cancel_left,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      smul_apply,innerSL_apply_apply,real_inner_smul_left,smul_eq_mul,nsmul_eq_mul]
    push_cast
    ring
  · change ‖c+L • w-c‖^2-L^2=0
    rw [add_sub_cancel_left,norm_smul,hw,mul_one,Real.norm_of_nonneg hL.le,sub_self]
  · rw [mem_closedBall,dist_eq_norm,sub_nonpos]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hL.le two_ne_zero).symm

theorem round_boundaryMap_apply (c : Ambient d) {L : ℝ} (hL : 0 < L) (x : RoundBall.Boundary d) :
    (SmoothDiskEmbedding.round c L hL).boundaryMap x=c+L • (x : Ambient d) := rfl

theorem round_boundaryMap_mem_sphere (c : Ambient d) {L : ℝ} (hL : 0 < L)
    (x : RoundBall.Boundary d) : (SmoothDiskEmbedding.round c L hL).boundaryMap x ∈ sphere c L := by
  have h : (SmoothDiskEmbedding.round c L hL).boundaryMap x ∈
      frontier (SmoothDiskEmbedding.round c L hL).image :=
    (SmoothDiskEmbedding.round c L hL).boundaryMap_range_eq_frontier ▸ mem_range_self x
  rwa [SmoothDiskEmbedding.round_image,frontier_closedBall c hL.ne'] at h

theorem boundaryMap_mem_frontier (D : SmoothDiskEmbedding d) (x : RoundBall.Boundary d) :
    D.boundaryMap x ∈ frontier D.image := D.boundaryMap_range_eq_frontier ▸ mem_range_self x

/-- A smooth sphere on the frontier of an embedded region with a half-space
atlas is a smooth open embedding into the intrinsic boundary. -/
theorem sphereLabel_isOpenEmbedding {S : Set (Ambient d)}
    (A : AtlasData (Subtype.val : ↥S → Ambient d)) (D : SmoothDiskEmbedding d)
    (mem : ∀ x, D.boundaryMap x ∈ S)
    (bd : ∀ x, (⟨D.boundaryMap x,mem x⟩ : ↥S) ∈ A.boundarySet) :
    letI := A.boundaryChartedSpace
    IsOpenEmbedding (fun x => (⟨⟨D.boundaryMap x,mem x⟩,bd x⟩ : A.Boundary)) ∧
      ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (fun x => (⟨⟨D.boundaryMap x,mem x⟩,bd x⟩ : A.Boundary)) := by
  letI := A.boundaryChartedSpace
  let label (x : RoundBall.Boundary d) : A.Boundary := ⟨⟨D.boundaryMap x,mem x⟩,bd x⟩
  have cont : Continuous label :=
    (D.boundaryMap.contMDiff.continuous.subtype_mk _).subtype_mk _
  have sm : ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ label :=
    A.boundaryAtlasData.contMDiff_of_physical cont D.boundaryMap.contMDiff
  have inj : Injective label := fun _ _ h =>
    D.boundaryMap_injective (congrArg (fun p : A.Boundary => p.val.val) h)
  have reg (x : RoundBall.Boundary d) : Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) label x) := by
    let f (p : A.Boundary) : Ambient d := p.val.val
    have deriv := mfderiv_comp x
      (A.contMDiff_boundary_physical.mdifferentiableAt (x:=label x) (by simp))
      (sm.mdifferentiableAt (x:=x) (by simp))
    intro u v eq
    apply D.toImmersedRegion.boundaryDerivative_injective x
    change mfderiv (𝓡 (d-1)) (𝓡 d) (f ∘ label) x u=mfderiv (𝓡 (d-1)) (𝓡 d) (f ∘ label) x v
    rw [deriv]
    exact congrArg (mfderiv (𝓡 (d-1)) (𝓡 d) f (label x)) eq
  exact ⟨⟨(cont.isClosedEmbedding inj).isEmbedding,
    (BridgeFrame.regular_boundary_map_isOpen sm reg).isOpen_range⟩,sm⟩

variable {O : Bool → SmoothDiskEmbedding d} {c : Ambient d} {L R δ : ℝ}

/-- The label of the boundary sphere of the disk `O j` in the intrinsic
boundary of the host, with the sphere parameter of `(O j).boundaryMap`. -/
def holeLabel (P : Placement O c L R δ)
    (A : AtlasData (Subtype.val : ↥(oldHost O c L) → Ambient d))
    (edge : A.boundarySet={p | p.val ∈ frontier (oldHost O c L)}) (j : Bool)
    (x : RoundBall.Boundary d) : A.Boundary :=
  ⟨⟨(O j).boundaryMap x,P.frontier_disk_subset j (boundaryMap_mem_frontier (O j) x)⟩,
    (Set.ext_iff.mp edge _).mpr (P.frontier_eq ▸
      Or.inr (mem_iUnion.mpr ⟨j,boundaryMap_mem_frontier (O j) x⟩))⟩

/-- The label of the outer sphere, with the round parametrization. -/
def outerLabel (P : Placement O c L R δ)
    (A : AtlasData (Subtype.val : ↥(oldHost O c L) → Ambient d))
    (edge : A.boundarySet={p | p.val ∈ frontier (oldHost O c L)})
    (x : RoundBall.Boundary d) : A.Boundary :=
  ⟨⟨(SmoothDiskEmbedding.round c L P.radius_pos).boundaryMap x,
      P.sphere_subset (round_boundaryMap_mem_sphere c P.radius_pos x)⟩,
    (Set.ext_iff.mp edge _).mpr (P.frontier_eq ▸
      Or.inl (round_boundaryMap_mem_sphere c P.radius_pos x))⟩

section
variable (P : Placement O c L R δ) (A : AtlasData (Subtype.val : ↥(oldHost O c L) → Ambient d))
  (edge : A.boundarySet={p | p.val ∈ frontier (oldHost O c L)})

@[simp] theorem holeLabel_val (j : Bool) (x : RoundBall.Boundary d) :
    (holeLabel P A edge j x).val.val=(O j).boundaryMap x := rfl

@[simp] theorem outerLabel_val (x : RoundBall.Boundary d) :
    (outerLabel P A edge x).val.val=c+L • (x : Ambient d) := rfl

/-- Each hole label is a smooth open embedding of the sphere. -/
theorem holeLabel_isOpenEmbedding (j : Bool) :
    letI := A.boundaryChartedSpace
    IsOpenEmbedding (holeLabel P A edge j) ∧
      ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (holeLabel P A edge j) :=
  sphereLabel_isOpenEmbedding A (O j) _ _

/-- The outer label is a smooth open embedding of the sphere. -/
theorem outerLabel_isOpenEmbedding :
    letI := A.boundaryChartedSpace
    IsOpenEmbedding (outerLabel P A edge) ∧
      ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (outerLabel P A edge) :=
  sphereLabel_isOpenEmbedding A (SmoothDiskEmbedding.round c L P.radius_pos) _ _

theorem range_holeLabel (j : Bool) :
    range (holeLabel P A edge j)={p : A.Boundary | p.val.val ∈ frontier (O j).image} := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    exact boundaryMap_mem_frontier (O j) x
  · intro hp
    have hp' : p.val.val ∈ frontier (O j).image := hp
    rw [←(O j).boundaryMap_range_eq_frontier] at hp'
    obtain ⟨x,hx⟩ := hp'
    exact ⟨x,Subtype.ext (Subtype.ext hx)⟩

theorem range_outerLabel :
    range (outerLabel P A edge)={p : A.Boundary | p.val.val ∈ sphere c L} := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    exact round_boundaryMap_mem_sphere c P.radius_pos x
  · intro hp
    have hp' : p.val.val ∈ frontier (SmoothDiskEmbedding.round c L P.radius_pos).image := by
      rw [SmoothDiskEmbedding.round_image,frontier_closedBall c P.radius_pos.ne']
      exact hp
    rw [←(SmoothDiskEmbedding.round c L P.radius_pos).boundaryMap_range_eq_frontier] at hp'
    obtain ⟨x,hx⟩ := hp'
    exact ⟨x,Subtype.ext (Subtype.ext hx)⟩

/-- The two hole labels have disjoint ranges. -/
theorem disjoint_holeLabel :
    Disjoint (range (holeLabel P A edge false)) (range (holeLabel P A edge true)) := by
  rw [range_holeLabel,range_holeLabel]
  exact disjoint_left.mpr fun p hf ht =>
    P.disjoint_images ((O false).isClosed_image.frontier_subset hf)
      ((O true).isClosed_image.frontier_subset ht)

/-- The outer sphere is not glued: its label misses both hole labels. -/
theorem disjoint_outerLabel (j : Bool) :
    Disjoint (range (outerLabel P A edge)) (range (holeLabel P A edge j)) := by
  rw [range_outerLabel,range_holeLabel]
  exact disjoint_left.mpr fun p hs hj =>
    P.sphere_notMem j hs ((O j).isClosed_image.frontier_subset hj)

/-- The three labeled spheres are the whole intrinsic boundary. -/
theorem range_labels_cover (p : A.Boundary) :
    p ∈ range (outerLabel P A edge) ∨ ∃ j, p ∈ range (holeLabel P A edge j) := by
  have fr : p.val.val ∈ frontier (oldHost O c L) := (Set.ext_iff.mp edge p.val).mp p.property
  rw [P.frontier_eq] at fr
  rcases fr with h|h
  · exact Or.inl ((range_outerLabel P A edge).symm ▸ h)
  · obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact Or.inr ⟨j,(range_holeLabel P A edge j).symm ▸ hj⟩

/-- **The host normal on a hole.** For every unit normal of the host with an
inward collar, the normal at the label of `∂(O j)` is minus the outward
normal of the disk at the same sphere parameter. -/
theorem normal_holeLabel :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ {τ : ℝ} {n' : A.immersedRegion.UnitNormal} (_ : A.immersedRegion.InnerNormalCollar n' τ)
      (_ : 0 < τ) (j : Bool) (ν : (O j).toImmersedRegion.UnitNormal) {r : ℝ} (hr : 0 < r)
      (tube : InjOn (WorkingCollar.normalTube (O j).toImmersedRegion ν) (univ ×ˢ Ioo (-r) r))
      (x : RoundBall.Boundary d),
      n'.map (holeLabel P A edge j x)= -((O j).outwardNormal ν hr tube).map x := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  intro τ n' v hτ j ν r hr tube x
  have face : range (A.immersedRegion.boundaryMap ∘ holeLabel P A edge j)=frontier (O j).image :=
    (O j).boundaryMap_range_eq_frontier
  have inward (y : RoundBall.Boundary d) : ∀ᶠ s in 𝓝[>] (0:ℝ),
      A.immersedRegion.boundaryMap (holeLabel P A edge j y)-s • n'.map (holeLabel P A edge j y) ∉
        interior (O j).image :=
    BridgeSpine.inward_ray_of_material_side v hτ (holeLabel P A edge j y)
      (D:=(interior (O j).image)ᶜ)
      (Eventually.of_forall fun p hi => p.property.2 (mem_iUnion.mpr ⟨j,hi⟩))
  exact matched_inner_normal (O j) (holeLabel P A edge j)
    (holeLabel_isOpenEmbedding P A edge j).1.isOpen_range face n' inward ν hr tube x x rfl

/-- **The host normal on the outer sphere** is the radial unit vector. -/
theorem normal_outerLabel :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ {τ : ℝ} {n' : A.immersedRegion.UnitNormal} (_ : A.immersedRegion.InnerNormalCollar n' τ)
      (_ : 0 < τ) (x : RoundBall.Boundary d), n'.map (outerLabel P A edge x)=(x : Ambient d) := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  intro τ n' v hτ x
  have hL := P.radius_pos
  obtain ⟨_,ν,curv,tube⟩ := round_isTameBoundary c hL
  have face : range (A.immersedRegion.boundaryMap ∘ outerLabel P A edge)=
      frontier (SmoothDiskEmbedding.round c L hL).image :=
    (SmoothDiskEmbedding.round c L hL).boundaryMap_range_eq_frontier
  have inward (y : RoundBall.Boundary d) : ∀ᶠ s in 𝓝[>] (0:ℝ),
      A.immersedRegion.boundaryMap (outerLabel P A edge y)-s • n'.map (outerLabel P A edge y) ∈
        (SmoothDiskEmbedding.round c L hL).image :=
    BridgeSpine.inward_ray_of_material_side v hτ (outerLabel P A edge y)
      (Eventually.of_forall fun p => by
        rw [SmoothDiskEmbedding.round_image]
        exact p.property.1)
  have same := BridgeFrame.matched_outer_normal (SmoothDiskEmbedding.round c L hL)
    (outerLabel P A edge) (outerLabel_isOpenEmbedding P A edge).1.isOpen_range face n' inward
    ν hL tube x x rfl
  have out := disk_isOutwardNormal (SmoothDiskEmbedding.round c L hL) ν hL tube curv x
  rw [SmoothDiskEmbedding.round_image,round_boundaryMap_apply] at out
  exact same.symm.trans
    (out.unique (closedBall_isOutwardNormal c hL (mem_sphere_zero_iff_norm.mp x.property)))

/-- **The inward collar of the host over a hole** is the outer half of the
normal tube of the disk: depth `t` above the sphere parameter `x` is the
point at signed normal height `t` over `(O j).boundaryMap x`. -/
theorem collar_holeLabel :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ {τ : ℝ} {n' : A.immersedRegion.UnitNormal} (v : A.immersedRegion.InnerNormalCollar n' τ)
      (_ : 0 < τ) (j : Bool) (ν : (O j).toImmersedRegion.UnitNormal) {r : ℝ} (hr : 0 < r)
      (tube : InjOn (WorkingCollar.normalTube (O j).toImmersedRegion ν) (univ ×ˢ Ioo (-r) r))
      (x : RoundBall.Boundary d) (t : EuclideanHalfSpace 1), t.val 0 < τ →
      (v.chart (holeLabel P A edge j x,t)).val=
        (O j).normalRay ((O j).outwardNormal ν hr tube) x (t.val 0) := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  intro τ n' v hτ j ν r hr tube x t ht
  have src : (holeLabel P A edge j x,t) ∈ v.chart.source := by
    rw [v.source_eq]
    exact ht
  have h := v.normal_formula _ src
  change (v.chart (holeLabel P A edge j x,t)).val=
    (O j).boundaryMap x-t.val 0 • n'.map (holeLabel P A edge j x) at h
  rw [h,normal_holeLabel P A edge v hτ j ν hr tube x,smul_neg,sub_neg_eq_add]
  rfl

/-- **The inward collar of the host over the outer sphere** is the round
shell: depth `t` above `x` is the point `c + (L - t) • x`. -/
theorem collar_outerLabel :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ {τ : ℝ} {n' : A.immersedRegion.UnitNormal} (v : A.immersedRegion.InnerNormalCollar n' τ)
      (_ : 0 < τ) (x : RoundBall.Boundary d) (t : EuclideanHalfSpace 1), t.val 0 < τ →
      (v.chart (outerLabel P A edge x,t)).val=c+(L-t.val 0) • (x : Ambient d) := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  intro τ n' v hτ x t ht
  have src : (outerLabel P A edge x,t) ∈ v.chart.source := by
    rw [v.source_eq]
    exact ht
  have h := v.normal_formula _ src
  change (v.chart (outerLabel P A edge x,t)).val=
    c+L • (x : Ambient d)-t.val 0 • n'.map (outerLabel P A edge x) at h
  rw [h,normal_outerLabel P A edge v hτ x,sub_smul]
  abel

end
end ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.matched_inner_normal,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.holeLabel_isOpenEmbedding,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.outerLabel_isOpenEmbedding,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.range_labels_cover,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.normal_holeLabel,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.normal_outerLabel,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.collar_holeLabel,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.collar_outerLabel] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
