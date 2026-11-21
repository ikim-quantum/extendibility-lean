import ExtendibilityPaper.SectionNine.BridgeCapOriginalRealization
import ExtendibilityPaper.Geometry.RawFamilyNormalCollar
import ExtendibilityPaper.Geometry.WorkingCollarChart

/-! The realized bridge is an endpoint of the whole-bridge deformation.

The physical immersion of `BodyPlacement.region` is tame at some positive
radius, by compactness of the source and one reference collar of the
placement. With parametrizations of the two inner boundary spheres of the
source it carries all data of `DiskMaterialEndpoint`: the labeled outer
faces go onto the two physical outer spheres, injectively, the inward
normal segments stay in the filled outer disks, and the disk chart and
the two punctures are those of the rounding. Neither the disk chart nor
any field of `MaterialEndpoint` is assumed.

For a source charted on the round two-hole region the placement on the
body exists, and the marked inner spheres of the round region are the
preimages of the frontiers of the two labeled holes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar
variable {m : ℕ} [NeZero m]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {S : StandardAttachment F G c} {R : RimRounding S} {k : ImmersedRegion (m+1) M N}

omit [NeZero m] in
/-- The frontier of a labeled hole lies in the open filled cap and off the
interior of the hole. -/
theorem StandardAttachment.frontier_hole (S : StandardAttachment F G c) (i : Bool) :
    frontier (S.hole i) ⊆ S.placement i '' ball 0 1 \ interior (S.hole i) := by
  intro y hy
  have closed : IsClosed (S.hole i) := (S.compact_hole i).isClosed
  have inHole : y∈S.hole i := closed.frontier_subset hy
  exact ⟨image_mono (closedBall_subset_ball (by norm_num : (1/2:ℝ)<1)) inHole,hy.2⟩

/-- Parametrizations of the two inner boundary spheres of the source, as
the parts of the boundary over the frontiers of the two labeled holes. -/
structure HoleLabels (Y : BodyPlacement R k) where
  label : Bool → RoundBall.Boundary (m+1) → N
  continuous : ∀ i, Continuous (label i)
  open_range : ∀ i, IsOpen (range (label i))
  injective : ∀ i, Injective (label i)
  marks : ∀ i, k.boundary.inclusion '' range (label i)=Y.position ⁻¹' frontier (S.hole i)

variable [IsManifold (𝓡∂ (m+1)) ∞ M] [IsManifold (𝓡 ((m+1)-1)) ∞ N] [CompactSpace M] [T2Space M]

/-- The realized bridge as a tame point with its material sheets and disk
endpoint data. The immersion is the glued map of the two annuli and the
tube. The sheets are those of the placement, the labels are the given
ones, and the capped set is the rounded disk. -/
theorem BodyPlacement.exists_endpoint (Y : BodyPlacement R k) (round : S.Round)
    (T : PhysicalTube S) (nested : ∀ i, (G i).image⊆interior (F i).image) (A : HoleLabels Y)
    {ν₀ : k.UnitNormal} {R₀ : ℝ} (w₀ : k.InnerNormalCollar ν₀ R₀) (hR₀ : 0<R₀) :
    ∃ (ε : ℝ) (p : Point k.boundary ε) (L : MaterialSheets S p.f) (E : DiskMaterialEndpoint L),
      p.f=Y.region round T ∧ E.label=A.label ∧ L.capped=R.capped ∧ L.occupied=R.body ∧
      ∀ i, L.cap i=Y.position ⁻¹' S.capPiece i := by
  obtain ⟨ε,pos,ν,curv,col⟩ := w₀.exists_isTame_of_compact_source hR₀ (Y.region round T) rfl
  let p : Point k.boundary ε := ⟨Y.region round T,rfl,ν,pos,curv,col⟩
  let L : MaterialSheets S p.f := Y.sheets round T
  let w : (Y.region round T).InnerNormalCollar ν ε := col.some
  have closedF (i : Bool) : IsClosed (F i).image :=
    (isCompact_range (F i).map.contMDiff.continuous).isClosed
  have outerShell (i : Bool) {z : Ambient (m+1)} (hz : z∈frontier (F i).image) :
      z∈(F i).image \ interior (G i).image :=
    ⟨(closedF i).frontier_subset hz,fun h => hz.2 (nested i (interior_subset h))⟩
  have atLabel (i : Bool) (n : RoundBall.Boundary (m+1)) :
      Y.position (k.boundary.inclusion (A.label i n))∈frontier (S.hole i) := by
    have h : k.boundary.inclusion (A.label i n)∈Y.position ⁻¹' frontier (S.hole i) :=
      A.marks i ▸ mem_image_of_mem _ (mem_range_self n)
    exact h
  have shellAt {i : Bool} {y : ℝ × Ambient m} (hy : y∈frontier (S.hole i)) :
      y∈S.placement i '' closedBall 0 1 \ interior (S.hole i) :=
    ⟨image_mono ball_subset_closedBall (S.frontier_hole i hy).1,(S.frontier_hole i hy).2⟩
  have onCap (i : Bool) (n : RoundBall.Boundary (m+1)) :
      k.boundary.inclusion (A.label i n)∈L.cap i := S.shell_piece i (shellAt (atLabel i n))
  have boundaryValue (i : Bool) (n : RoundBall.Boundary (m+1)) :
      p.f.boundaryMap (A.label i n)=(Y.region round T).map (k.boundary.inclusion (A.label i n)) :=
    rfl
  -- The physical position over the frontier of a hole.
  have outerValue (i : Bool) {x : M} {z : Ambient (m+1)} (hz : z∈frontier (F i).image)
      (eq : S.annulus i z=Y.position x) (hx : Y.position x∈frontier (S.hole i)) :
      (Y.region round T).map x=z := by
    rw [BodyPlacement.region_map,←eq]
    exact T.glue_annulus i (S.shell_source i (outerShell i hz)) (eq ▸ S.shell_piece i (shellAt hx))
  refine ⟨ε,p,L,
    { label := A.label
      continuous := A.continuous
      open_range := A.open_range
      on_cap := onCap
      face := ?_
      embedded := ?_
      inward := ?_
      puncture := Y.puncture round T
      inside := Y.holes_inside round T
      disk := Y.capped_disk round T },rfl,rfl,Y.capped_eq round T,Y.occupied_eq round T,
    fun _ => rfl⟩
  · -- The labels cover the physical outer spheres.
    intro i
    ext z
    constructor
    · rintro ⟨n,rfl⟩
      have at' := atLabel i n
      have im : Y.position (k.boundary.inclusion (A.label i n))∈
          S.annulus i '' frontier (F i).image := by
        rw [S.outer_label]; exact at'
      obtain ⟨z,hz,eq⟩ := im
      change p.f.boundaryMap (A.label i n)∈frontier (F i).image
      rw [boundaryValue,outerValue i hz eq at']
      exact hz
    · intro hz
      have front : S.annulus i z∈frontier (S.hole i) := by
        have h := mem_image_of_mem (S.annulus i) hz
        rwa [S.outer_label] at h
      have inBody : S.annulus i z∈R.body := by
        refine ⟨interior_subset (R.inside i ((S.compact_hole i).isClosed.frontier_subset front)),?_⟩
        rintro (h|h)
        · cases i
          · exact front.2 h
          · exact disjoint_left.mp (S.disjoint_holes (by decide : true≠false))
              ((S.compact_hole true).isClosed.frontier_subset front) (interior_subset h)
        · cases i
          · exact disjoint_left.mp (S.disjoint_holes (by decide : false≠true))
              ((S.compact_hole false).isClosed.frontier_subset front) (interior_subset h)
          · exact front.2 h
      obtain ⟨x,eq⟩ := Y.position_surjOn inBody
      have marked : x∈k.boundary.inclusion '' range (A.label i) := by
        rw [A.marks i]; exact (eq ▸ front : Y.position x∈frontier (S.hole i))
      obtain ⟨_,⟨n,rfl⟩,rfl⟩ := marked
      refine ⟨n,?_⟩
      change p.f.boundaryMap (A.label i n)=z
      rw [boundaryValue,outerValue i hz eq.symm (eq ▸ front)]
  · -- The labels are embedded.
    intro i n n' eq
    change p.f.boundaryMap (A.label i n)=p.f.boundaryMap (A.label i n') at eq
    rw [boundaryValue,boundaryValue] at eq
    exact A.injective i (k.boundary.embedding.injective
      (L.cap_injective i (onCap i n) (onCap i n') eq))
  · -- The inward normal segments stay in the filled outer disks.
    intro i n
    let n₀ := A.label i n
    let γ (s : ℝ) : M := w.chart (n₀,inwardHalf s)
    have zeroSrc : (n₀,inwardHalf 0)∈w.chart.source := by
      rw [w.source_eq]
      change (inwardHalf 0).val 0<ε
      rw [inwardHalf_coord,max_self]; exact pos
    have γ0 : γ 0=k.boundary.inclusion n₀ := by
      change w.chart (n₀,inwardHalf 0)=_
      rw [inwardHalf_eq_zero le_rfl]
      exact w.boundary_eq n₀
    have contγ : ContinuousAt γ 0 :=
      ContinuousAt.comp (g:=w.chart) (w.chart.continuousAt zeroSrc)
        (continuous_const.prodMk continuous_inwardHalf).continuousAt
    let O : Set M := Y.position ⁻¹' (S.placement i '' ball 0 1)
    have openO : IsOpen O :=
      ((S.placement i).toHomeomorph.isOpenMap _ isOpen_ball).preimage Y.continuous_position
    have startO : γ 0∈O := by
      rw [γ0]; exact (S.frontier_hole i (atLabel i n)).1
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds pos),
      nhdsWithin_le_nhds (contγ.preimage_mem_nhds (openO.mem_nhds startO))] with s spos slt sO
    have param : ImmersedRegion.collarParameter (n₀,inwardHalf s)=s := by
      change (inwardHalf s).val 0=s
      rw [inwardHalf_coord,max_eq_right (le_of_lt spos)]
    have src : (n₀,inwardHalf s)∈w.chart.source := by
      rw [w.source_eq]
      change ImmersedRegion.collarParameter (n₀,inwardHalf s)<ε
      rw [param]; exact slt
    have formula := w.normal_formula _ src
    rw [param] at formula
    change (Y.region round T).boundaryMap n₀-s • ν.map n₀∈(F i).image
    rw [←formula]
    have inBall : Y.position (γ s)∈S.placement i '' closedBall 0 1 \ interior (S.hole i) := by
      refine ⟨image_mono ball_subset_closedBall sO,fun h => ?_⟩
      cases i
      · exact (Y.position_mem (γ s)).2 (Or.inl h)
      · exact (Y.position_mem (γ s)).2 (Or.inr h)
    exact (Y.region_shell round T i inBall).1

omit [IsManifold (𝓡∂ (m+1)) ∞ M] [IsManifold (𝓡 ((m+1)-1)) ∞ N] [CompactSpace M] [T2Space M] in
/-- A source charted on the round two-hole region has a placement on the
body of every rim rounding. The preimages of the two round inner spheres
are the preimages of the frontiers of the two labeled holes. -/
theorem exists_round_placement (R : RimRounding S) (k : ImmersedRegion (m+1) M N)
    (ij : Injective k.map) (u v : Ambient (m+1)) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (small : r<1/2) (model : range k.map=roundSource u v r) :
    ∃ Y : BodyPlacement R k, ∀ i,
      Y.position ⁻¹' frontier (S.hole i)=k.map ⁻¹' closedBall (if i then v else u) r := by
  obtain ⟨Z,cut,labels⟩ := S.identify_rounded_source R.disk rfl R.inside u v hu hv sep hr small
  refine ⟨⟨Z,ij,model.trans cut.symm⟩,fun i => ?_⟩
  have sphere' : Z '' frontier (S.hole i)=sphere (if i then v else u) r := by
    have h := labels i
    rwa [image_comp,S.outer_label] at h
  ext x
  have inSource : k.map x∈roundSource u v r := model ▸ mem_range_self x
  constructor
  · intro hx
    have h : Z (Z.symm (k.map x))∈Z '' frontier (S.hole i) := mem_image_of_mem Z hx
    rw [Z.apply_symm_apply,sphere'] at h
    exact sphere_subset_closedBall h
  · intro hx
    have onSphere : k.map x∈sphere (if i then v else u) r := by
      rw [mem_sphere]
      apply le_antisymm (mem_closedBall.mp hx)
      by_contra lt
      apply inSource.2
      cases i
      · exact Or.inl (mem_ball.mpr (not_le.mp lt))
      · exact Or.inr (mem_ball.mpr (not_le.mp lt))
    rw [←sphere'] at onSphere
    obtain ⟨y,hy,eq⟩ := onSphere
    change Z.symm (k.map x)∈frontier (S.hole i)
    rw [←eq,Z.symm_apply_apply]
    exact hy

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.BodyPlacement.exists_endpoint,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.exists_round_placement] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
