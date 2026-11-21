import ExtendibilityPaper.SectionNine.BridgeCapIntrinsicHoleSide
import ExtendibilityPaper.SectionNine.BridgeCapConnectedPunctures
import ExtendibilityPaper.Geometry.TameParameterSpace

/-! The two holes of a material bridge lie in the interior of the capped
body. This is read off from the outer boundary sheets alone: the labeled
boundary spheres of the source, their inward normal collars and the
annulus charts. No description of the capped body in the coordinates of
the handle is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry TameParameterSpace

namespace IntrinsicHole

/-- The point of the half-line at depth `|s|`. -/
def depthPoint (s : ℝ) : EuclideanHalfSpace 1 :=
  ⟨|s| • EuclideanSpace.single (0 : Fin 1) (1:ℝ),by simp⟩

theorem continuous_depthPoint : Continuous depthPoint :=
  (continuous_abs.smul continuous_const).subtype_mk _

@[simp] theorem depthPoint_zero : depthPoint 0=0 :=
  Subtype.ext (by simp only [depthPoint,abs_zero,zero_smul]; rfl)

@[simp] theorem collarParameter_depthPoint {N : Type*} (n : N) (s : ℝ) :
    ImmersedRegion.collarParameter (n,depthPoint s)=|s| := by
  simp [ImmersedRegion.collarParameter,depthPoint]

end IntrinsicHole

section Sheets
variable {m : ℕ}
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {S : StandardAttachment F G c} {f : ImmersedRegion (m+1) M N}

/-- Each hole is the closure of its interior. -/
theorem StandardAttachment.hole_subset_closure_interior (S : StandardAttachment F G c) (i : Bool) :
    S.hole i ⊆ closure (interior (S.hole i)) := by
  change (S.placement i).toHomeomorph '' closedBall 0 (1/2) ⊆
    closure (interior ((S.placement i).toHomeomorph '' closedBall 0 (1/2)))
  rw [←Homeomorph.image_interior,←Homeomorph.image_closure,
    interior_closedBall _ (by norm_num : (1/2:ℝ)≠0),closure_ball _ (by norm_num : (1/2:ℝ)≠0)]

/-- Each hole lies in the interior of the filled cap. -/
theorem StandardAttachment.hole_subset_interior_cap (S : StandardAttachment F G c) (i : Bool) :
    S.hole i ⊆ interior (S.placement i '' closedBall 0 1) := by
  have op : IsOpen (S.placement i '' ball 0 1) :=
    (S.placement i).toHomeomorph.isOpenMap _ isOpen_ball
  exact (image_mono (closedBall_subset_ball (by norm_num : (1/2:ℝ)<1))).trans
    (interior_maximal (image_mono ball_subset_closedBall) op)

variable [NeZero m]
namespace MaterialSheets
variable (L : MaterialSheets S f)

omit [NeZero m] in
/-- A point of a cap sheet on the outer physical sphere is off the inner
disk. Only the annulus chart is used, not a nesting of the two disks. -/
theorem outer_face_notMem_inner (i : Bool) {x : M} (hx : x∈L.cap i)
    (hf : f.map x∈frontier (F i).image) : f.map x∉(G i).image := by
  have src := L.cap_source i hx
  have onK : S.annulus i (f.map x)∈frontier (S.hole i) := by
    change _∈frontier (S.placement i '' closedBall 0 (1/2))
    rw [←S.outer_label i]
    exact mem_image_of_mem _ hf
  have notInt : f.map x∉interior (G i).image := by
    have sh : S.annulus i (f.map x)∈S.placement i '' closedBall 0 1 \
        interior (S.placement i '' closedBall 0 (1/2)) :=
      ⟨interior_subset (S.hole_subset_interior_cap i ((S.compact_hole i).isClosed.frontier_subset onK)),
        onK.2⟩
    rw [←S.shell_image i] at sh
    obtain ⟨y,hy,eq⟩ := sh
    have same : y=f.map x := (S.annulus i).injOn (S.shell_source i hy) src eq
    exact same ▸ hy.2
  intro inG
  have onOuter : S.annulus i (f.map x)∈frontier (S.placement i '' closedBall 0 1) := by
    rw [←S.inner_label i]
    exact mem_image_of_mem _ ⟨subset_closure inG,notInt⟩
  exact onOuter.2 (S.hole_subset_interior_cap i ((S.compact_hole i).isClosed.frontier_subset onK))

/-- Fill an arbitrary closed set `K` bounded by the image of one labeled
outer face. If the cap sheet leaves `K` along that face, then `K` lies in
the interior of the union of `K` and the occupied set. -/
theorem filled_subset_interior [IsManifold (𝓡∂ (m+1)) ∞ M] [CompactSpace M]
    {Y : Type*} (a : Y → M) (i : Bool) (onCap : ∀ n, a n∈L.cap i)
    (onBoundary : ∀ n, a n∈(𝓡∂ (m+1)).boundary M)
    (near : ∀ n, ∀ᶠ y in 𝓝 (a n), y∈(𝓡∂ (m+1)).boundary M → y∈range a)
    {K : Set (ℝ × Ambient m)} (closedK : IsClosed K) (thick : K ⊆ closure (interior K))
    (face : (S.annulus i ∘ f.map) '' range a=frontier K)
    (side : ∀ n, ∃ᶠ y in 𝓝 (a n), y∈(𝓡∂ (m+1)).interior M ∧ y∈L.cap i ∧
      S.annulus i (f.map y)∉interior K) :
    K ⊆ interior (L.occupied ∪ K) := by
  obtain ⟨h,sm,reg,ih,im,onSheet,-⟩ := L.realize
  have dim : Module.finrank ℝ (ℝ × Ambient m)=m+1 := by
    rw [Module.finrank_prod]
    simp [add_comm]
  rw [←im]
  refine IntrinsicHole.subset_interior_filled dim (sm.of_le (by simp)) ih closedK thick
    (A := range a) (fun x _ => reg x) ?_ ?_ ?_ ?_
  · rintro _ ⟨n,rfl⟩
    exact onBoundary n
  · rintro _ ⟨n,rfl⟩
    exact near n
  · rw [←face]
    apply image_congr
    rintro _ ⟨n,rfl⟩
    exact onSheet i _ (onCap n)
  · rintro _ ⟨n,rfl⟩
    exact (side n).mono fun y hy => ⟨hy.1,by rw [onSheet i y hy.2.1]; exact hy.2.2⟩

/-- A labeled hole lies in the interior of the capped body if the cap
sheet leaves it along the labeled face. -/
theorem hole_subset_interior_capped_of_side [IsManifold (𝓡∂ (m+1)) ∞ M] [CompactSpace M]
    {Y : Type*} (a : Y → M) (i : Bool) (onCap : ∀ n, a n∈L.cap i)
    (onBoundary : ∀ n, a n∈(𝓡∂ (m+1)).boundary M)
    (near : ∀ n, ∀ᶠ y in 𝓝 (a n), y∈(𝓡∂ (m+1)).boundary M → y∈range a)
    (face : range (f.map ∘ a)=frontier (F i).image)
    (side : ∀ n, ∃ᶠ y in 𝓝 (a n), y∈(𝓡∂ (m+1)).interior M ∧ y∈L.cap i ∧
      S.annulus i (f.map y)∉interior (S.hole i)) :
    S.hole i ⊆ interior L.capped := by
  have label : (S.annulus i ∘ f.map) '' range a=frontier (S.hole i) := by
    rw [image_comp,←range_comp f.map a,face]
    exact S.outer_label i
  refine (L.filled_subset_interior a i onCap onBoundary near (S.compact_hole i).isClosed
    (S.hole_subset_closure_interior i) label side).trans (interior_mono ?_)
  cases i
  · exact union_subset_union_right _ subset_union_left
  · exact union_subset_union_right _ subset_union_right

/-- A labeled hole lies in the interior of the capped body if the occupied
set does not enter that hole. Only the labeled face itself is used. -/
theorem hole_subset_interior_capped_of_disjoint [IsManifold (𝓡∂ (m+1)) ∞ M] [CompactSpace M]
    {Y : Type*} (a : Y → M) (i : Bool) (onCap : ∀ n, a n∈L.cap i)
    (onBoundary : ∀ n, a n∈(𝓡∂ (m+1)).boundary M)
    (near : ∀ n, ∀ᶠ y in 𝓝 (a n), y∈(𝓡∂ (m+1)).boundary M → y∈range a)
    (face : range (f.map ∘ a)=frontier (F i).image)
    (avoid : Disjoint L.occupied (interior (S.hole i))) : S.hole i ⊆ interior L.capped := by
  refine L.hole_subset_interior_capped_of_side a i onCap onBoundary near face fun n => ?_
  have dense := ConnectedPunctures.dense_interior (I := 𝓡∂ (m+1)) (M := M) (n := ∞) (by simp) (a n)
  refine ((mem_closure_iff_frequently.mp dense).and_eventually
    ((L.open_cap i).eventually_mem (onCap n))).mono fun y hy => ⟨hy.1,hy.2,fun hit => ?_⟩
  refine disjoint_left.mp avoid ?_ hit
  cases i
  · exact Or.inl (Or.inl ⟨y,hy.2,rfl⟩)
  · exact Or.inl (Or.inr ⟨y,hy.2,rfl⟩)

end MaterialSheets
end Sheets

section Labels
variable {m : ℕ} [NeZero m]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {b : SmoothBoundary (m+1) M N} {R : ℝ} {p : Point b R}
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {S : StandardAttachment F G c}

namespace MaterialSheets
variable (L : MaterialSheets S p.f)

omit [NeZero m] in
/-- A relatively open family of boundary points is open in the boundary
of the source. -/
theorem near_label {Y : Type*} (label : Y → N) (open_range : IsOpen (range label)) (n : Y) :
    ∀ᶠ y in 𝓝 (b.inclusion (label n)), y∈(𝓡∂ (m+1)).boundary M →
      y∈range (b.inclusion ∘ label) := by
  obtain ⟨t,openT,pre⟩ := b.embedding.isInducing.isOpen_iff.mp open_range
  have mem (ν : N) : b.inclusion ν∈t ↔ ν∈range label := by
    rw [←pre]
    rfl
  filter_upwards [openT.mem_nhds ((mem _).mpr (mem_range_self n))] with y yt yb
  rw [←b.range_eq] at yb
  obtain ⟨ν,rfl⟩ := yb
  obtain ⟨n',rfl⟩ := (mem ν).mp yt
  exact ⟨n',rfl⟩

omit [NeZero m] in
/-- The inward normal segment at a boundary point of the outer face
consists of interior points of the source on the cap sheet, and the
annulus chart places them off the open hole. -/
theorem inward_leaves_hole (i : Bool) (ν : N) (onCap : b.inclusion ν∈L.cap i)
    (onFace : p.f.boundaryMap ν∈frontier (F i).image)
    (inward : ∀ᶠ s in 𝓝[>] (0:ℝ), p.f.boundaryMap ν-s • p.normal.map ν∈(F i).image) :
    ∃ᶠ y in 𝓝 (b.inclusion ν), y∈(𝓡∂ (m+1)).interior M ∧ y∈L.cap i ∧
      S.annulus i (p.f.map y)∉interior (S.hole i) := by
  let col := p.collar
  let γ : ℝ → M := fun s => col.chart (ν,IntrinsicHole.depthPoint s)
  have base (μ : N) : col.chart (μ,0)=b.inclusion μ := by
    rw [col.boundary_eq,p.boundary_eq]
  have src (μ : N) {s : ℝ} (hs : |s|<R) : (μ,IntrinsicHole.depthPoint s)∈col.chart.source := by
    rw [col.source_eq]
    change ImmersedRegion.collarParameter (μ,IntrinsicHole.depthPoint s)<R
    rwa [IntrinsicHole.collarParameter_depthPoint]
  have src0 (μ : N) : (μ,(0 : EuclideanHalfSpace 1))∈col.chart.source := by
    have := src μ (s := 0) (by simpa using p.positive)
    rwa [IntrinsicHole.depthPoint_zero] at this
  have tend : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (b.inclusion ν)) := by
    have c₁ : ContinuousAt col.chart (ν,IntrinsicHole.depthPoint 0) := by
      rw [IntrinsicHole.depthPoint_zero]
      exact col.chart.continuousAt (src0 ν)
    have c₂ : Continuous fun s : ℝ => (ν,IntrinsicHole.depthPoint s) :=
      continuous_const.prodMk IntrinsicHole.continuous_depthPoint
    have at0 : ContinuousAt γ 0 := ContinuousAt.comp (g := col.chart) c₁ c₂.continuousAt
    have val : γ 0=b.inclusion ν := by
      change col.chart (ν,IntrinsicHole.depthPoint 0)=_
      rw [IntrinsicHole.depthPoint_zero,base]
    have t0 := at0.tendsto
    rw [val] at t0
    exact t0.mono_left nhdsWithin_le_nhds
  have bm : p.f.boundaryMap ν=p.f.map (b.inclusion ν) := by
    change p.f.map (p.f.boundary.inclusion ν)=_
    rw [p.boundary_eq]
  have offG : p.f.map (b.inclusion ν)∉(G i).image :=
    L.outer_face_notMem_inner i onCap (by rw [←bm]; exact onFace)
  have path : Continuous fun s : ℝ => p.f.boundaryMap ν-s • p.normal.map ν :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have offPath : ∀ᶠ s in 𝓝[>] (0:ℝ), p.f.boundaryMap ν-s • p.normal.map ν∉(G i).image := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have start : p.f.boundaryMap ν-(0:ℝ) • p.normal.map ν∈(G i).imageᶜ := by
      simpa [bm] using offG
    exact (path.tendsto 0).eventually ((G i).isClosed_image.isOpen_compl.eventually_mem start)
  have ev : ∀ᶠ s in 𝓝[>] (0:ℝ), γ s∈(𝓡∂ (m+1)).interior M ∧ γ s∈L.cap i ∧
      S.annulus i (p.f.map (γ s))∉interior (S.hole i) := by
    filter_upwards [Ioo_mem_nhdsGT p.positive,
      tend.eventually ((L.open_cap i).eventually_mem onCap),inward,offPath]
      with s hs cap inF offG'
    have sabs : |s|=s := abs_of_pos hs.1
    have inSrc := src ν (s := s) (by rw [sabs]; exact hs.2)
    refine ⟨?_,cap,?_⟩
    · rw [←(𝓡∂ (m+1)).compl_boundary,←b.range_eq]
      rintro ⟨μ,eq⟩
      rw [←base μ] at eq
      have same := congrArg ImmersedRegion.collarParameter (col.chart.injOn (src0 μ) inSrc eq)
      rw [IntrinsicHole.collarParameter_depthPoint,sabs] at same
      exact hs.1.ne' (by simpa using same.symm)
    · have val : p.f.map (γ s)=p.f.boundaryMap ν-s • p.normal.map ν := by
        have := col.normal_formula _ inSrc
        rwa [IntrinsicHole.collarParameter_depthPoint,sabs] at this
      rw [val]
      have shell := mem_image_of_mem (S.annulus i)
        (show p.f.boundaryMap ν-s • p.normal.map ν∈(F i).image \ interior (G i).image from
          ⟨inF,fun hit => offG' (interior_subset hit)⟩)
      rw [S.shell_image] at shell
      exact shell.2
  exact tend.frequently ev.frequently

/-- A labeled hole lies in the interior of the capped body. The proof uses
one labeled outer boundary sheet and its inward collar only. The source
need not be connected, the other hole is not used, and no coordinate
description of the capped body is assumed. -/
theorem hole_subset_interior_capped_of_inward [IsManifold (𝓡∂ (m+1)) ∞ M] [CompactSpace M]
    {Y : Type*} (label : Y → N) (i : Bool) (open_range : IsOpen (range label))
    (on_cap : ∀ n, b.inclusion (label n)∈L.cap i)
    (face : range (p.f.boundaryMap ∘ label)=frontier (F i).image)
    (inward : ∀ n, ∀ᶠ s in 𝓝[>] (0:ℝ),
      p.f.boundaryMap (label n)-s • p.normal.map (label n)∈(F i).image) :
    S.hole i ⊆ interior L.capped := by
  have face' : range (p.f.map ∘ (b.inclusion ∘ label))=frontier (F i).image := by
    have eq : p.f.map ∘ (b.inclusion ∘ label)=p.f.boundaryMap ∘ label := by
      funext n
      change p.f.map (b.inclusion _)=p.f.map (p.f.boundary.inclusion _)
      rw [p.boundary_eq]
    rw [eq,face]
  exact L.hole_subset_interior_capped_of_side (b.inclusion ∘ label) i on_cap
    (fun n => b.range_eq ▸ mem_range_self _) (near_label label open_range) face'
    fun n => L.inward_leaves_hole i (label n) (on_cap n)
      (by rw [←face]; exact mem_range_self n) (inward n)

end MaterialSheets
end Labels
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
