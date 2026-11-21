import ExtendibilityPaper.SectionNine.BridgeFrameCoreSheet

/-! The ordinary interior coordinates around the core follow from the
compact tube and its two marked attaching sheets. The cap-side inverse
continues the tube inverse across each attaching center. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M] {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f : ImmersedRegion d M N} {a b : MarkedAnnularEnd f} {profile : MaterialTubeProfile}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]

theorem recover_interior_core (B : MaterialBridgeChart a b profile V) (hn : B.charts.neck⊆B.pieces.tube)
    {r : ℝ} (hr : 0<r) (body : ∀ s∈Icc (0:ℝ) 1, ∀ t∈Ico (0:ℝ) r, (s,t)∈profile.crossSection)
    (near : ∀ t∈Ico (0:ℝ) r, (0,t)∈profile.nearFace) (far : ∀ t∈Ico (0:ℝ) r, (1,t)∈profile.farFace) :
    Nonempty (InteriorCoreChart B) := by
  let g := B.tubeMap
  let S := B.pieces
  let φ := B.charts.chart
  letI : Nonempty M := ⟨a.mark (B.nearPoint,0)⟩
  let L := invFunOn f.map S.left
  let R := invFunOn f.map S.right
  let T := invFunOn φ S.tube
  have hm : EqOn f.map (g ∘ φ) S.tube :=
    (show EqOn f.map (g ∘ φ) (S.tube∩B.charts.neck) from fun x hx => B.full.material _ hx.2).of_subset_closure
      f.map.contMDiff.continuous.continuousOn (B.germs.smooth.continuous.comp_continuousOn S.continuous_tube)
      inter_subset_left S.dense_neck
  have lcap : f.map '' S.left=range a.annulus.map := B.near_source ▸ marked_shell_image a
  have rcap : f.map '' S.right=range b.annulus.map := B.far_source ▸ marked_shell_image b
  let U := interior {z : ℝ × V | g z∈f.map '' S.left ↔ z.1≤0}
  let Z := interior {z : ℝ × V | g z∈f.map '' S.right ↔ 1≤z.1}
  let O := ({z : ℝ × V | 0<z.1}∪U) ∩ ({z : ℝ × V | z.1<1}∪Z) ∩ {z : ℝ × V | ‖z.2‖<r}
    ∩ {z : ℝ × V | (fderiv ℝ g z).IsInvertible}
  have openO : IsOpen O := (((isOpen_lt continuous_const continuous_fst).union isOpen_interior).inter
    ((isOpen_lt continuous_fst continuous_const).union isOpen_interior) |>.inter (isOpen_lt continuous_snd.norm continuous_const)).inter
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (B.germs.smooth.continuous_fderiv (by simp)))
  have ng : (0:ℝ × V)∈U := mem_interior_iff_mem_nhds.mpr (by change ∀ᶠ z in 𝓝 0, g z∈f.map '' S.left ↔ z.1≤0; rw [lcap]; exact B.germs.left_side)
  have fg : ((1,0):ℝ × V)∈Z := mem_interior_iff_mem_nhds.mpr (by change ∀ᶠ z in 𝓝 (1,0), g z∈f.map '' S.right ↔ 1≤z.1; rw [rcap]; exact B.germs.right_side)
  have core (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : (s,0)∈O := by
    refine ⟨⟨⟨?_,?_⟩,by simpa using hr⟩,B.germs.regular s hs⟩
    · rcases lt_or_eq_of_le hs.1 with h|h
      · exact .inl h
      · subst s; exact .inr ng
    · rcases lt_or_eq_of_le hs.2 with h|h
      · exact .inl h
      · subst s; exact .inr fg
  have norm (z : ℝ × V) (hz : z∈O) : ‖z.2‖∈Ico (0:ℝ) r := ⟨norm_nonneg _,hz.1.2⟩
  have ln (z : ℝ × V) (hz : z∈O) (hs : z.1≤0) : g z∈f.map '' S.left :=
    (interior_subset (s:={z | g z∈f.map '' S.left ↔ z.1≤0}) (hz.1.1.1.resolve_left (not_lt.mpr hs))).2 hs
  have rf (z : ℝ × V) (hz : z∈O) (hs : 1≤z.1) : g z∈f.map '' S.right :=
    (interior_subset (s:={z | g z∈f.map '' S.right ↔ 1≤z.1}) (hz.1.1.2.resolve_left (not_lt.mpr hs))).2 hs
  have coords (z : ℝ × V) (hz : z∈O) (hs : z.1∈Icc (0:ℝ) 1) : z∈φ '' S.tube :=
    B.tube_shape ▸ body _ hs _ (norm z hz)
  have lr (s : ℝ) (D : Set M) (shape : φ '' (D∩S.tube)=radialMaterialSet (if s=0 then profile.nearFace else profile.farFace))
      (hd : InjOn f.map D) (sh : ∀ t∈Ico (0:ℝ) r,(s,t)∈(if s=0 then profile.nearFace else profile.farFace))
      (z : ℝ × V) (hz : z∈O) (hs : z.1=s) : invFunOn f.map D (g z)=T z := by
    have hit : z∈φ '' (D∩S.tube) := by
      rw [shape]; change (z.1,‖z.2‖)∈(if s=0 then profile.nearFace else profile.farFace); rw [hs]; exact sh _ (norm _ hz)
    obtain ⟨x,hx,rfl⟩ := hit
    rw [show T (φ x)=x from S.tube_chart.leftInvOn_invFunOn hx.2,←show f.map x=g (φ x) from hm hx.2]
    exact hd.leftInvOn_invFunOn hx.1
  have lc := continuousOn_compact_sheet_inverse S.closed_left.isCompact f.map.contMDiff.continuous.continuousOn S.left_embedded
  have rc := continuousOn_compact_sheet_inverse S.closed_right.isCompact f.map.contMDiff.continuous.continuousOn S.right_embedded
  have tc := continuousOn_compact_sheet_inverse S.closed_tube.isCompact S.continuous_tube S.tube_chart
  obtain ⟨v,cv,vl,vt,vr⟩ := paste_three_axial_sheets O (L ∘ g) T (R ∘ g)
    (lc.comp B.germs.smooth.continuous.continuousOn (fun z hz => ln _ hz.1 hz.2))
    (tc.mono (fun z hz => coords _ hz.1 hz.2))
    (rc.comp B.germs.smooth.continuous.continuousOn (fun z hz => rf _ hz.1 hz.2))
    (lr 0 S.left (by simpa using B.near_shape) S.left_embedded (by simpa using near))
    (lr 1 S.right (by simpa using B.far_shape) S.right_embedded (by simpa using far))
  have phys : EqOn (f.map ∘ v) g O := by
    intro z hz
    rcases le_total z.1 0 with h|h
    · change f.map (v z)=_
      rw [vl ⟨hz,h⟩]; exact (surjOn_image f.map S.left).rightInvOn_invFunOn (ln _ hz h)
    · rcases le_total z.1 1 with h'|h'
      · obtain ⟨x,hx,eq⟩ := coords z hz ⟨h,h'⟩
        change f.map (v z)=_
        rw [vt ⟨hz,h,h'⟩,←eq,show T (φ x)=x from S.tube_chart.leftInvOn_invFunOn hx]
        exact hm hx
      · change f.map (v z)=_
        rw [vr ⟨hz,h'⟩]; exact (surjOn_image f.map S.right).rightInvOn_invFunOn (rf _ hz h')
  have sm := smooth_open_lift f cv openO B.germs.smooth phys
  have inv (x : M) (hx : x∈S.tube) (hy : φ x∈O) : v (φ x)=x := by
    have ht : (φ x).1∈Icc (0:ℝ) 1 := by
      rcases B.faces.cover _ hx with h|h|h
      · change (B.charts.chart x).1∈_; rw [(B.faces.near _ ⟨h,hx⟩).2]; constructor <;> norm_num
      · change (B.charts.chart x).1∈_; rw [(B.faces.far _ ⟨h,hx⟩).2]; constructor <;> norm_num
      · exact (B.full.width _ h).1
    exact (vt ⟨hy,ht⟩).trans (S.tube_chart.leftInvOn_invFunOn hx)
  have nc : (0:ℝ × V)∈φ '' (S.left∩S.tube) := by
    rw [B.near_shape]; change ((0:ℝ),‖(0:V)‖)∈profile.nearFace; rw [norm_zero]; exact near 0 ⟨le_rfl,hr⟩
  have fc : ((1,0):ℝ × V)∈φ '' (S.right∩S.tube) := by
    rw [B.far_shape]; change ((1:ℝ),‖(0:V)‖)∈profile.farFace; rw [norm_zero]; exact far 0 ⟨le_rfl,hr⟩
  obtain ⟨x,hx,xe⟩ := nc
  obtain ⟨y,hy,ye⟩ := fc
  have xn : x=a.mark (B.nearPoint,0) := S.left_embedded hx.1 (B.near_source ▸ mem_range_self _)
    ((hm hx.2).trans ((congrArg g xe).trans (B.germs.left_mark.trans (a.physical _).symm)))
  have yn : y=b.mark (B.farPoint,0) := S.right_embedded hy.1 (B.far_source ▸ mem_range_self _)
    ((hm hy.2).trans ((congrArg g ye).trans (B.germs.right_mark.trans (b.physical _).symm)))
  refine ⟨⟨v,O,openO,core,sm,?_,inv,hn,xn ▸ hx.2,yn ▸ hy.2,xn ▸ xe,yn ▸ ye,?_,?_⟩⟩
  · intro z hz
    have hreg := hz.2.injective
    have he : f.map ∘ v=ᶠ[𝓝 z] g := by filter_upwards [openO.mem_nhds hz] with x hx using phys hx
    have deriv := mfderiv_comp z (f.map.contMDiff.mdifferentiableAt (by simp))
      (((sm _ hz).contMDiffAt (openO.mem_nhds hz)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at deriv
    change fderiv ℝ (f.map ∘ v) z=_ at deriv
    rw [he.fderiv_eq] at deriv
    intro u w hw; apply hreg; rw [deriv]; exact congrArg (mfderiv (𝓡∂ d) (𝓡 d) f.map _) hw
  · filter_upwards [openO.mem_nhds (core 0 ⟨le_rfl,zero_le_one⟩),
      (continuous_fst.continuousAt (Iio_mem_nhds (by norm_num : (0:ℝ)<1)) : ∀ᶠ z : ℝ × V in 𝓝 0, z.1<1)] with z hz hh
    rw [←B.near_source]; constructor
    · intro h; by_contra! hp
      obtain ⟨w,hw,eq⟩ := coords _ hz ⟨hp.le,hh.le⟩
      have hv : v z=w := (vt ⟨hz,hp.le,hh.le⟩).trans (eq ▸ S.tube_chart.leftInvOn_invFunOn hw)
      have hzero := (B.faces.near _ ⟨hv ▸ h,hw⟩).2
      exact hp.ne' ((congrArg Prod.fst eq).symm.trans hzero)
    · intro h; rw [vl ⟨hz,h⟩]; exact invFunOn_mem (ln _ hz h)
  · filter_upwards [openO.mem_nhds (core 1 ⟨zero_le_one,le_rfl⟩),
      (continuous_fst.continuousAt (Ioi_mem_nhds (by norm_num : (0:ℝ)<1)) : ∀ᶠ z : ℝ × V in 𝓝 (1,0), 0<z.1)] with z hz hh
    change (0:ℝ)<z.1 at hh
    rw [←B.far_source]; constructor
    · intro h; by_contra! hp
      obtain ⟨w,hw,eq⟩ := coords _ hz ⟨hh.le,hp.le⟩
      have hv : v z=w := (vt ⟨hz,hh.le,hp.le⟩).trans (eq ▸ S.tube_chart.leftInvOn_invFunOn hw)
      have hone := (B.faces.far _ ⟨hv ▸ h,hw⟩).2
      exact hp.ne ((congrArg Prod.fst eq).symm.trans hone)
    · intro h; rw [vr ⟨hz,h⟩]; exact invFunOn_mem (rf _ hz h)

end ExtendibilityPaper.SectionNine.BridgeFrame
