import ExtendibilityPaper.SectionNine.BridgeFrameSplitMotion
import ExtendibilityPaper.SectionNine.BridgeFrameSplitSheet
import ExtendibilityPaper.SectionNine.BridgeFrameRetreat

/-! Lift the separating interior lead to the entire original marked
material bridge and recover a genuine full-width construction chart at
the separated endpoint. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  {f : ImmersedRegion d M N} {a b : MarkedAnnularEnd f} {profile : MaterialTubeProfile}

private def moveSets {g : ℝ × V → Ambient d} {F D K L : Set (Ambient d)}
    (P : LabelledPortSheet g F K) (hF : D=F) (hK : L=K) : LabelledPortSheet g D L :=
  { P with inside := hF ▸ P.inside, side := fun x hx => hK ▸ P.side x hx }

theorem separate_material_bridge [NormalSpace M] (B : MaterialBridgeChart a b profile V) :
    Nonempty (ConstructedPresentation a b profile V) := by
  obtain ⟨H,hFaces⟩ := refine_material_charts_with_faces B.faces B.full (1/32) (by norm_num)
  let C := H.charts
  let S := H.pieces
  let W := H.full
  let g := B.tubeMap
  let bound := max 1 W.bound
  obtain ⟨J⟩ := split_middle B.germs.smooth (B.germs.regular (1/2) (by constructor <;> norm_num)) bound
    a.outer.isCompact_image b.outer.isCompact_image
  let A := J.cap 1
  let I := Diffeomorph.refl (𝓡 d) (Ambient d) ∞
  have left (x : M) (hx : x∈C.left∩C.neck) : (C.chart x).1≤1/16 := le_trans (H.near_bound x hx) (by norm_num)
  have right (x : M) (hx : x∈C.right∩C.neck) : 15/16 ≤ (C.chart x).1 := le_trans (by norm_num) (H.far_bound x hx)
  have regl (t : ℝ) (x : M) (hx : x∈C.neck) {k : ℝ} (hk : 0<k) (hk' : k≤1) :
      Injective (fderiv ℝ (J.tube t) (compress k (C.chart x))) := by
    apply J.regular
    · change ‖k • (C.chart x).2‖≤bound
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk]
      exact ((mul_le_of_le_one_left (norm_nonneg _) hk').trans (W.width _ hx).2).trans (le_max_right ..)
    · intro u hu hp
      have eq : compress u (compress k (C.chart x))=compress (u*k) (C.chart x) := by simp [compress,smul_smul]
      rw [eq]; exact W.regular _ ⟨mul_nonneg hu.1 hk.le,(mul_le_of_le_one_right hu.1 hk').trans hu.2⟩ (mul_pos hp hk) x hx
  obtain ⟨q,hb,hs,hl,hr,hn⟩ := glue_chart_motion f C J.tube J.smooth
    (fun t _ x hx => by simpa [compress] using regl t x hx one_pos le_rfl) J.cap (fun _ => I)
    J.cap_smooth contDiff_snd (fun t _ x hx => by rw [W.material x hx.2]; exact J.near _ _ ((left x hx).trans (by norm_num)))
    (fun t _ x hx => by change J.tube t (C.chart x)=f.map x; rw [W.material x hx.2]; exact J.far _ _ (le_trans (by norm_num) (right x hx)))
  have hleft : S.left=a.source := H.near_eq.trans B.near_source
  have hright : S.right=b.source := H.far_eq.trans B.far_source
  let path : TrackedMaterialPath f a.source b.source a.outer.image b.outer.image 0 :=
    ⟨q,fun t => J.cap (Real.smoothTransition t),fun _ => I,hb,hs,
      J.cap_smooth.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd),contDiff_snd,fun x => by
        rcases C.cover x with l|r|n
        · simpa [J.cap_start] using hl 0 x l
        · exact hr 0 x r
        · simpa [J.start,W.material _ n] using hn 0 x n,
      by simpa using J.cap_start,fun _ => rfl,
      fun t x hx => hl _ _ (S.in_left (hleft ▸ hx)),fun t x hx => hr _ _ (S.in_right (hright ▸ hx)),
      fun _ _ _ _ _ _ => dist_nonneg⟩
  let near := carryMarkedEnd a A (by intro x hx; simpa [path,A] using path.at_first 1 x hx)
  let far := carryMarkedEnd b I (path.at_last 1)
  have hL (x : M) (hx : x∈S.left) : (q 1).map x=A (f.map x) := by simpa [A] using hl 1 x (S.in_left hx)
  have hR (x : M) (hx : x∈S.right) : (q 1).map x=f.map x := hr 1 x (S.in_right hx)
  let S' : HandlePieces (q 1) C := { S with
    left_embedded := fun x hx y hy eq => S.left_embedded hx hy (A.injective ((hL _ hx).symm.trans (eq.trans (hL _ hy))))
    right_embedded := fun x hx y hy eq => S.right_embedded hx hy ((hR _ hx).symm.trans (eq.trans (hR _ hy))) }
  have shellL : (q 1).map '' S'.left=A '' (f.map '' S.left) := (EqOn.image_eq hL).trans (image_comp _ _ _)
  have shellR : (q 1).map '' S'.right=I '' (f.map '' S.right) :=
    (show EqOn (q 1).map (I ∘ f.map) S.right from hR).image_eq.trans (image_comp _ _ _)
  let L := W.near.restrictMove B.germs.smooth A isClosed_Iic isOpen_Iio (show Iic (1/16:ℝ)⊆Iio (1/8) from
    fun x hx => lt_of_le_of_lt hx (by norm_num : (1:ℝ)/16 < 1/8)) (fun x hx => J.near 1 x hx.le)
  let D := W.far.restrictMove B.germs.smooth I isClosed_Ici isOpen_Ioi (show Ici (15/16:ℝ)⊆Ioi (7/8) from
    fun x hx => lt_of_lt_of_le (by norm_num : (7:ℝ)/8 < 15/16) hx) (fun x hx => J.far 1 x hx.le)
  have fillL : near.outer.image=A '' a.outer.image := SmoothDiskEmbedding.postcompose_image ..
  have fillR : far.outer.image=I '' b.outer.image := SmoothDiskEmbedding.postcompose_image ..
  let W' : FullHandleCharts S' (J.tube 1) near.outer.image far.outer.image :=
    ⟨fun x hx => by simpa using hn 1 x hx,fun k hk hp x hx => regl 1 x hx hp hk.2,W.bound,W.width,
      moveSets L fillL shellL,moveSets D fillR shellR,fun x hx => ⟨W.near_overlap hx,left _ hx⟩,
      fun x hx => ⟨W.far_overlap hx,right _ hx⟩⟩
  have sourceFaces : HandleFaces S' := ⟨hFaces.cover,hFaces.near,hFaces.far⟩
  have germs : MaterialTubeGerms (J.tube 1) (near.profile B.nearPoint) (far.profile B.farPoint) := by
    refine ⟨J.smooth.comp (contDiff_const.prodMk contDiff_id),?_,?_,?_,?_,?_⟩
    · intro s hx
      have inj := J.regular 1 (s,0) (by simp [bound,le_trans zero_le_one (le_max_left 1 W.bound)]) (fun k _ _ => by
        simpa [compress,materialFrame] using (B.germs.regular s hx).injective)
      obtain ⟨D,hD⟩ := B.germs.regular s hx
      let K := (LinearEquiv.ofInjectiveOfFinrankEq (materialFrame (J.tube 1) s).toLinearMap inj
        D.toLinearEquiv.finrank_eq).toContinuousLinearEquiv
      exact ⟨K,rfl⟩
    · exact (J.near 1 0 (by norm_num)).trans (congrArg A B.germs.left_mark)
    · exact (J.far 1 (1,0) (by norm_num)).trans B.germs.right_mark
    · have neigh : ∀ᶠ z : ℝ × V in 𝓝 0, z.1 < 1/8 :=
        continuous_fst.continuousAt (Iio_mem_nhds (by norm_num))
      filter_upwards [neigh,B.germs.left_side] with z hz ham
      change J.tube 1 z∈range (A ∘ a.annulus.map) ↔ _
      rw [range_comp,J.near 1 z hz.le]
      exact (show Injective (A : Ambient d → Ambient d) from A.injective).mem_set_image.trans ham
    · have neigh : ∀ᶠ z : ℝ × V in 𝓝 ((1,0) : ℝ × V), 7/8 < z.1 :=
        continuous_fst.continuousAt (Ioi_mem_nhds (by norm_num))
      filter_upwards [neigh,B.germs.right_side] with z hz ham
      rw [J.far 1 z hz.le]; exact ham
  let E : MaterialBridgeChart near far profile V :=
    ⟨B.nearPoint,B.farPoint,J.tube 1,germs,C,S',hleft,hright,sourceFaces,W',by
      change H.charts.chart '' H.pieces.tube=_
      rw [H.chart_eq,H.tube_eq,B.tube_shape],by
      change H.charts.chart '' (H.pieces.left∩H.pieces.tube)=_
      rw [H.chart_eq,H.near_eq,H.tube_eq,B.near_shape],by
      change H.charts.chart '' (H.pieces.right∩H.pieces.tube)=_
      rw [H.chart_eq,H.far_eq,H.tube_eq,B.far_shape]⟩
  refine ⟨⟨path,near,far,rfl,rfl,?_,fillR.symm,?_,E⟩⟩
  · simpa [path,A] using fillL.symm
  · rw [fillL,fillR,show (I : Ambient d → Ambient d)=id from rfl,image_id]
    exact J.separated
end ExtendibilityPaper.SectionNine.BridgeFrame
