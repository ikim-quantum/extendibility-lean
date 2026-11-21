import ExtendibilityPaper.SectionNine.BridgeFrameRadiusProfile

/-! Smooth radial changes of the transverse coordinates. They compare
different axial tapers, preserving all material points and both attached
physical annuli. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]

def radialScale (u : ℝ → ℝ) (z : ℝ × V) : ℝ × V := (z.1,u z.1 • z.2)

def axialScale (u : ℝ→ℝ) (hu : ContDiff ℝ ∞ u) (hp : ∀ s, 0<u s) :
    (ℝ × V) ≃ₘ[ℝ] (ℝ × V) where
  toFun := radialScale u
  invFun := radialScale (fun s => (u s)⁻¹)
  left_inv z := Prod.ext rfl (by change (u z.1)⁻¹ • u z.1 • z.2=z.2; rw [inv_smul_smul₀ (hp _).ne'])
  right_inv z := Prod.ext rfl (by change u z.1 • (u z.1)⁻¹ • z.2=z.2; rw [smul_inv_smul₀ (hp _).ne'])
  contMDiff_toFun := (contDiff_fst.prodMk ((hu.comp contDiff_fst).smul contDiff_snd)).contMDiff
  contMDiff_invFun := (contDiff_fst.prodMk (((hu.inv (fun s => (hp s).ne')).comp contDiff_fst).smul contDiff_snd)).contMDiff

theorem radialScale_compress (u : ℝ→ℝ) (k : ℝ) (z : ℝ × V) :
    radialScale u (compress k z)=compress k (radialScale u z) :=
  Prod.ext rfl (smul_comm _ _ _)

private theorem regular_change {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (g : E→X) (hg : ContDiff ℝ ∞ g)
    (F : E ≃ₘ[ℝ] E) (x : E) (hr : (fderiv ℝ g (F x)).IsInvertible) :
    (fderiv ℝ (g ∘ F) x).IsInvertible := by
  obtain ⟨B,hB⟩ := hr
  let D := F.mfderivToContinuousLinearEquiv (by simp) x
  have hD : D.toContinuousLinearMap=fderiv ℝ F x := by change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) F x=_; rw [mfderiv_eq_fderiv]; rfl
  exact ⟨D.trans B,by rw [fderiv_comp x (hg.differentiable (by simp) _) (F.contDiff.differentiable (by simp) _),←hB,←hD]; rfl⟩

private def changeSheet {d : ℕ} {g : ℝ × V→Ambient d} {F C : Set (Ambient d)} (P : LabelledPortSheet g F C)
    (hg : ContDiff ℝ ∞ g) (u : ℝ→ℝ) (hu : ContDiff ℝ ∞ u) (hp : ∀ s, 0<u s) :
    LabelledPortSheet (g ∘ (axialScale u hu hp).symm) F C := by
  let A := (axialScale (V:=V) u hu hp).symm
  exact { sheet := A ⁻¹' P.sheet
          compact := A.toHomeomorph.isCompact_preimage.mpr P.compact
          embedded := fun x hx y hy h => A.injective (P.embedded hx hy h)
          regular := fun x hx => regular_change g hg A x (P.regular _ hx)
          fiberwise := fun k hk x hx => by
            change radialScale (fun s => (u s)⁻¹) (compress k x)∈P.sheet
            rw [radialScale_compress]; exact P.fiberwise k hk hx
          inside := by rintro _ ⟨z,hz,rfl⟩; exact P.inside (mem_image_of_mem _ hz)
          heights := P.heights
          model := A ⁻¹' P.model
          open_model := P.open_model.preimage A.continuous
          sheet_in_model := preimage_mono P.sheet_in_model
          side := fun z hz => P.side _ hz }

variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f : ImmersedRegion d M N} {a b : MarkedAnnularEnd f} {P Q : MaterialTubeProfile}

/-- Retaper both faces and the body by one smooth positive axial change
of scale. The physical immersion and its material marks are identical. -/
theorem MaterialBridgeChart.reprofile (B : MaterialBridgeChart a b P V) (u : ℝ→ℝ) (hu : ContDiff ℝ ∞ u)
    (hp : ∀ s, 0<u s)
    (shape : radialScale (V:=V) u '' radialMaterialSet P.crossSection=radialMaterialSet Q.crossSection)
    (near : radialScale (V:=V) u '' radialMaterialSet P.nearFace=radialMaterialSet Q.nearFace)
    (far : radialScale (V:=V) u '' radialMaterialSet P.farFace=radialMaterialSet Q.farFace) :
    Nonempty (MaterialBridgeChart a b Q V) := by
  let A := axialScale (V:=V) u hu hp
  let g := B.tubeMap
  let l := g ∘ A.symm
  let C := B.charts
  let S := B.pieces
  let W := B.full
  have dA (E : (ℝ × V) ≃ₘ[ℝ] (ℝ × V)) (x : ℝ × V) : Injective (fderiv ℝ E x) := by
    have he : (E.mfderivToContinuousLinearEquiv (by simp) x).toContinuousLinearMap=fderiv ℝ E x := by
      change mfderiv 𝓘(ℝ,ℝ × V) 𝓘(ℝ,ℝ × V) E x=_; rw [mfderiv_eq_fderiv]; rfl
    rw [←he]; exact (E.mfderivToContinuousLinearEquiv (by simp) x).injective
  let C' : HandleCharts (d:=d) M V := { C with
    chart := A ∘ C.chart
    smooth_chart := A.contMDiff.comp_contMDiffOn C.smooth_chart
    regular_chart := fun x hx => by
      rw [mfderiv_comp x (A.contMDiff.mdifferentiableAt (by simp))
        (((C.smooth_chart x hx).contMDiffAt (C.open_neck.mem_nhds hx)).mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
      exact (dA A _).comp (C.regular_chart x hx) }
  let S' : HandlePieces f C' := { S with
    continuous_tube := A.continuous.comp_continuousOn S.continuous_tube
    tube_chart := A.injective.injOn.comp S.tube_chart (mapsTo_univ ..) }
  have faces : HandleFaces S' := ⟨B.faces.cover,fun x hx => ⟨A.continuous.continuousAt.comp (B.faces.near x hx).1,(B.faces.near x hx).2⟩,
    fun x hx => ⟨A.continuous.continuousAt.comp (B.faces.far x hx).1,(B.faces.far x hx).2⟩⟩
  have axis (s : ℝ) : A.symm (s,0)=(s,0) := Prod.ext rfl (smul_zero _)
  have germs : MaterialTubeGerms l (a.profile B.nearPoint) (b.profile B.farPoint) := by
    refine ⟨B.germs.smooth.comp A.symm.contDiff,fun s hs => regular_change g B.germs.smooth A.symm (s,0) (by rw [axis]; exact B.germs.regular s hs),?_,?_,?_,?_⟩
    · exact (congrArg g (axis 0)).trans B.germs.left_mark
    · exact (congrArg g (axis 1)).trans B.germs.right_mark
    · have hc : Tendsto A.symm (𝓝 0) (𝓝 0) := by
        have h : Tendsto A.symm (𝓝 (0:ℝ × V)) (𝓝 (A.symm 0)) := A.symm.continuous.continuousAt
        rwa [show A.symm 0=0 from axis 0] at h
      exact hc.eventually B.germs.left_side
    · have hc : Tendsto A.symm (𝓝 (1,0)) (𝓝 (1,0)) := by
        have h : Tendsto A.symm (𝓝 ((1,0):ℝ × V)) (𝓝 (A.symm (1,0))) := A.symm.continuous.continuousAt
        rwa [axis] at h
      exact hc.eventually B.germs.right_side
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn (show (Icc (0:ℝ) 1).Nonempty from ⟨0,le_rfl,zero_le_one⟩) hu.continuous.continuousOn
  let W' : FullHandleCharts S' l a.outer.image b.outer.image := by
    refine ⟨fun x hx => ?_,fun k hk hpos x hx => ?_,u s * max 0 W.bound,fun x hx => ?_,
      changeSheet W.near B.germs.smooth u hu hp,changeSheet W.far B.germs.smooth u hu hp,fun x hx => ?_,fun x hx => ?_⟩
    · change f.map x=g (A.symm (A (C.chart x))); rw [A.symm_apply_apply]; exact W.material _ hx
    · rw [show l=g ∘ A.symm from rfl,fderiv_comp _ (B.germs.smooth.differentiable (by simp) _) (A.symm.contDiff.differentiable (by simp) _)]
      have he : A.symm (compress k (C'.chart x))=compress k (C.chart x) := by
        change radialScale (fun s => (u s)⁻¹) (compress k (A (C.chart x)))=_
        rw [radialScale_compress,show radialScale (fun s => (u s)⁻¹) (A (C.chart x))=C.chart x from A.symm_apply_apply _]
      rw [he]; exact (W.regular k hk hpos x hx).comp (dA _ _)
    · refine ⟨(W.width _ hx).1,?_⟩
      change ‖u (C.chart x).1 • (C.chart x).2‖≤_
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hp _)]
      exact mul_le_mul (hmax (W.width _ hx).1) ((W.width _ hx).2.trans (le_max_right ..)) (norm_nonneg _) (hp _).le
    · change A.symm (A (C.chart x))∈W.near.sheet; rw [A.symm_apply_apply]; exact W.near_overlap hx
    · change A.symm (A (C.chart x))∈W.far.sheet; rw [A.symm_apply_apply]; exact W.far_overlap hx
  refine ⟨⟨B.nearPoint,B.farPoint,l,germs,C',S',B.near_source,B.far_source,faces,W',?_,?_,?_⟩⟩
  · change (radialScale u ∘ B.charts.chart) '' B.pieces.tube=_; rw [image_comp,B.tube_shape,shape]
  · change (radialScale u ∘ B.charts.chart) '' (B.pieces.left∩B.pieces.tube)=_; rw [image_comp,B.near_shape,near]
  · change (radialScale u ∘ B.charts.chart) '' (B.pieces.right∩B.pieces.tube)=_; rw [image_comp,B.far_shape,far]

end ExtendibilityPaper.SectionNine.BridgeFrame
