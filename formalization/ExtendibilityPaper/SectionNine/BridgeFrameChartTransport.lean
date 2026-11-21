import ExtendibilityPaper.SectionNine.BridgeFrameChartRefinement
import ExtendibilityPaper.SectionNine.BridgeFramePreparedPorts

/-! Transport of the full-width material chart under the preparatory
ambient motion and the single transverse reparametrization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

@[simp] theorem transverse_compress (R : V ≃ₗᵢ[ℝ] V) (k : ℝ) (z : ℝ × V) :
    transverseCoordinates R (compress k z)=compress k (transverseCoordinates R z) := by
  ext <;> simp [compress,transverseCoordinates]

def HandleCharts.reframe (C : HandleCharts (d:=d) M V) (R : V ≃ₗᵢ[ℝ] V) : HandleCharts (d:=d) M V :=
  let T := (transverseCoordinates R).symm
  { C with
    chart := T ∘ C.chart
    smooth_chart := T.contDiff.contMDiff.comp_contMDiffOn C.smooth_chart
    regular_chart := fun x hx => by
      rw [mfderiv_comp x ((show ContDiff ℝ ∞ T from T.contDiff).contMDiff.mdifferentiableAt (by simp))
        (((C.smooth_chart x hx).contMDiffAt (C.open_neck.mem_nhds hx)).mdifferentiableAt (by simp)),
        mfderiv_eq_fderiv]
      change Injective ((fderiv ℝ T (C.chart x)).comp (mfderiv (𝓡∂ d) 𝓘(ℝ,ℝ × V) C.chart x))
      rw [show fderiv ℝ T (C.chart x)=T.toContinuousLinearMap from T.toContinuousLinearMap.hasFDerivAt.fderiv]
      exact T.injective.comp (C.regular_chart x hx) }

def HandlePieces.move {f : ImmersedRegion d M N} {C : HandleCharts (d:=d) M V} (S : HandlePieces f C)
    (A : Ambient d ≃ₘ[ℝ] Ambient d) (R : V ≃ₗᵢ[ℝ] V) :
    HandlePieces (f.postcompose A) (C.reframe R) :=
  { S with
    continuous_tube := (transverseCoordinates R).symm.continuous.comp_continuousOn S.continuous_tube
    left_embedded := A.injective.injOn.comp S.left_embedded (mapsTo_univ ..)
    right_embedded := A.injective.injOn.comp S.right_embedded (mapsTo_univ ..)
    tube_chart := (transverseCoordinates R).symm.injective.injOn.comp S.tube_chart (mapsTo_univ ..) }

theorem HandleFaces.move {f : ImmersedRegion d M N} {C : HandleCharts (d:=d) M V} {S : HandlePieces f C}
    (Z : HandleFaces S) (A : Ambient d ≃ₘ[ℝ] Ambient d) (R : V ≃ₗᵢ[ℝ] V) : HandleFaces (S.move A R) where
  cover := Z.cover
  near x hx := ⟨(transverseCoordinates R).symm.continuous.continuousAt.comp (Z.near _ hx).1,(Z.near _ hx).2⟩
  far x hx := ⟨(transverseCoordinates R).symm.continuous.continuousAt.comp (Z.far _ hx).1,(Z.far _ hx).2⟩

private theorem physical_derivative {g : ℝ × V → Ambient d} (hg : ContDiff ℝ ∞ g)
    (A : Ambient d ≃ₘ[ℝ] Ambient d) (T : (ℝ × V) ≃L[ℝ] (ℝ × V)) (x : ℝ × V) :
    fderiv ℝ (A ∘ g ∘ T) x=(fderiv ℝ A (g (T x))).comp ((fderiv ℝ g (T x)).comp T.toContinuousLinearMap) := by
  rw [fderiv_comp _ (A.contDiff.differentiable (by simp) _) ((hg.comp T.contDiff).differentiable (by simp) _),
    fderiv_comp _ (hg.differentiable (by simp) _) T.differentiableAt,show fderiv ℝ T x=T.toContinuousLinearMap from T.toContinuousLinearMap.hasFDerivAt.fderiv]
  rfl

private theorem physical_frame (A : Ambient d ≃ₘ[ℝ] Ambient d) (x : Ambient d) :
    (A.mfderivToContinuousLinearEquiv (by simp) x).toContinuousLinearMap=fderiv ℝ A x := by
  change mfderiv (𝓡 d) (𝓡 d) A x=_
  rw [mfderiv_eq_fderiv]; rfl

theorem regular_reframed {g : ℝ × V → Ambient d} (hg : ContDiff ℝ ∞ g)
    (A : Ambient d ≃ₘ[ℝ] Ambient d) (T : (ℝ × V) ≃L[ℝ] (ℝ × V)) (x : ℝ × V)
    (hreg : (fderiv ℝ g (T x)).IsInvertible) : (fderiv ℝ (A ∘ g ∘ T) x).IsInvertible := by
  obtain ⟨E,he⟩ := hreg
  exact ⟨(T.trans E).trans (A.mfderivToContinuousLinearEquiv (by simp) _),by
    rw [physical_derivative hg,←he,←physical_frame]; rfl⟩

def LabelledPortSheet.move {g : ℝ × V → Ambient d} {F Cap : Set (Ambient d)} (P : LabelledPortSheet g F Cap)
    (hg : ContDiff ℝ ∞ g) (A : Ambient d ≃ₘ[ℝ] Ambient d) (R : V ≃ₗᵢ[ℝ] V) :
    LabelledPortSheet (A ∘ g ∘ transverseCoordinates R) (A '' F) (A '' Cap) :=
  let T := transverseCoordinates R
  { sheet := T ⁻¹' P.sheet
    compact := T.toHomeomorph.isCompact_preimage.mpr P.compact
    embedded := fun x hx y hy hh => T.injective (P.embedded hx hy (A.injective hh))
    regular := fun x hx => regular_reframed hg A T x (P.regular _ hx)
    fiberwise := fun k hk x hx => by change T (compress k x)∈P.sheet; rw [transverse_compress]; exact P.fiberwise _ hk hx
    inside := by
      rintro _ ⟨z,hz,rfl⟩
      change A (g (T z))∈interior (A.toHomeomorph '' F)
      rw [←A.toHomeomorph.image_interior]
      exact mem_image_of_mem _ (P.inside (mem_image_of_mem _ hz))
    heights := P.heights
    model := T ⁻¹' P.model
    open_model := P.open_model.preimage T.continuous
    sheet_in_model := preimage_mono P.sheet_in_model
    side := fun z hz => A.injective.mem_set_image.trans (P.side (T z) hz) }

private def renameCap {g : ℝ × V → Ambient d} {F C D : Set (Ambient d)} (L : LabelledPortSheet g F D)
    (h : C=D) : LabelledPortSheet g F C :=
  { L with side := fun x hx => h ▸ L.side x hx }

def FullHandleCharts.move {f : ImmersedRegion d M N} {C : HandleCharts (d:=d) M V} {S : HandlePieces f C}
    {g : ℝ × V → Ambient d} {F D : Set (Ambient d)} (W : FullHandleCharts S g F D)
    (hg : ContDiff ℝ ∞ g) (A : Ambient d ≃ₘ[ℝ] Ambient d) (R : V ≃ₗᵢ[ℝ] V) :
    FullHandleCharts (S.move A R) (A ∘ g ∘ transverseCoordinates R) (A '' F) (A '' D) := by
  let T := transverseCoordinates R
  have hl : (f.postcompose A).map '' (S.move A R).left=A '' (f.map '' S.left)  := image_comp (A : Ambient d → Ambient d) (f.map : M → Ambient d) S.left
  have hr : (f.postcompose A).map '' (S.move A R).right=A '' (f.map '' S.right)  := image_comp (A : Ambient d → Ambient d) (f.map : M → Ambient d) S.right
  let L := W.near.move hg A R
  let B := W.far.move hg A R
  refine ⟨?_,?_,W.bound,?_,renameCap L hl,renameCap B hr,?_,?_⟩
  · intro x hx
    change A (f.map x)=A (g (T (T.symm (C.chart x))))
    rw [T.apply_symm_apply,W.material _ hx]
  · intro k hk hp x hx
    rw [physical_derivative hg]
    have ht : transverseCoordinates R (compress k ((C.reframe R).chart x))=compress k (C.chart x) := by
      change T (compress k (T.symm _))=_
      rw [transverse_compress,T.apply_symm_apply]
    rw [ht,←physical_frame]
    exact (A.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      ((W.regular k hk hp x hx).comp T.injective)
  · intro x hx
    exact ⟨(W.width _ hx).1,by change ‖R.symm (C.chart x).2‖≤_; rw [R.symm.norm_map]; exact (W.width _ hx).2⟩
  · intro x hx
    change T (T.symm (C.chart x))∈W.near.sheet
    rw [T.apply_symm_apply]; exact W.near_overlap hx
  · intro x hx
    change T (T.symm (C.chart x))∈W.far.sheet
    rw [T.apply_symm_apply]; exact W.far_overlap hx

end ExtendibilityPaper.SectionNine.BridgeFrame
