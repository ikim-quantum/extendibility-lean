import ExtendibilityPaper.SectionNine.BridgeFrameChartTransport
import ExtendibilityPaper.SectionNine.BridgeFrameTrackedFull

/-! A material construction chart records the *original* marked annuli,
their filled balls, the actual compact tube, and its common rounded rim
model, before any deformation or narrowing. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]

/-- A common rotation-invariant material profile accommodates a rounded
attachment rim as well as arbitrary tube radii along the core. -/
structure MaterialTubeProfile where
  crossSection : Set (ℝ × ℝ)
  nearFace : Set (ℝ × ℝ)
  farFace : Set (ℝ × ℝ)

def radialMaterialSet (S : Set (ℝ × ℝ)) : Set (ℝ × V) := {u | (u.1,‖u.2‖)∈S}

theorem radial_reframe (R : V ≃ₗᵢ[ℝ] V) (S : Set (ℝ × ℝ)) :
    (transverseCoordinates R).symm '' radialMaterialSet S=radialMaterialSet S := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    change (y.1,‖R.symm y.2‖)∈S
    rw [R.symm.norm_map]; exact hy
  · intro hz
    refine ⟨transverseCoordinates R z,?_,(transverseCoordinates R).symm_apply_apply _⟩
    change (z.1,‖R z.2‖)∈S
    rw [R.norm_map]; exact hz

structure MaterialBridgeChart {f : ImmersedRegion d M N} (a b : MarkedAnnularEnd f)
    (profile : MaterialTubeProfile) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] where
  nearPoint : RoundBall.Boundary d
  farPoint : RoundBall.Boundary d
  tubeMap : ℝ × V → Ambient d
  germs : MaterialTubeGerms tubeMap (a.profile nearPoint) (b.profile farPoint)
  charts : HandleCharts (d:=d) M V
  pieces : HandlePieces f charts
  near_source : pieces.left=a.source
  far_source : pieces.right=b.source
  faces : HandleFaces pieces
  full : FullHandleCharts pieces tubeMap a.outer.image b.outer.image
  tube_shape : charts.chart '' pieces.tube=radialMaterialSet profile.crossSection
  near_shape : charts.chart '' (pieces.left∩pieces.tube)=radialMaterialSet profile.nearFace
  far_shape : charts.chart '' (pieces.right∩pieces.tube)=radialMaterialSet profile.farFace

theorem marked_shell_image {f : ImmersedRegion d M N} (a : MarkedAnnularEnd f) :
    f.map '' a.source=range a.annulus.map := by
  change f.map '' range a.mark=_
  rw [←range_comp]
  exact congrArg range (funext a.physical)

variable [NormalSpace M] {f : ImmersedRegion d M N} {a b : MarkedAnnularEnd f} {profile : MaterialTubeProfile}

/-- Charts after an arbitrary ambient preparation and a transverse isometry.
Only the prepared germ radius is used when selecting the new open collars. -/
theorem MaterialBridgeChart.refine (B : MaterialBridgeChart a b profile V) (A : Ambient d ≃ₘ[ℝ] Ambient d)
    (R : V ≃ₗᵢ[ℝ] V) (r : ℝ) (hr : 0<r) :
    Nonempty (RefinedMaterialCharts (B.pieces.move A R) (A ∘ B.tubeMap ∘ transverseCoordinates R)
      (A '' a.outer.image) (A '' b.outer.image) r) :=
  refine_material_charts (B.faces.move A R) (B.full.move B.germs.smooth A R) r hr

theorem MaterialBridgeChart.shape_after_move (B : MaterialBridgeChart a b profile V) (A : Ambient d ≃ₘ[ℝ] Ambient d)
    (R : V ≃ₗᵢ[ℝ] V) (r : ℝ) (H : RefinedMaterialCharts (B.pieces.move A R)
      (A ∘ B.tubeMap ∘ transverseCoordinates R) (A '' a.outer.image) (A '' b.outer.image) r) :
    H.charts.chart '' H.pieces.tube=radialMaterialSet profile.crossSection ∧
    H.charts.chart '' (H.pieces.left∩H.pieces.tube)=radialMaterialSet profile.nearFace ∧
    H.charts.chart '' (H.pieces.right∩H.pieces.tube)=radialMaterialSet profile.farFace := by
  have move (Z : Set M) (S : Set (ℝ × ℝ)) (hz : B.charts.chart '' Z=radialMaterialSet S) :
      (B.charts.reframe R).chart '' Z=radialMaterialSet S := by
    change ((transverseCoordinates R).symm ∘ B.charts.chart) '' Z=_
    rw [image_comp,hz,radial_reframe]
  rw [H.chart_eq,H.tube_eq,H.near_eq,H.far_eq]
  exact ⟨move _ _ B.tube_shape,move _ _ B.near_shape,move _ _ B.far_shape⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
