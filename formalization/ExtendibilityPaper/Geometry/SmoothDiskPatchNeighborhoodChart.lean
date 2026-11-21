import ExtendibilityPaper.Geometry.SmoothDiskStereographicNormalChart
import ExtendibilityPaper.Geometry.SmoothDiskTamePatches

/-!
# A genuine metric neighborhood inside the global hemisphere normal chart

Compactness gives a positive, shape-dependent radius whose whole closed
metric neighborhood lies in a bounded part of the actual stereographic
normal chart. This is a qualitative topology radius, not a replacement for
any uniform tame scale. The metric neighborhood is not identified with a
coordinate product.
-/

noncomputable section
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
  (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖=1)
  {R : ℝ} (hR : 0<R)
  (hc : F.toImmersedRegion.CurvatureBound normal R)
  (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal) (univ ×ˢ Ioo (-R) R))

include hR in
private theorem bounded_box_subset_source :
    ball (0 : normalHyperplane n) 2 ×ˢ Ioo (-R/2) (R/2) ⊆
      (F.stereographicNormalChart normal n hn hc hTube).source := by
  intro p hp
  exact ⟨mem_univ _,by constructor <;> linarith [hp.2.1,hp.2.2]⟩

include hR in
/-- The entire closed hemisphere, including its equator, lies in the
interior of a bounded stereographic normal-coordinate box. -/
theorem hemisphere_subset_bounded_normal_image :
    F.boundaryMap '' {x : Boundary d | 0≤⟪n,x.val⟫_ℝ} ⊆
      F.stereographicNormalMap normal n hn ''
        (ball (0 : normalHyperplane n) 2 ×ˢ Ioo (-R/2) (R/2)) := by
  rw [← F.image_stereographicBoundaryParam_closedBall n hn]
  rintro z ⟨v,hv,rfl⟩
  refine ⟨(v,0),⟨?_,by constructor <;> linarith⟩,?_⟩
  · exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hv).trans_lt (by norm_num))
  · simp only [stereographicNormalMap,zero_smul,add_zero]

include hR hc hTube in
/-- The bounded normal-coordinate image is genuinely open in ambient space. -/
theorem isOpen_bounded_stereographicNormal_image :
    IsOpen (F.stereographicNormalMap normal n hn ''
      (ball (0 : normalHyperplane n) 2 ×ˢ Ioo (-R/2) (R/2))) :=
  (F.stereographicNormalChart normal n hn hc hTube).isOpen_image_of_subset_source
    (isOpen_ball.prod isOpen_Ioo) (F.bounded_box_subset_source normal n hn hR hc hTube)

include hR hc hTube in
/-- One positive metric radius works simultaneously over the compact patch.
The conclusion is containment in the literal coordinate-map image. -/
theorem exists_closed_hemisphere_neighborhood_in_normal_image :
    ∃ ε, 0<ε ∧ ε<R ∧
      cthickening ε (F.boundaryMap '' {x : Boundary d | 0≤⟪n,x.val⟫_ℝ}) ⊆
        F.stereographicNormalMap normal n hn ''
          (ball (0 : normalHyperplane n) 2 ×ˢ Ioo (-R/2) (R/2)) := by
  have hK : IsCompact (F.boundaryMap '' {x : Boundary d | 0≤⟪n,x.val⟫_ℝ}) := by
    rw [← F.image_stereographicBoundaryParam_closedBall n hn]
    exact (isCompact_closedBall _ _).image (F.contDiff_stereographicBoundaryParam n hn).continuous
  obtain ⟨δ,hδ,hcontain⟩ := hK.exists_cthickening_subset_open
    (F.isOpen_bounded_stereographicNormal_image normal n hn hR hc hTube)
    (F.hemisphere_subset_bounded_normal_image normal n hn hR)
  refine ⟨min δ (R/2),lt_min hδ (half_pos hR),?_,?_⟩
  · exact (min_le_right _ _).trans_lt (half_lt_self hR)
  · exact (cthickening_mono (min_le_left _ _) _).trans hcontain

include hR in
/-- Every point of a whole closed metric neighborhood has the actual
canonical chart inverse, with explicit bounded horizontal and vertical coordinates. -/
theorem exists_closed_hemisphere_neighborhood_chart_inverse :
    ∃ ε, 0<ε ∧ ε<R ∧ ∀ z ∈
      cthickening ε (F.boundaryMap '' {x : Boundary d | 0≤⟪n,x.val⟫_ℝ}),
      z ∈ (F.stereographicNormalChart normal n hn hc hTube).target ∧
      ‖((F.stereographicNormalChart normal n hn hc hTube).symm z).1‖<2 ∧
      |((F.stereographicNormalChart normal n hn hc hTube).symm z).2|<R/2 ∧
      F.stereographicNormalMap normal n hn
        ((F.stereographicNormalChart normal n hn hc hTube).symm z)=z := by
  obtain ⟨ε,hε,hεR,hcontain⟩ :=
    F.exists_closed_hemisphere_neighborhood_in_normal_image normal n hn hR hc hTube
  refine ⟨ε,hε,hεR,?_⟩
  intro z hz
  obtain ⟨p,hp,he⟩ := hcontain hz
  let e := F.stereographicNormalChart normal n hn hc hTube
  have hs : p ∈ e.source := F.bounded_box_subset_source normal n hn hR hc hTube hp
  have he' : e p=z := he
  have hz' : z ∈ e.target := he' ▸ e.map_source hs
  have hi : e.symm z=p := by rw [← he']; exact e.left_inv hs
  refine ⟨hz',?_,?_,e.right_inv hz'⟩
  · change ‖(e.symm z).1‖<2
    rw [hi]
    exact mem_ball_zero_iff.mp hp.1
  · change |(e.symm z).2|<R/2
    rw [hi]
    exact abs_lt.mpr ⟨by linarith [hp.2.1],hp.2.2⟩

section CoordinatePatches
variable (i : Fin d)

include hR hc hTube in
/-- The actual upper patch has a whole closed metric neighborhood covered
by the corresponding global stereographic normal chart. -/
theorem exists_upperPatch_neighborhood_in_normal_image :
    ∃ ε, 0<ε ∧ ε<R ∧ cthickening ε (F.upperPatch i) ⊆
      F.stereographicNormalMap normal (EuclideanSpace.single i (1:ℝ)) (by simp) ''
        (ball (0 : coordinateHyperplane i) 2 ×ˢ Ioo (-R/2) (R/2)) := by
  have he : F.upperPatch i = F.boundaryMap ''
      {x : Boundary d | 0≤⟪EuclideanSpace.single i (1:ℝ),x.val⟫_ℝ} := by
    ext x
    simp [upperPatch,upperHemisphere,EuclideanSpace.inner_single_left]
  rw [he]
  exact F.exists_closed_hemisphere_neighborhood_in_normal_image normal
    (EuclideanSpace.single i (1:ℝ)) (by simp) hR hc hTube

include hR hc hTube in
/-- The lower patch uses the opposite pole of the same actual normal chart. -/
theorem exists_lowerPatch_neighborhood_in_normal_image :
    ∃ ε, 0<ε ∧ ε<R ∧ cthickening ε (F.lowerPatch i) ⊆
      F.stereographicNormalMap normal (-EuclideanSpace.single i (1:ℝ)) (by simp) ''
        (ball (0 : normalHyperplane (-EuclideanSpace.single i (1:ℝ))) 2 ×ˢ Ioo (-R/2) (R/2)) := by
  have he : F.lowerPatch i = F.boundaryMap ''
      {x : Boundary d | 0≤⟪-EuclideanSpace.single i (1:ℝ),x.val⟫_ℝ} := by
    ext x
    simp [lowerPatch,lowerHemisphere,EuclideanSpace.inner_single_left]
  rw [he]
  exact F.exists_closed_hemisphere_neighborhood_in_normal_image normal
    (-EuclideanSpace.single i (1:ℝ)) (by simp) hR hc hTube

end CoordinatePatches

open Lean Elab Command in
run_cmd do
  for decl in #[``hemisphere_subset_bounded_normal_image,
      ``isOpen_bounded_stereographicNormal_image,
      ``exists_closed_hemisphere_neighborhood_in_normal_image,
      ``exists_closed_hemisphere_neighborhood_chart_inverse,
      ``exists_upperPatch_neighborhood_in_normal_image,
      ``exists_lowerPatch_neighborhood_in_normal_image] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
