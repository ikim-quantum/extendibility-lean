import ExtendibilityPaper.Geometry.SmoothHoledBallTameness
import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelCurvature
import ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation
import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube

/-! # Common geometry for actual moving smooth holed balls

An actual ambient smooth family transports the hole defining function. Fixing
the exterior of the original ball keeps the entire hole inside that ball.
Compactness supplies the closed moving boundary's uniform separation.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall
open SmoothDiffeomorphTransportedLevel
variable {d : ℕ} [NeZero d]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable (H : P → Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
variable (g : Ambient d → ℝ)
variable (hH : ContDiff ℝ ∞ (fun p : P×Ambient d => H p.1 p.2))
variable (hg : ContDiff ℝ ∞ g) {K : Set P} (hK : IsCompact K)
variable {w L : ℝ} {c : Ambient d} (hL : 0<L)
variable (hhole : {z | g z≤w} ⊆ ball c L)
variable (hreg : ∀ z, g z=w → 0<‖fderiv ℝ g z‖)
variable (hfix : ∀ t∈K, ∀ z, z∉ball c L → H t z=z)

include hg hhole in
omit [NeZero d] in
theorem isCompact_initialHole : IsCompact {z | g z≤w} :=
  (isCompact_closedBall c L).of_isClosed_subset
    (isClosed_le hg.continuous continuous_const) (hhole.trans ball_subset_closedBall)

include hg hhole in
omit [NeZero d] in
theorem isCompact_initialLevel : IsCompact {z | g z=w} :=
  (isCompact_initialHole g hg hhole).of_isClosed_subset
    (isClosed_eq hg.continuous continuous_const) (fun _ hz => hz.le)

include hhole hfix in
omit [NeZero d] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The actual moved hole remains inside the same original outer ball. -/
theorem hole_subset_ball (t : P) (ht : t∈K) :
    {z | function H g t z≤w} ⊆ ball c L := by
  rw [sublevel_eq_image]
  rintro _ ⟨z,hz,rfl⟩
  exact (CompactSupportedFamilySeparation.ball_mem_iff_of_fixed
    (H t).toHomeomorph c L (hfix t ht) z).mpr (hhole hz)

include hg hreg in
omit [NeZero d] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- Regularity is proved for each literal moved level. -/
theorem level_regular (t : P) (z : {z : Ambient d | function H g t z=w}) :
    0<‖fderiv ℝ (function H g t) z.val‖ :=
  regular_level H g hg hreg t z.val z.property

include hH hg hK hL hhole hfix in
omit [NeZero d] [FiniteDimensional ℝ P] in
/-- A single positive separation from the outer sphere is derived for all
moving inner boundary points, before any normal-tube radius is selected. -/
theorem exists_uniform_level_separation :
    ∃ r : ℝ, 0<r ∧ r≤L ∧ ∀ t∈K,
      {z | function H g t z=w} ⊆ closedBall c (L-2*r) := by
  obtain ⟨r,hr,hrL,hsep⟩ := CompactSupportedFamilySeparation.exists_uniform_image_margin
    (fun t => (H t).toHomeomorph) hK (isCompact_initialHole g hg hhole)
    hH.continuous.continuousOn c hL hhole hfix
  refine ⟨r,hr,hrL,?_⟩
  intro t ht
  rw [level_eq_image]
  exact (image_mono (show {z | g z=w} ⊆ {z | g z≤w} from fun _ hz => hz.le)).trans (hsep t ht)

include hH hg hK hL hhole hreg hfix in
/-- A common positive tame radius is constructed for the actual moving
holed balls. Neither moving normals, tube widths, nor inward collars are
assumed. The radius may depend on this compact geometric family. -/
theorem exists_uniform_tame_radius :
    ∃ r : ℝ, 0<r ∧ r≤L ∧ ∀ t, ∀ ht : t∈K,
      letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
        (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
      letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
        (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
      (SmoothHoledBall.immersedRegion (contDiff_function H g hg t) hL
        (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)).IsTame r := by
  obtain ⟨s,hs,hsL,hsep⟩ := exists_uniform_level_separation H g hH hg hK hL hhole hfix
  obtain ⟨b,hb,hbs,htube⟩ :=
    SmoothDiffeomorphMovingLevelTube.exists_uniform_currentLevel_normalMap_le
      H g w hH hg hK (isCompact_initialLevel g hg hhole) hreg hs
  obtain ⟨r,hr,hrb,hcurv⟩ := exists_uniform_curvatureRadius_le
    H g hH hg hK (isCompact_initialLevel g hg hhole) hreg hb
  have hrs : r≤s := hrb.trans hbs
  have hrL : r≤L := hrs.trans hsL
  refine ⟨r,hr,hrL,?_⟩
  intro t ht
  let := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  let := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  apply SmoothHoledBall.isTame_of_normal_fderiv_bound (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t) hr hrL
  · exact (hsep t ht).trans (closedBall_subset_closedBall (by linarith))
  · apply (htube t ht).mono
    intro p hp
    exact ⟨hp.1,by constructor <;> linarith [hp.2.1,hp.2.2]⟩
  · exact hcurv t ht

end ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.isCompact_initialHole,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.isCompact_initialLevel,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.hole_subset_ball,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.level_regular,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.exists_uniform_level_separation,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.exists_uniform_tame_radius] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
