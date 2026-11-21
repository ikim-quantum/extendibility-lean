import ExtendibilityPaper.Geometry.RoundedCylinderDiskProjection
import ExtendibilityPaper.Geometry.RoundedLensBoundaryComparison
import ExtendibilityPaper.Geometry.SmoothedRoundedLensDiskDiffeomorph

/-! # The actual comparison map for the smoothed rounded sphere

The two actual radial boundary projections are followed by the raw shared-base
coordinate change on the upper disk. Their literal gluing preserves the closed
hemispheres and fixes the equator, with an explicit homotopy to the identity.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped unitInterval NNReal ContDiff
namespace ExtendibilityPaper.Geometry
open MicroRecipe
variable {d : ℕ} {η b : ℝ} (hη : 0 < η) (hηsmall : η ≤ 1/8) (hb : 4*η ≤ b)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))

def roundedLensUpperDiskComparison : C(ClosedDisk (Ambient d), ClosedDisk (Ambient d)) :=
  ⟨fun x => rawDiskReparametrization f g hf hg hfg (roundedCylinderUpperProjection hη hηsmall hb x),
    (rawDiskReparametrization f g hf hg hfg).continuous.comp
      (roundedCylinderUpperProjection hη hηsmall hb).continuous⟩

theorem roundedLensUpperDiskComparison_fixes_rim (x : ClosedDisk (Ambient d)) (hx : ‖x.val‖=1) :
    roundedLensUpperDiskComparison hη hηsmall hb f g hf hg hfg x = x := by
  change rawDiskReparametrization f g hf hg hfg (roundedCylinderUpperProjection hη hηsmall hb x) = x
  rw [roundedCylinderUpperProjection_fixes_rim hη hηsmall hb x hx]
  exact rawDiskReparametrization_fixes_rim f g hf hg hfg x hx

/-- This is the actual sphere self-map after the radial boundary
parametrization, not the earlier raw-coordinate-only comparison. -/
def roundedLensSphereComparison : C(UnitSphere (Ambient d), UnitSphere (Ambient d)) :=
  ⟨glueDiskSelfMaps (roundedCylinderLowerProjection hη hηsmall hb)
    (roundedLensUpperDiskComparison hη hηsmall hb f g hf hg hfg),
    continuous_glueDiskSelfMaps _ _ (roundedCylinderLowerProjection hη hηsmall hb).continuous
      (roundedLensUpperDiskComparison hη hηsmall hb f g hf hg hfg).continuous
      (roundedCylinderLowerProjection_fixes_rim hη hηsmall hb)
      (roundedLensUpperDiskComparison_fixes_rim hη hηsmall hb f g hf hg hfg)⟩

theorem roundedLensSphereComparison_preserves_lower :
    MapsTo (roundedLensSphereComparison hη hηsmall hb f g hf hg hfg)
      lowerHemisphere lowerHemisphere := glueDiskSelfMaps_preserves_lower _ _

theorem roundedLensSphereComparison_preserves_upper :
    MapsTo (roundedLensSphereComparison hη hηsmall hb f g hf hg hfg)
      upperHemisphere upperHemisphere :=
  glueDiskSelfMaps_preserves_upper _ _ (roundedCylinderLowerProjection_fixes_rim hη hηsmall hb)
    (roundedLensUpperDiskComparison_fixes_rim hη hηsmall hb f g hf hg hfg)

theorem roundedLensSphereComparison_fixes_equator (p : UnitSphere (Ambient d)) (hp : p.val.snd=0) :
    roundedLensSphereComparison hη hηsmall hb f g hf hg hfg p=p :=
  glueDiskSelfMaps_fixes_equator _ _ (roundedCylinderLowerProjection_fixes_rim hη hηsmall hb) p hp

def roundedLensSphereComparisonHomotopy :
    (ContinuousMap.id (UnitSphere (Ambient d))).Homotopy
      (roundedLensSphereComparison hη hηsmall hb f g hf hg hfg) :=
  glueDiskHomotopies (roundedCylinderLowerProjection hη hηsmall hb)
    (roundedLensUpperDiskComparison hη hηsmall hb f g hf hg hfg)
    (roundedCylinderLowerProjection_fixes_rim hη hηsmall hb)
    (roundedLensUpperDiskComparison_fixes_rim hη hηsmall hb f g hf hg hfg)
    (diskSelfMapHomotopy _) (diskSelfMapHomotopy _)
    (diskSelfMapHomotopy_fixes_rim _ (roundedCylinderLowerProjection_fixes_rim hη hηsmall hb))
    (diskSelfMapHomotopy_fixes_rim _
      (roundedLensUpperDiskComparison_fixes_rim hη hηsmall hb f g hf hg hfg))

theorem roundedLensSphereComparison_homotopic_id :
    (roundedLensSphereComparison hη hηsmall hb f g hf hg hfg).Homotopic (ContinuousMap.id _) :=
  ⟨(roundedLensSphereComparisonHomotopy hη hηsmall hb f g hf hg hfg).symm⟩

theorem roundedLensSphereComparisonHomotopy_fixes_equator
    (t : unitInterval) (p : UnitSphere (Ambient d)) (hp : p.val.snd=0) :
    roundedLensSphereComparisonHomotopy hη hηsmall hb f g hf hg hfg (t,p)=p :=
  glueDiskHomotopies_fixes_equator _ _ _ _ _ _ _ _ t p hp

theorem roundedLensSphereComparison_lower_sheet (p : UnitSphere (Ambient d))
    (hp : p ∈ lowerHemisphere) :
    gluedDiskSphereMap f g (roundedLensSphereComparison hη hηsmall hb f g hf hg hfg p) =
      (diskSheetBaseHomeomorph f hf (standardRoundedCylinderDiffeomorph hη hηsmall hb p.val).fst,
        diskSheetGraphHeight f hf (diskSheetBaseHomeomorph f hf
          (standardRoundedCylinderDiffeomorph hη hηsmall hb p.val).fst)) := by
  change gluedDiskSphereMap f g (glueDiskSelfMaps (roundedCylinderLowerProjection hη hηsmall hb)
    (roundedLensUpperDiskComparison hη hηsmall hb f g hf hg hfg) p) = _
  rw [glueDiskSelfMaps_lower _ _ p hp]
  change gluedDiskSphereMap f g (lowerSpherePoint
    (roundedCylinderLowerProjection hη hηsmall hb (sphereDiskProjection p)).val _) = _
  rw [gluedDiskSphereMap_lowerSpherePoint,
    ← diskSheetExtension_agrees f (roundedCylinderLowerProjection hη hηsmall hb (sphereDiskProjection p)).property,
    diskSheetExtension_eq_graph f hf]
  rw [roundedCylinderLowerProjection_apply, lowerDiskLift_projection p hp]

theorem roundedLensSphereComparison_upper_sheet (p : UnitSphere (Ambient d))
    (hp : p ∈ upperHemisphere) :
    gluedDiskSphereMap f g (roundedLensSphereComparison hη hηsmall hb f g hf hg hfg p) =
      (diskSheetBaseHomeomorph f hf (standardRoundedCylinderDiffeomorph hη hηsmall hb p.val).fst,
        diskSheetGraphHeight g hg (diskSheetBaseHomeomorph f hf
          (standardRoundedCylinderDiffeomorph hη hηsmall hb p.val).fst)) := by
  change gluedDiskSphereMap f g (glueDiskSelfMaps (roundedCylinderLowerProjection hη hηsmall hb)
    (roundedLensUpperDiskComparison hη hηsmall hb f g hf hg hfg) p) = _
  rw [glueDiskSelfMaps_upper _ _ (roundedCylinderLowerProjection_fixes_rim hη hηsmall hb)
    (roundedLensUpperDiskComparison_fixes_rim hη hηsmall hb f g hf hg hfg) p hp]
  change gluedDiskSphereMap f g (upperSpherePoint
    (rawDiskReparametrization f g hf hg hfg
      (roundedCylinderUpperProjection hη hηsmall hb (sphereDiskProjection p))).val _) = _
  rw [gluedDiskSphereMap_upperSpherePoint f g (fun x hx =>
    hfg (by simpa only [mem_sphere, dist_zero_right] using hx)),
    rawDiskReparametrization_sheet f g hf hg hfg,
    roundedCylinderUpperProjection_apply, upperDiskLift_projection p hp]

/-- The pointwise comparison required in manuscript `ggtilde`, for the
actual smooth disk parametrization and the actual hemisphere-preserving
sphere map constructed above. It includes both rounded edges and the rim. -/
theorem roundedLensSphereComparison_error {ρ : ℝ} (hρ : 0 < ρ)
    (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
      diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)
    (p : UnitSphere (Ambient d)) :
    dist (smoothedRoundedLensDiskDiffeomorph hρ f g hf hg hfg horder hη hηsmall hb p.val)
      (WithLp.toLp 2 (gluedDiskSphereMap f g
        (roundedLensSphereComparison hη hηsmall hb f g hf hg hfg p))) ≤ b+4*ρ := by
  let q := standardRoundedCylinderDiffeomorph hη hηsmall hb p.val
  let out := smoothedRoundedLensDiskDiffeomorph hρ f g hf hg hfg horder hη hηsmall hb p.val
  have hp : p.val ∈ sphere (0:WithLp 2 (Ambient d × ℝ)) 1 := by
    simpa only [mem_sphere, dist_zero_right] using p.property
  have hz : smoothedRoundedLensFunction d ρ hρ f g hf hg η b out = 0 := by
    have hh := mem_image_of_mem
      (smoothedRoundedLensDiskDiffeomorph hρ f g hf hg hfg horder hη hηsmall hb) hp
    rw [smoothedRoundedLensDiskDiffeomorph_image_sphere] at hh
    exact hh
  have he : out = WithLp.toLp 2 (smoothedSheetBase d ρ f q.fst, out.snd) := rfl
  have hz' : smoothedRoundedLensFunction d ρ hρ f g hf hg η b
      (WithLp.toLp 2 (smoothedSheetBase d ρ f q.fst, out.snd)) = 0 := by
    rw [← he]
    exact hz
  let e := smoothNearIdentityAtScaleDiffeomorph d ρ (diskSheetBase f) hρ
    (diskSheetBase_lipschitz_deviation hf)
  have hbpos : 0 < b := by linarith
  by_cases hside : p.val.snd ≤ 0
  · rw [roundedLensSphereComparison_lower_sheet hη hηsmall hb f g hf hg hfg p hside]
    have hq : q.snd ≤ 0 :=
      (standardRoundedCylinderDiffeomorph_snd_nonpos_iff hη hηsmall hb p.val).mpr hside
    have hmid := (graphLensAmbientDiffeomorph_below_midpoint_iff e hbpos
      (smoothedSheetHeight_spec d hρ f hf).1 (smoothedSheetHeight_spec d hρ g hg).1
      (smoothedSheetHeight_le ρ hf hg hfg horder) q).mpr hq
    have hh := smoothedRoundedLens_lower_boundary_near_sheet hρ hf hg hfg hη hb q.fst out.snd hz' hmid
    change dist out (WithLp.toLp 2 (diskSheetBase f q.fst, diskSheetGraphHeight f hf (diskSheetBase f q.fst))) ≤ _
    rw [he]
    exact hh
  · have hside' : 0 ≤ p.val.snd := (lt_of_not_ge hside).le
    rw [roundedLensSphereComparison_upper_sheet hη hηsmall hb f g hf hg hfg p hside']
    have hq : 0 ≤ q.snd :=
      (standardRoundedCylinderDiffeomorph_snd_nonneg_iff hη hηsmall hb p.val).mpr hside'
    have hmid := (graphLensAmbientDiffeomorph_above_midpoint_iff e hbpos
      (smoothedSheetHeight_spec d hρ f hf).1 (smoothedSheetHeight_spec d hρ g hg).1
      (smoothedSheetHeight_le ρ hf hg hfg horder) q).mpr hq
    have hh := smoothedRoundedLens_upper_boundary_near_sheet hρ hf hg hfg hη hb q.fst out.snd hz' hmid
    change dist out (WithLp.toLp 2 (diskSheetBase f q.fst, diskSheetGraphHeight g hg (diskSheetBase f q.fst))) ≤ _
    rw [he]
    exact hh

/-- All three comparison-map hypotheses of manuscript `ggtilde`, with a
single concrete u; equator fixation is retained as an additional conclusion.
This statement does not infer a linking-degree comparison. -/
theorem roundedLensSphereComparison_spec {ρ : ℝ} (hρ : 0 < ρ)
    (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
      diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z) :
    (roundedLensSphereComparison hη hηsmall hb f g hf hg hfg).Homotopic (ContinuousMap.id _) ∧
    MapsTo (roundedLensSphereComparison hη hηsmall hb f g hf hg hfg) lowerHemisphere lowerHemisphere ∧
    MapsTo (roundedLensSphereComparison hη hηsmall hb f g hf hg hfg) upperHemisphere upperHemisphere ∧
    (∀ p : UnitSphere (Ambient d), p.val.snd=0 →
      roundedLensSphereComparison hη hηsmall hb f g hf hg hfg p=p) ∧
    (∀ p : UnitSphere (Ambient d),
      dist (smoothedRoundedLensDiskDiffeomorph hρ f g hf hg hfg horder hη hηsmall hb p.val)
        (WithLp.toLp 2 (gluedDiskSphereMap f g
          (roundedLensSphereComparison hη hηsmall hb f g hf hg hfg p))) ≤ b+4*ρ) :=
  ⟨roundedLensSphereComparison_homotopic_id hη hηsmall hb f g hf hg hfg,
    roundedLensSphereComparison_preserves_lower hη hηsmall hb f g hf hg hfg,
    roundedLensSphereComparison_preserves_upper hη hηsmall hb f g hf hg hfg,
    roundedLensSphereComparison_fixes_equator hη hηsmall hb f g hf hg hfg,
    roundedLensSphereComparison_error hη hηsmall hb f g hf hg hfg hρ horder⟩

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.roundedLensUpperDiskComparison,
      ``ExtendibilityPaper.Geometry.roundedLensSphereComparison,
      ``ExtendibilityPaper.Geometry.roundedLensSphereComparison_preserves_lower,
      ``ExtendibilityPaper.Geometry.roundedLensSphereComparison_preserves_upper,
      ``ExtendibilityPaper.Geometry.roundedLensSphereComparison_fixes_equator,
      ``ExtendibilityPaper.Geometry.roundedLensSphereComparison_homotopic_id,
      ``ExtendibilityPaper.Geometry.roundedLensSphereComparisonHomotopy_fixes_equator,
      ``ExtendibilityPaper.Geometry.roundedLensSphereComparison_lower_sheet,
      ``ExtendibilityPaper.Geometry.roundedLensSphereComparison_upper_sheet,
      ``ExtendibilityPaper.Geometry.roundedLensSphereComparison_error,
      ``ExtendibilityPaper.Geometry.roundedLensSphereComparison_spec] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
