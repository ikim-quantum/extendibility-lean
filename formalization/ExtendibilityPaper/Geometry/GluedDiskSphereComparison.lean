import ExtendibilityPaper.Geometry.GluedDiskSphere
import ExtendibilityPaper.Geometry.RawDiskReparametrization

/-! # Actual hemisphere-preserving sphere comparison maps

Closed-disk maps fixing the rim lift and glue to the actual unit sphere.
Jointly continuous rim-fixing disk homotopies glue to a sphere homotopy that
fixes the equator throughout. The raw graph-coordinate change is a concrete
instance, with the lower disk unchanged.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped unitInterval NNReal
namespace ExtendibilityPaper.Geometry.MicroRecipe
variable {E : Type*} [NormedAddCommGroup E]

abbrev ClosedDisk (E : Type*) [NormedAddCommGroup E] := closedBall (0:E) 1

def sphereDiskProjection (p : UnitSphere E) : ClosedDisk E :=
  ⟨p.val.fst, mem_closedBall_zero_iff.mpr (sphere_fst_norm_le p)⟩

theorem continuous_sphereDiskProjection : Continuous (sphereDiskProjection (E := E)) :=
  (((WithLp.continuous_fst 2 E ℝ).comp continuous_subtype_val)).subtype_mk _

def lowerDiskLift (x : ClosedDisk E) : UnitSphere E :=
  lowerSpherePoint x.val (mem_closedBall_zero_iff.mp x.property)

def upperDiskLift (x : ClosedDisk E) : UnitSphere E :=
  upperSpherePoint x.val (mem_closedBall_zero_iff.mp x.property)

theorem continuous_lowerDiskLift : Continuous (lowerDiskLift (E := E)) := by
  apply Continuous.subtype_mk
  exact (WithLp.prod_continuous_toLp 2 E ℝ).comp
    (continuous_subtype_val.prodMk
      ((continuous_const.sub (continuous_subtype_val.norm.pow 2)).sqrt.neg))

theorem continuous_upperDiskLift : Continuous (upperDiskLift (E := E)) := by
  apply Continuous.subtype_mk
  exact (WithLp.prod_continuous_toLp 2 E ℝ).comp
    (continuous_subtype_val.prodMk
      ((continuous_const.sub (continuous_subtype_val.norm.pow 2)).sqrt))

theorem lowerDiskLift_projection (p : UnitSphere E) (hp : p.val.snd ≤ 0) :
    lowerDiskLift (sphereDiskProjection p) = p := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  refine Prod.ext rfl ?_
  change -Real.sqrt (1-‖p.val.fst‖^2) = p.val.snd
  have hsq := sphere_norm_sq p
  have hsqrt := Real.sq_sqrt (show 0 ≤ 1-‖p.val.fst‖^2 by nlinarith [sq_nonneg p.val.snd])
  nlinarith [Real.sqrt_nonneg (1-‖p.val.fst‖^2)]

theorem upperDiskLift_projection (p : UnitSphere E) (hp : 0 ≤ p.val.snd) :
    upperDiskLift (sphereDiskProjection p) = p := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  refine Prod.ext rfl ?_
  change Real.sqrt (1-‖p.val.fst‖^2) = p.val.snd
  have hsq := sphere_norm_sq p
  have hsqrt := Real.sq_sqrt (show 0 ≤ 1-‖p.val.fst‖^2 by nlinarith [sq_nonneg p.val.snd])
  nlinarith [Real.sqrt_nonneg (1-‖p.val.fst‖^2)]

/-- The actual sphere self-map. The lower lift is used on the equator. -/
def glueDiskSelfMaps (lower upper : ClosedDisk E → ClosedDisk E) (p : UnitSphere E) : UnitSphere E :=
  if p.val.snd ≤ 0 then lowerDiskLift (lower (sphereDiskProjection p))
    else upperDiskLift (upper (sphereDiskProjection p))

theorem continuous_glueDiskSelfMaps (lower upper : ClosedDisk E → ClosedDisk E)
    (hl : Continuous lower) (hu : Continuous upper)
    (hlrim : ∀ x : ClosedDisk E, ‖x.val‖ = 1 → lower x = x)
    (hurim : ∀ x : ClosedDisk E, ‖x.val‖ = 1 → upper x = x) :
    Continuous (glueDiskSelfMaps lower upper) := by
  apply (continuous_lowerDiskLift.comp (hl.comp continuous_sphereDiskProjection)).if_le
    (continuous_upperDiskLift.comp (hu.comp continuous_sphereDiskProjection))
    ((WithLp.continuous_snd 2 E ℝ).comp continuous_subtype_val) continuous_const
  intro p hp
  dsimp only [Function.comp_apply] at hp ⊢
  have hx : ‖(sphereDiskProjection p).val‖ = 1 := (sphere_fst_norm_eq_one_iff p).mpr hp
  rw [hlrim _ hx, hurim _ hx, lowerDiskLift_projection p hp.le, upperDiskLift_projection p hp.ge]

theorem glueDiskSelfMaps_lower (lower upper : ClosedDisk E → ClosedDisk E)
    (p : UnitSphere E) (hp : p ∈ lowerHemisphere) :
    glueDiskSelfMaps lower upper p = lowerDiskLift (lower (sphereDiskProjection p)) :=
  ite_eq_left hp

theorem glueDiskSelfMaps_upper (lower upper : ClosedDisk E → ClosedDisk E)
    (hlrim : ∀ x : ClosedDisk E, ‖x.val‖ = 1 → lower x = x)
    (hurim : ∀ x : ClosedDisk E, ‖x.val‖ = 1 → upper x = x)
    (p : UnitSphere E) (hp : p ∈ upperHemisphere) :
    glueDiskSelfMaps lower upper p = upperDiskLift (upper (sphereDiskProjection p)) := by
  by_cases hz : p.val.snd ≤ 0
  · have he : p.val.snd = 0 := le_antisymm hz hp
    have hx : ‖(sphereDiskProjection p).val‖ = 1 := (sphere_fst_norm_eq_one_iff p).mpr he
    rw [glueDiskSelfMaps_lower lower upper p hz, hlrim _ hx, hurim _ hx,
      lowerDiskLift_projection p hz, upperDiskLift_projection p hp]
  · exact ite_eq_right hz

theorem glueDiskSelfMaps_preserves_lower (lower upper : ClosedDisk E → ClosedDisk E) :
    MapsTo (glueDiskSelfMaps lower upper) lowerHemisphere lowerHemisphere := by
  intro p hp
  rw [glueDiskSelfMaps_lower lower upper p hp]
  exact lowerSpherePoint_mem _ _

theorem glueDiskSelfMaps_preserves_upper (lower upper : ClosedDisk E → ClosedDisk E)
    (hlrim : ∀ x : ClosedDisk E, ‖x.val‖ = 1 → lower x = x)
    (hurim : ∀ x : ClosedDisk E, ‖x.val‖ = 1 → upper x = x) :
    MapsTo (glueDiskSelfMaps lower upper) upperHemisphere upperHemisphere := by
  intro p hp
  rw [glueDiskSelfMaps_upper lower upper hlrim hurim p hp]
  exact upperSpherePoint_mem _ _

theorem glueDiskSelfMaps_fixes_equator (lower upper : ClosedDisk E → ClosedDisk E)
    (hlrim : ∀ x : ClosedDisk E, ‖x.val‖ = 1 → lower x = x)
    (p : UnitSphere E) (hp : p.val.snd = 0) : glueDiskSelfMaps lower upper p = p := by
  rw [glueDiskSelfMaps_lower lower upper p hp.le,
    hlrim _ ((sphere_fst_norm_eq_one_iff p).mpr hp), lowerDiskLift_projection p hp.le]

@[simp] theorem glueDiskSelfMaps_id (p : UnitSphere E) :
    glueDiskSelfMaps id id p = p := by
  by_cases hp : p.val.snd ≤ 0
  · exact (glueDiskSelfMaps_lower id id p hp).trans (lowerDiskLift_projection p hp)
  · exact (ite_eq_right hp).trans (upperDiskLift_projection p (lt_of_not_ge hp).le)

/-- Gluing the entire jointly continuous disk homotopies, rather than only
their endpoint maps. Both disk homotopies fix the rim at every time. -/
def glueDiskHomotopies (lower upper : C(ClosedDisk E, ClosedDisk E))
    (hlrim : ∀ x : ClosedDisk E, ‖x.val‖ = 1 → lower x = x)
    (hurim : ∀ x : ClosedDisk E, ‖x.val‖ = 1 → upper x = x)
    (L : (ContinuousMap.id (ClosedDisk E)).Homotopy lower)
    (U : (ContinuousMap.id (ClosedDisk E)).Homotopy upper)
    (hL : ∀ (t : unitInterval) (x : ClosedDisk E), ‖x.val‖ = 1 → L (t,x) = x)
    (hU : ∀ (t : unitInterval) (x : ClosedDisk E), ‖x.val‖ = 1 → U (t,x) = x) :
    (ContinuousMap.id (UnitSphere E)).Homotopy
      ⟨glueDiskSelfMaps lower upper, continuous_glueDiskSelfMaps lower upper
        lower.continuous upper.continuous hlrim hurim⟩ where
  toFun p := glueDiskSelfMaps (fun x => L (p.1,x)) (fun x => U (p.1,x)) p.2
  continuous_toFun := by
    have hargs : Continuous (fun p : unitInterval × UnitSphere E =>
        (p.1, sphereDiskProjection p.2)) :=
      continuous_fst.prodMk (continuous_sphereDiskProjection.comp continuous_snd)
    apply (continuous_lowerDiskLift.comp (L.continuous.comp hargs)).if_le
      (continuous_upperDiskLift.comp (U.continuous.comp hargs))
      (((WithLp.continuous_snd 2 E ℝ).comp continuous_subtype_val).comp continuous_snd)
      continuous_const
    intro p hp
    dsimp only [Function.comp_apply] at hp ⊢
    have hx : ‖(sphereDiskProjection p.2).val‖ = 1 :=
      (sphere_fst_norm_eq_one_iff p.2).mpr hp
    rw [hL _ _ hx, hU _ _ hx, lowerDiskLift_projection p.2 hp.le,
      upperDiskLift_projection p.2 hp.ge]
  map_zero_left p := by
    change glueDiskSelfMaps (fun x => L (0,x)) (fun x => U (0,x)) p = p
    have hL0 : (fun x => L (0,x)) = id := funext L.map_zero_left
    have hU0 : (fun x => U (0,x)) = id := funext U.map_zero_left
    rw [hL0, hU0]
    exact glueDiskSelfMaps_id p
  map_one_left p := by
    change glueDiskSelfMaps (fun x => L (1,x)) (fun x => U (1,x)) p = _
    have hL1 : (fun x => L (1,x)) = lower := funext L.map_one_left
    have hU1 : (fun x => U (1,x)) = upper := funext U.map_one_left
    rw [hL1, hU1]
    rfl

theorem glueDiskHomotopies_fixes_equator (lower upper : C(ClosedDisk E, ClosedDisk E))
    (hlrim : ∀ x : ClosedDisk E, ‖x.val‖ = 1 → lower x = x)
    (hurim : ∀ x : ClosedDisk E, ‖x.val‖ = 1 → upper x = x)
    (L : (ContinuousMap.id (ClosedDisk E)).Homotopy lower)
    (U : (ContinuousMap.id (ClosedDisk E)).Homotopy upper)
    (hL : ∀ (t : unitInterval) (x : ClosedDisk E), ‖x.val‖ = 1 → L (t,x) = x)
    (hU : ∀ (t : unitInterval) (x : ClosedDisk E), ‖x.val‖ = 1 → U (t,x) = x)
    (t : unitInterval) (p : UnitSphere E) (hp : p.val.snd = 0) :
    glueDiskHomotopies lower upper hlrim hurim L U hL hU (t,p) = p := by
  change glueDiskSelfMaps (fun x => L (t,x)) (fun x => U (t,x)) p = p
  exact glueDiskSelfMaps_fixes_equator _ _ (hL t) p hp

end ExtendibilityPaper.Geometry.MicroRecipe

namespace ExtendibilityPaper.Geometry
open MicroRecipe
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (f g : E → E × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:E) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:E) 1))
variable (hfg : EqOn f g (sphere (0:E) 1))

/-- The concrete sphere comparison: identity on the lower disk and the
actual shared-base coordinate change on the upper disk. -/
def rawSphereComparison : C(UnitSphere E, UnitSphere E) :=
  ⟨glueDiskSelfMaps id (rawDiskReparametrization f g hf hg hfg),
    continuous_glueDiskSelfMaps id (rawDiskReparametrization f g hf hg hfg) continuous_id
      (rawDiskReparametrization f g hf hg hfg).continuous (fun _ _ => rfl)
      (rawDiskReparametrization_fixes_rim f g hf hg hfg)⟩

theorem rawSphereComparison_preserves_lower :
    MapsTo (rawSphereComparison f g hf hg hfg) lowerHemisphere lowerHemisphere :=
  glueDiskSelfMaps_preserves_lower _ _

theorem rawSphereComparison_preserves_upper :
    MapsTo (rawSphereComparison f g hf hg hfg) upperHemisphere upperHemisphere :=
  glueDiskSelfMaps_preserves_upper _ _ (fun _ _ => rfl)
    (rawDiskReparametrization_fixes_rim f g hf hg hfg)

theorem rawSphereComparison_fixes_equator (p : UnitSphere E) (hp : p.val.snd = 0) :
    rawSphereComparison f g hf hg hfg p = p :=
  glueDiskSelfMaps_fixes_equator _ _ (fun _ _ => rfl) p hp

/-- On the lower hemisphere the raw lower sheet keeps its own parameter. -/
theorem rawSphereComparison_lower_sheet (p : UnitSphere E) (hp : p ∈ lowerHemisphere) :
    gluedDiskSphereMap f g (rawSphereComparison f g hf hg hfg p) = f p.val.fst := by
  change gluedDiskSphereMap f g (glueDiskSelfMaps id (rawDiskReparametrization f g hf hg hfg) p) = _
  rw [glueDiskSelfMaps_lower _ _ p hp]
  exact gluedDiskSphereMap_lowerSpherePoint f g _ _

/-- On the upper hemisphere the actual reparametrization gives the raw
upper graph point over the same lower-sheet horizontal coordinate. -/
theorem rawSphereComparison_upper_sheet (p : UnitSphere E) (hp : p ∈ upperHemisphere) :
    gluedDiskSphereMap f g (rawSphereComparison f g hf hg hfg p) =
      (diskSheetBaseHomeomorph f hf p.val.fst,
        diskSheetGraphHeight g hg (diskSheetBaseHomeomorph f hf p.val.fst)) := by
  change gluedDiskSphereMap f g (glueDiskSelfMaps id (rawDiskReparametrization f g hf hg hfg) p) = _
  rw [glueDiskSelfMaps_upper id (rawDiskReparametrization f g hf hg hfg) (fun _ _ => rfl)
    (rawDiskReparametrization_fixes_rim f g hf hg hfg) p hp]
  change gluedDiskSphereMap f g
    (upperSpherePoint (rawDiskReparametrization f g hf hg hfg (sphereDiskProjection p)).val _) = _
  rw [gluedDiskSphereMap_upperSpherePoint f g (fun x hx =>
    hfg (by simpa only [mem_sphere, dist_zero_right] using hx))]
  exact rawDiskReparametrization_sheet f g hf hg hfg (sphereDiskProjection p)

def rawSphereComparisonHomotopy :
    (ContinuousMap.id (UnitSphere E)).Homotopy (rawSphereComparison f g hf hg hfg) :=
  glueDiskHomotopies (ContinuousMap.id (ClosedDisk E))
    ⟨rawDiskReparametrization f g hf hg hfg, (rawDiskReparametrization f g hf hg hfg).continuous⟩
    (fun _ _ => rfl) (rawDiskReparametrization_fixes_rim f g hf hg hfg)
    (ContinuousMap.Homotopy.refl (ContinuousMap.id _))
    (rawDiskReparametrizationHomotopy f g hf hg hfg)
    (fun _ _ _ => rfl) (rawDiskReparametrizationHomotopy_fixes_rim f g hf hg hfg)

theorem rawSphereComparison_homotopic_id :
    (rawSphereComparison f g hf hg hfg).Homotopic (ContinuousMap.id _) :=
  ⟨(rawSphereComparisonHomotopy f g hf hg hfg).symm⟩

theorem rawSphereComparisonHomotopy_fixes_equator
    (t : unitInterval) (p : UnitSphere E) (hp : p.val.snd = 0) :
    rawSphereComparisonHomotopy f g hf hg hfg (t,p) = p :=
  glueDiskHomotopies_fixes_equator _ _ _ _ _ _ _ _ t p hp

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.continuous_glueDiskSelfMaps,
      ``ExtendibilityPaper.Geometry.MicroRecipe.glueDiskSelfMaps_preserves_lower,
      ``ExtendibilityPaper.Geometry.MicroRecipe.glueDiskSelfMaps_preserves_upper,
      ``ExtendibilityPaper.Geometry.MicroRecipe.glueDiskSelfMaps_fixes_equator,
      ``ExtendibilityPaper.Geometry.MicroRecipe.glueDiskHomotopies,
      ``ExtendibilityPaper.Geometry.MicroRecipe.glueDiskHomotopies_fixes_equator,
      ``ExtendibilityPaper.Geometry.rawSphereComparison,
      ``ExtendibilityPaper.Geometry.rawSphereComparison_preserves_lower,
      ``ExtendibilityPaper.Geometry.rawSphereComparison_preserves_upper,
      ``ExtendibilityPaper.Geometry.rawSphereComparison_fixes_equator,
      ``ExtendibilityPaper.Geometry.rawSphereComparison_lower_sheet,
      ``ExtendibilityPaper.Geometry.rawSphereComparison_upper_sheet,
      ``ExtendibilityPaper.Geometry.rawSphereComparison_homotopic_id,
      ``ExtendibilityPaper.Geometry.rawSphereComparisonHomotopy_fixes_equator] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
