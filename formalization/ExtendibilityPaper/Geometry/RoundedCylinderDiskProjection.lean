import ExtendibilityPaper.Geometry.GluedDiskSphereComparison
import ExtendibilityPaper.Geometry.StandardRoundedCylinder
import ExtendibilityPaper.Geometry.SmoothedRoundedLensDiskDiffeomorph

/-! # Marked disk projections of the rounded cylinder

Projection after the actual radial boundary parametrization gives two
closed-disk selfmaps. They fix the rim, so straight interpolation yields
homotopies relative to that rim.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped unitInterval NNReal
namespace ExtendibilityPaper.Geometry.MicroRecipe
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Straight interpolation of any actual disk selfmap stays in the convex
closed disk. No homotopy or extension certificate is an input. -/
def diskSelfMapHomotopy (F : C(ClosedDisk E,ClosedDisk E)) :
    (ContinuousMap.id (ClosedDisk E)).Homotopy F where
  toFun p := ⟨(1-p.1.val) • p.2.val+p.1.val • (F p.2).val,
    (convex_closedBall (0:E) 1) p.2.property (F p.2).property
      (sub_nonneg.mpr p.1.property.2) p.1.property.1 (by ring)⟩
  continuous_toFun := by fun_prop
  map_zero_left x := by apply Subtype.ext; simp
  map_one_left x := by apply Subtype.ext; simp

@[simp] theorem diskSelfMapHomotopy_apply (F : C(ClosedDisk E,ClosedDisk E))
    (t : unitInterval) (x : ClosedDisk E) :
    (diskSelfMapHomotopy F (t,x)).val=(1-t.val) • x.val+t.val • (F x).val := rfl

theorem diskSelfMapHomotopy_fixes_rim (F : C(ClosedDisk E,ClosedDisk E))
    (hF : ∀x:ClosedDisk E, ‖x.val‖=1 → F x=x)
    (t : unitInterval) (x : ClosedDisk E) (hx : ‖x.val‖=1) :
    diskSelfMapHomotopy F (t,x)=x := by
  apply Subtype.ext
  rw [diskSelfMapHomotopy_apply,hF x hx,←add_smul]
  simp

end ExtendibilityPaper.Geometry.MicroRecipe

namespace ExtendibilityPaper.Geometry
variable {E : Type*} [NormedAddCommGroup E]

theorem standardRoundedCylinder_fst_mem {η b : ℝ} (hη : 0<η)
    {p : WithLp 2 (E × ℝ)} (hp : p∈standardRoundedCylinder η b) :
    p.fst∈closedBall (0:E) 1 := by
  obtain ⟨q,hq,hqp⟩ := standardRoundedCylinder_subset_cylinder hη b hp
  subst p
  exact hq.1

end ExtendibilityPaper.Geometry

namespace ExtendibilityPaper.Geometry
open MicroRecipe
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {η b : ℝ} (hη : 0<η) (hηsmall : η≤1/8) (hb : 4*η≤b)

theorem roundedCylinderSphereProjection_mem (p : UnitSphere E) :
    (standardRoundedCylinderDiffeomorph hη hηsmall hb p.val).fst∈closedBall (0:E) 1 := by
  apply standardRoundedCylinder_fst_mem hη
  rw [← standardRoundedCylinderDiffeomorph_image_closedBall hη hηsmall hb]
  exact ⟨p.val,mem_closedBall_zero_iff.mpr p.property.le,rfl⟩

/-- Projection of the literal radial boundary onto its horizontal disk. -/
def roundedCylinderSphereProjection : C(UnitSphere E,ClosedDisk E) where
  toFun p := ⟨(standardRoundedCylinderDiffeomorph hη hηsmall hb p.val).fst,
    roundedCylinderSphereProjection_mem hη hηsmall hb p⟩
  continuous_toFun := (((WithLp.continuous_fst 2 E ℝ).comp
    (standardRoundedCylinderDiffeomorph hη hηsmall hb).continuous).comp
      continuous_subtype_val).subtype_mk _

def roundedCylinderLowerProjection : C(ClosedDisk E,ClosedDisk E) :=
  (roundedCylinderSphereProjection hη hηsmall hb).comp
    ⟨lowerDiskLift,continuous_lowerDiskLift⟩

def roundedCylinderUpperProjection : C(ClosedDisk E,ClosedDisk E) :=
  (roundedCylinderSphereProjection hη hηsmall hb).comp
    ⟨upperDiskLift,continuous_upperDiskLift⟩

@[simp] theorem roundedCylinderLowerProjection_apply (x : ClosedDisk E) :
    (roundedCylinderLowerProjection hη hηsmall hb x).val=
      (standardRoundedCylinderDiffeomorph hη hηsmall hb (lowerDiskLift x).val).fst := rfl

@[simp] theorem roundedCylinderUpperProjection_apply (x : ClosedDisk E) :
    (roundedCylinderUpperProjection hη hηsmall hb x).val=
      (standardRoundedCylinderDiffeomorph hη hηsmall hb (upperDiskLift x).val).fst := rfl

theorem roundedCylinderLowerProjection_fixes_rim (x : ClosedDisk E) (hx : ‖x.val‖=1) :
    roundedCylinderLowerProjection hη hηsmall hb x=x := by
  apply Subtype.ext
  rw [roundedCylinderLowerProjection_apply,
    standardRoundedCylinderDiffeomorph_fixes_equator hη hηsmall hb
      (show ‖(lowerDiskLift x).val.fst‖=1 ∧ (lowerDiskLift x).val.snd=0 from
        ⟨hx,by simp [lowerDiskLift,lowerSpherePoint,hx]⟩)]
  rfl

theorem roundedCylinderUpperProjection_fixes_rim (x : ClosedDisk E) (hx : ‖x.val‖=1) :
    roundedCylinderUpperProjection hη hηsmall hb x=x := by
  apply Subtype.ext
  rw [roundedCylinderUpperProjection_apply,
    standardRoundedCylinderDiffeomorph_fixes_equator hη hηsmall hb
      (show ‖(upperDiskLift x).val.fst‖=1 ∧ (upperDiskLift x).val.snd=0 from
        ⟨hx,by simp [upperDiskLift,upperSpherePoint,hx]⟩)]
  rfl

def roundedCylinderLowerProjectionHomotopy :
    (ContinuousMap.id (ClosedDisk E)).Homotopy (roundedCylinderLowerProjection hη hηsmall hb) :=
  diskSelfMapHomotopy _

def roundedCylinderUpperProjectionHomotopy :
    (ContinuousMap.id (ClosedDisk E)).Homotopy (roundedCylinderUpperProjection hη hηsmall hb) :=
  diskSelfMapHomotopy _

theorem roundedCylinderLowerProjectionHomotopy_fixes_rim
    (t : unitInterval) (x : ClosedDisk E) (hx : ‖x.val‖=1) :
    roundedCylinderLowerProjectionHomotopy hη hηsmall hb (t,x)=x :=
  diskSelfMapHomotopy_fixes_rim _ (roundedCylinderLowerProjection_fixes_rim hη hηsmall hb) t x hx

theorem roundedCylinderUpperProjectionHomotopy_fixes_rim
    (t : unitInterval) (x : ClosedDisk E) (hx : ‖x.val‖=1) :
    roundedCylinderUpperProjectionHomotopy hη hηsmall hb (t,x)=x :=
  diskSelfMapHomotopy_fixes_rim _ (roundedCylinderUpperProjection_fixes_rim hη hηsmall hb) t x hx

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.MicroRecipe.diskSelfMapHomotopy,
      ``ExtendibilityPaper.Geometry.MicroRecipe.diskSelfMapHomotopy_fixes_rim,
      ``ExtendibilityPaper.Geometry.standardRoundedCylinder_fst_mem,
      ``ExtendibilityPaper.Geometry.roundedCylinderSphereProjection,
      ``ExtendibilityPaper.Geometry.roundedCylinderLowerProjection,
      ``ExtendibilityPaper.Geometry.roundedCylinderUpperProjection,
      ``ExtendibilityPaper.Geometry.roundedCylinderLowerProjection_fixes_rim,
      ``ExtendibilityPaper.Geometry.roundedCylinderUpperProjection_fixes_rim,
      ``ExtendibilityPaper.Geometry.roundedCylinderLowerProjectionHomotopy,
      ``ExtendibilityPaper.Geometry.roundedCylinderUpperProjectionHomotopy,
      ``ExtendibilityPaper.Geometry.roundedCylinderLowerProjectionHomotopy_fixes_rim,
      ``ExtendibilityPaper.Geometry.roundedCylinderUpperProjectionHomotopy_fixes_rim] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
