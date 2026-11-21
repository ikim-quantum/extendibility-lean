import ExtendibilityPaper.Geometry.NearIdentityGraphCoordinates
import Mathlib.Topology.Homotopy.Affine

/-! # A literal disk reparametrization between the raw graph sheets

The actual coordinate change aligns the upper raw sheet with the lower raw
base, maps both closed and open disks to themselves, and fixes the rim.
Its convex homotopy to the identity fixes the whole rim at every time.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped NNReal unitInterval
namespace ExtendibilityPaper.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (f g : E → E × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:E) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:E) 1))

/-- The actual global raw coordinate change, before restricting to the disk. -/
def rawDiskAmbientReparametrization : E ≃ₜ E :=
  (diskSheetBaseHomeomorph f hf).trans (diskSheetBaseHomeomorph g hg).symm

@[simp] theorem rawDiskAmbientReparametrization_apply (x : E) :
    rawDiskAmbientReparametrization f g hf hg x =
      (diskSheetBaseHomeomorph g hg).symm (diskSheetBaseHomeomorph f hf x) := rfl

variable (hfg : EqOn f g (sphere (0:E) 1))
include hfg

/-- Matching raw sheets on the rim force this global coordinate change to
be exactly the identity on the entire complement of the open disk. -/
theorem rawDiskAmbientReparametrization_eq_self {x : E} (hx : 1 ≤ ‖x‖) :
    rawDiskAmbientReparametrization f g hf hg x = x := by
  apply (diskSheetBaseHomeomorph g hg).injective
  rw [rawDiskAmbientReparametrization_apply, Homeomorph.apply_symm_apply]
  exact congrArg Prod.fst (diskSheetExtension_eq_outside hfg hx)

theorem rawDiskAmbientReparametrization_image_closedBall :
    rawDiskAmbientReparametrization f g hf hg '' closedBall (0:E) 1 = closedBall (0:E) 1 := by
  change (fun x => (diskSheetBaseHomeomorph g hg).symm (diskSheetBaseHomeomorph f hf x)) '' _ = _
  rw [← image_image, diskSheetBaseHomeomorph_image_closedBall_eq hf hg hfg]
  simp only [image_image, Homeomorph.symm_apply_apply, image_id']

theorem rawDiskAmbientReparametrization_image_ball :
    rawDiskAmbientReparametrization f g hf hg '' ball (0:E) 1 = ball (0:E) 1 := by
  change (fun x => (diskSheetBaseHomeomorph g hg).symm (diskSheetBaseHomeomorph f hf x)) '' _ = _
  rw [← image_image, diskSheetBaseHomeomorph_image_ball_eq hf hg hfg]
  simp only [image_image, Homeomorph.symm_apply_apply, image_id']

theorem rawDiskAmbientReparametrization_mem_closedBall {x : E}
    (hx : x ∈ closedBall (0:E) 1) :
    rawDiskAmbientReparametrization f g hf hg x ∈ closedBall (0:E) 1 := by
  rw [← rawDiskAmbientReparametrization_image_closedBall f g hf hg hfg]
  exact mem_image_of_mem _ hx

/-- A genuine homeomorphism of the original closed parameter disk. -/
def rawDiskReparametrization : closedBall (0:E) 1 ≃ₜ closedBall (0:E) 1 :=
  ((rawDiskAmbientReparametrization f g hf hg).isEmbedding.homeomorphImage
    (closedBall (0:E) 1)).trans
      (Homeomorph.setCongr (rawDiskAmbientReparametrization_image_closedBall f g hf hg hfg))

@[simp] theorem rawDiskReparametrization_apply (x : closedBall (0:E) 1) :
    (rawDiskReparametrization f g hf hg hfg x).val =
      (diskSheetBaseHomeomorph g hg).symm (diskSheetBaseHomeomorph f hf x.val) := rfl

theorem rawDiskReparametrization_fixes_rim (x : closedBall (0:E) 1) (hx : ‖x.val‖ = 1) :
    rawDiskReparametrization f g hf hg hfg x = x := by
  apply Subtype.ext
  exact rawDiskAmbientReparametrization_eq_self f g hf hg hfg hx.ge

/-- The upper raw point has exactly the lower raw horizontal coordinate.
No smoothed point is projected back into the disk here. -/
theorem rawDiskReparametrization_sheet (x : closedBall (0:E) 1) :
    g (rawDiskReparametrization f g hf hg hfg x).val =
      (diskSheetBaseHomeomorph f hf x.val,
        diskSheetGraphHeight g hg (diskSheetBaseHomeomorph f hf x.val)) := by
  rw [← diskSheetExtension_agrees g (rawDiskReparametrization f g hf hg hfg x).property,
    diskSheetExtension_eq_graph g hg, rawDiskReparametrization_apply,
    Homeomorph.apply_symm_apply]

/-- Straight interpolation within the actual convex parameter disk. -/
def rawDiskReparametrizationHomotopy :
    (ContinuousMap.id (closedBall (0:E) 1)).Homotopy
      ⟨rawDiskReparametrization f g hf hg hfg,
        (rawDiskReparametrization f g hf hg hfg).continuous⟩ where
  toFun p := ⟨(1-p.1.val) • p.2.val + p.1.val • (rawDiskReparametrization f g hf hg hfg p.2).val,
    (convex_closedBall (0:E) 1) p.2.property
      (rawDiskReparametrization f g hf hg hfg p.2).property
      (sub_nonneg.mpr p.1.property.2) p.1.property.1 (by ring)⟩
  continuous_toFun := by fun_prop
  map_zero_left x := by apply Subtype.ext; simp
  map_one_left x := by apply Subtype.ext; simp

@[simp] theorem rawDiskReparametrizationHomotopy_apply
    (t : unitInterval) (x : closedBall (0:E) 1) :
    (rawDiskReparametrizationHomotopy f g hf hg hfg (t,x)).val =
      (1-t.val) • x.val + t.val • (rawDiskReparametrization f g hf hg hfg x).val := rfl

theorem rawDiskReparametrizationHomotopy_fixes_rim
    (t : unitInterval) (x : closedBall (0:E) 1) (hx : ‖x.val‖ = 1) :
    rawDiskReparametrizationHomotopy f g hf hg hfg (t,x) = x := by
  apply Subtype.ext
  rw [rawDiskReparametrizationHomotopy_apply, rawDiskReparametrization_fixes_rim f g hf hg hfg x hx,
    ← add_smul]
  simp

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.rawDiskAmbientReparametrization_eq_self,
      ``ExtendibilityPaper.Geometry.rawDiskAmbientReparametrization_image_closedBall,
      ``ExtendibilityPaper.Geometry.rawDiskAmbientReparametrization_image_ball,
      ``ExtendibilityPaper.Geometry.rawDiskReparametrization,
      ``ExtendibilityPaper.Geometry.rawDiskReparametrization_fixes_rim,
      ``ExtendibilityPaper.Geometry.rawDiskReparametrization_sheet,
      ``ExtendibilityPaper.Geometry.rawDiskReparametrizationHomotopy,
      ``ExtendibilityPaper.Geometry.rawDiskReparametrizationHomotopy_fixes_rim] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
