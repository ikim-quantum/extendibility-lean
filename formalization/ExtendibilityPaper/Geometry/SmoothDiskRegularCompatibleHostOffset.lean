import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostNormal
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostBoundaryPieces
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatiblePieceOffsets
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleSharedClearance
import ExtendibilityPaper.Geometry.DoubledSourceContinuousLift

/-!
# An actual source-valued inward normal displacement of the compatible host

The domain is the genuine open depth strip. Native collar estimates place
each displaced point in its original closed sign half. Shared clearance
keeps seam displacements in the actual exterior overlap. The explicit
copy-preserving lift is therefore continuous and fixes the original boundary.
No collar inverse, openness, or injectivity of this map is assumed here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)

local notation "H" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha
local notation "N" => F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb
local notation "P" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
local notation "ν" => F.regularCompatibleHostNormalValue i htame hΓ ha haR hL hcover hmargin hb
local notation "U" => F.regularCompatibleLeftDefiningFunction i a ha (L+b)
local notation "V" => F.regularCompatibleRightDefiningFunction i a ha (L+b)
local notation "A" => F.regularCompatibleLeftPiece i (closedBall F.outerBallCenter (L+b)) a ha
local notation "B" => F.regularCompatibleRightPiece i (closedBall F.outerBallCenter (L+b)) a ha
local notation "G" => F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter (L+b)) a ha

/-- Only admissible depths occur; no arbitrary out-of-strip fallback is chosen. -/
abbrev RegularCompatibleHostOffsetDomain :=
  {z : N × EuclideanHalfSpace 1 | z.2.val 0 < regularCompatibleTameRadius d a}

local notation "D" => F.RegularCompatibleHostOffsetDomain i htame hΓ ha haR hL hcover hmargin hb

/-- The base occurrence is the original boundary inclusion, not a chosen
physical inverse or a replacement source point. -/
def regularCompatibleHostOffsetBase (z : D) : H := z.val.1.val

@[simp] theorem regularCompatibleHostOffsetBase_eq (z : D) :
    F.regularCompatibleHostOffsetBase i htame hΓ ha haR hL hcover hmargin hb z=z.val.1.val := rfl

theorem continuous_regularCompatibleHostOffsetBase :
    Continuous (F.regularCompatibleHostOffsetBase i htame hΓ ha haR hL hcover hmargin hb) :=
  continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)

/-- The literal inward physical normal formula before lifting to the source. -/
def regularCompatibleHostInwardPhysical (z : N × EuclideanHalfSpace 1) : Ambient d :=
  P z.1.val - z.2.val 0 • ν z.1

local notation "Y" => F.regularCompatibleHostInwardPhysical i htame hΓ ha haR hL hcover hmargin hb

theorem continuous_regularCompatibleHostInwardPhysical : Continuous Y := by
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  have hn : Continuous ν :=
    (F.contMDiff_regularCompatibleHostNormalValue i htame hΓ ha haR hL hcover hmargin hb).continuous
  have hp : Continuous (fun x : N => P x.val) :=
    (F.continuous_regularCompatibleHostPhysical i _ a ha).comp continuous_subtype_val
  have ht : Continuous (fun z : N × EuclideanHalfSpace 1 => z.2.val 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)
  exact (hp.comp continuous_fst).sub (ht.smul (hn.comp continuous_fst))

theorem isOpen_regularCompatibleHostOffsetDomain :
    IsOpen {z : N × EuclideanHalfSpace 1 | z.2.val 0 < regularCompatibleTameRadius d a} :=
  isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
    (continuous_subtype_val.comp continuous_snd)) continuous_const

/-- Unit normal length makes the actual displacement distance exactly the
depth, with no injectivity or nearest-point premise. -/
theorem dist_regularCompatibleHostInwardPhysical (z : N × EuclideanHalfSpace 1) :
    dist (Y z) (P z.1.val)=z.2.val 0 := by
  change ‖(P z.1.val-z.2.val 0 • ν z.1)-P z.1.val‖=z.2.val 0
  rw [show (P z.1.val-z.2.val 0 • ν z.1)-P z.1.val= -(z.2.val 0 • ν z.1) by abel,
    norm_neg,norm_smul,F.regularCompatibleHostNormalValue_norm i htame hΓ ha haR hL hcover hmargin hb,
    mul_one,Real.norm_of_nonneg z.2.property]

include hcover in
private theorem hostOffset_bufferedCover :
    thickening (2*a) F.image⊆ball F.outerBallCenter ((L+b)-(depth+b)) := by
  convert hcover using 1
  congr 1
  ring

include ha hcover hmargin hb in
private theorem hostOffset_outerCover : thickening (2*a) F.image⊆ball F.outerBallCenter (L+b) :=
  hcover.trans (ball_subset_ball (by linarith))

/-- The closed positive source half stays in the actual left physical piece. -/
theorem regularCompatibleHostInwardPhysical_mem_left (z : D)
    (hz : 0≤z.val.1.val.val.2) : Y z.val∈A := by
  rw [F.regularCompatibleLeftPiece_eq_sublevel i htame hΓ ha haR (by linarith)
    (F.hostOffset_outerCover ha hcover hmargin hb)]
  change U (P z.val.1.val-z.val.2.val 0 • ν z.val.1)≤0
  have hn : ν z.val.1=SmoothLevel.normal U (P z.val.1.val) :=
    F.regularCompatibleHostBoundary_selectedNormal_eq_left_of_nonneg
      i htame hΓ ha haR hL hcover hmargin hb z.val.1 hz
  rw [hn]
  exact F.regularCompatibleUpperHoled_inward_mem i htame hΓ ha haR (by linarith)
    (F.hostOffset_bufferedCover hcover) (by linarith : a/256≤depth+b)
    ⟨P z.val.1.val,F.regularCompatibleHostBoundary_left_zero_of_nonneg
      i htame hΓ ha haR hL hcover hmargin hb z.val.1 hz⟩ z.val.2 z.property

/-- The closed negative source half stays in the actual right physical piece. -/
theorem regularCompatibleHostInwardPhysical_mem_right (z : D)
    (hz : z.val.1.val.val.2≤0) : Y z.val∈B := by
  rw [F.regularCompatibleRightPiece_eq_sublevel i htame hΓ ha haR (by linarith)
    (F.hostOffset_outerCover ha hcover hmargin hb)]
  change V (P z.val.1.val-z.val.2.val 0 • ν z.val.1)≤0
  have hn : ν z.val.1=SmoothLevel.normal V (P z.val.1.val) :=
    F.regularCompatibleHostBoundary_selectedNormal_eq_right_of_nonpos
      i htame hΓ ha haR hL hcover hmargin hb z.val.1 hz
  rw [hn]
  exact F.regularCompatibleLowerHoled_inward_mem i htame hΓ ha haR (by linarith)
    (F.hostOffset_bufferedCover hcover) (by linarith : a/256≤depth+b)
    ⟨P z.val.1.val,F.regularCompatibleHostBoundary_right_zero_of_nonpos
      i htame hΓ ha haR hL hcover hmargin hb z.val.1 hz⟩ z.val.2 z.property

/-- A zero-height source occurrence remains in the actual shared region.
This conclusion uses quantitative clearance, not a presumed collar overlap. -/
theorem regularCompatibleHostInwardPhysical_mem_shared (z : D)
    (hz : z.val.1.val.val.2=0) : Y z.val∈G := by
  have hs := F.regularCompatibleHostBoundary_shared_of_height_zero
    i htame hΓ ha haR hL hcover hmargin hb z.val.1 hz
  have he : Y z.val∈F.imageᶜ := by
    have ht : |-(z.val.2.val 0)|≤a/8 := by
      rw [abs_neg,abs_of_nonneg z.val.2.property]
      have hr := regularCompatibleTameRadius_le_scale d a
      have hh : z.val.2.val 0 < regularCompatibleTameRadius d a := z.property
      linarith
    simpa only [regularCompatibleHostInwardPhysical,sub_eq_add_neg,neg_smul] using
      F.regularCompatibleSharedRegion_normalOffset_exterior i ha hs
        (F.regularCompatibleHostNormalValue_norm i htame hΓ ha haR hL hcover hmargin hb z.val.1).le ht
  exact ⟨⟨F.regularCompatibleHostInwardPhysical_mem_left i htame hΓ ha haR hL hcover hmargin hb z hz.ge,
    F.regularCompatibleHostInwardPhysical_mem_right i htame hΓ ha haR hL hcover hmargin hb z hz.le⟩,
    fun hi => he (interior_subset hi)⟩

/-- The genuine continuous source-valued inward displacement. -/
def regularCompatibleHostInwardOffset : D → H :=
  DoubledCompactSource.sourcePreservingLift (fun z : D => z.val.1.val) (fun z : D => Y z.val)
    (F.regularCompatibleHostInwardPhysical_mem_left i htame hΓ ha haR hL hcover hmargin hb)
    (F.regularCompatibleHostInwardPhysical_mem_right i htame hΓ ha haR hL hcover hmargin hb)

local notation "Ψ" => F.regularCompatibleHostInwardOffset i htame hΓ ha haR hL hcover hmargin hb

theorem continuous_regularCompatibleHostInwardOffset : Continuous Ψ :=
  DoubledCompactSource.continuous_sourcePreservingLift _ _ _ _
    (F.regularCompatibleHostInwardPhysical_mem_shared i htame hΓ ha haR hL hcover hmargin hb)
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
    ((F.continuous_regularCompatibleHostInwardPhysical i htame hΓ ha haR hL hcover hmargin hb).comp continuous_subtype_val)

@[simp] theorem regularCompatibleHostInwardOffset_physical (z : D) :
    P (Ψ z)=P z.val.1.val-z.val.2.val 0 • ν z.val.1 :=
  DoubledCompactSource.sourcePreservingLift_physical _ _ _ _ z

/-- The exact displacement distance after lifting to the original host. -/
theorem dist_regularCompatibleHostInwardOffset (z : D) :
    dist (P (Ψ z)) (P (F.regularCompatibleHostOffsetBase i htame hΓ ha haR hL hcover hmargin hb z))=z.val.2.val 0 := by
  rw [F.regularCompatibleHostInwardOffset_physical i htame hΓ ha haR hL hcover hmargin hb]
  exact F.dist_regularCompatibleHostInwardPhysical i htame hΓ ha haR hL hcover hmargin hb z.val

/-- Positive-half values are the literal original left source occurrence. -/
theorem regularCompatibleHostInwardOffset_eq_left (z : D) (hz : 0≤z.val.1.val.val.2) :
    Ψ z=DoubledCompactSource.left A B G
      ⟨Y z.val,F.regularCompatibleHostInwardPhysical_mem_left i htame hΓ ha haR hL hcover hmargin hb z hz⟩ :=
  DoubledCompactSource.sourcePreservingLift_eq_left _ _ _ _ z hz

theorem regularCompatibleHostInwardOffset_eq_right (z : D) (hz : z.val.1.val.val.2≤0) :
    Ψ z=DoubledCompactSource.right A B G
      ⟨Y z.val,F.regularCompatibleHostInwardPhysical_mem_right i htame hΓ ha haR hL hcover hmargin hb z hz⟩ :=
  DoubledCompactSource.sourcePreservingLift_eq_right _ _ _ _
    (F.regularCompatibleHostInwardPhysical_mem_shared i htame hΓ ha haR hL hcover hmargin hb) z hz

/-- Depth zero fixes the actual boundary occurrence, including distinct
unshared points with identical physical coordinates. -/
theorem regularCompatibleHostInwardOffset_zero (x : N) :
    Ψ ⟨(x,0),by change 0<regularCompatibleTameRadius d a; exact regularCompatibleTameRadius_pos d ha⟩=x.val := by
  apply DoubledCompactSource.sourcePreservingLift_eq_original
  simp only [regularCompatibleHostInwardPhysical]
  change P x.val-(0:ℝ) • ν x=P x.val
  simp

theorem regularCompatibleHostInwardOffset_height_nonneg (z : D) (hz : 0≤z.val.1.val.val.2) :
    0≤(Ψ z).val.2 :=
  DoubledCompactSource.sourcePreservingLift_height_nonneg _ _ _ _ z hz

theorem regularCompatibleHostInwardOffset_height_nonpos (z : D) (hz : z.val.1.val.val.2≤0) :
    (Ψ z).val.2≤0 :=
  DoubledCompactSource.sourcePreservingLift_height_nonpos _ _ _ _
    (F.regularCompatibleHostInwardPhysical_mem_shared i htame hΓ ha haR hL hcover hmargin hb) z hz

theorem regularCompatibleHostInwardOffset_height_zero (z : D) (hz : z.val.1.val.val.2=0) :
    (Ψ z).val.2=0 :=
  DoubledCompactSource.sourcePreservingLift_height_zero _ _ _ _
    (F.regularCompatibleHostInwardPhysical_mem_shared i htame hΓ ha haR hL hcover hmargin hb) z hz

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOffsetBase,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOffsetBase_eq,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_regularCompatibleHostOffsetBase,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.dist_regularCompatibleHostInwardPhysical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.dist_regularCompatibleHostInwardOffset,

      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardPhysical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_regularCompatibleHostInwardPhysical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isOpen_regularCompatibleHostOffsetDomain,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardPhysical_mem_left,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardPhysical_mem_right,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardPhysical_mem_shared,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardOffset,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_regularCompatibleHostInwardOffset,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardOffset_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardOffset_eq_left,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardOffset_eq_right,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardOffset_zero,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardOffset_height_nonneg,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardOffset_height_nonpos,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardOffset_height_zero] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
