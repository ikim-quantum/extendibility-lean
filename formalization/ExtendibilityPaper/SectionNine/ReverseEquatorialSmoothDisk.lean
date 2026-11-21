import ExtendibilityPaper.SectionNine.ReverseEquatorialSmoothGeneric
import ExtendibilityPaper.SectionNine.ReverseEquatorialSmoothCompression

/-! # The smooth equatorial cut of the rounded lens

The base rim of the smooth replacement is a compact regular level with the
proved reach, so its nearest projection is smooth on the whole reach tube.
The smooth height is the midpoint corrected by this projection through a
smooth plateau. Its graph over the base disk is a smoothly embedded closed
disk with all the properties of the accepted cut. The part of the cut at
depth at least a given collar width is the image of the closed disk under a
smooth collar compression. The two pieces of the body are cut out by two
smooth functions whose differentials are independent along the rim. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff NNReal Manifold
namespace ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.SmoothedRoundedLens
open ExtendibilityPaper.SectionNine.ReverseEquatorialCut

section Linear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The base coordinate as a continuous linear map. -/
def fstL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : WithLp 2 (E × ℝ) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ : WithLp 2 (E × ℝ) →L[ℝ] E × ℝ)

/-- The height coordinate as a continuous linear map. -/
def sndL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : WithLp 2 (E × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ E ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ : WithLp 2 (E × ℝ) →L[ℝ] E × ℝ)

@[simp] theorem fstL_apply (p : WithLp 2 (E × ℝ)) : fstL E p = p.fst := rfl
@[simp] theorem sndL_apply (p : WithLp 2 (E × ℝ)) : sndL E p = p.snd := rfl

theorem contDiff_graphPoint {m : E → ℝ} (hm : ContDiff ℝ ∞ m) :
    ContDiff ℝ ∞ (graphPoint m) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp (contDiff_id.prodMk hm)

theorem injective_fderiv_comp {F F' F'' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup F''] [NormedSpace ℝ F'']
    {g : F' → F''} {h : F → F'} {x : F} (hg : DifferentiableAt ℝ g (h x))
    (hh : DifferentiableAt ℝ h x) (ig : Injective (fderiv ℝ g (h x)))
    (ih : Injective (fderiv ℝ h x)) : Injective (fderiv ℝ (fun y => g (h y)) x) := by
  have he : fderiv ℝ (fun y => g (h y)) x = (fderiv ℝ g (h x)).comp (fderiv ℝ h x) :=
    (hg.hasFDerivAt.comp x hh.hasFDerivAt).fderiv
  rw [he]
  exact ig.comp ih

end Linear

variable (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))

local notation "μ" => smoothedEquatorHeight d ρ f g hf hg
local notation "lo" => smoothedSheetHeight d ρ f hf
local notation "up" => smoothedSheetHeight d ρ g hg
local notation "σ" => smoothedLensSide d ρ hρ f hf
local notation "S" => baseRim d ρ f
local notation "Z" => baseDisk d ρ f
local notation "e" => smoothedSheetBase d ρ f

include hρ hf in
theorem contDiff_base : ContDiff ℝ ∞ (smoothedSheetBase d ρ f) :=
  smoothNearIdentityAtScale_contDiff d hρ (diskSheetBase_lipschitz_deviation hf)

/-- The inverse of the smoothed base diffeomorphism. -/
def baseInv : Ambient d → Ambient d :=
  (smoothNearIdentityAtScaleDiffeomorph d ρ (diskSheetBase f) hρ
    (diskSheetBase_lipschitz_deviation hf)).symm

theorem contDiff_baseInv : ContDiff ℝ ∞ (baseInv d ρ hρ f hf) :=
  (smoothNearIdentityAtScaleDiffeomorph d ρ (diskSheetBase f) hρ
    (diskSheetBase_lipschitz_deviation hf)).symm.contDiff

theorem base_symm_apply (x : Ambient d) :
    baseInv d ρ hρ f hf (smoothedSheetBase d ρ f x) = x :=
  (smoothNearIdentityAtScaleDiffeomorph d ρ (diskSheetBase f) hρ
    (diskSheetBase_lipschitz_deviation hf)).symm_apply_apply x

theorem base_apply_symm (z : Ambient d) :
    smoothedSheetBase d ρ f (baseInv d ρ hρ f hf z) = z :=
  (smoothNearIdentityAtScaleDiffeomorph d ρ (diskSheetBase f) hρ
    (diskSheetBase_lipschitz_deviation hf)).apply_symm_apply z

theorem injective_baseInv : Injective (baseInv d ρ hρ f hf) :=
  (smoothNearIdentityAtScaleDiffeomorph d ρ (diskSheetBase f) hρ
    (diskSheetBase_lipschitz_deviation hf)).symm.injective

include hρ hf in
theorem injective_fderiv_base (x : Ambient d) :
    Injective (fderiv ℝ (smoothedSheetBase d ρ f) x) :=
  injective_fderiv_of_leftInverse (h := baseInv d ρ hρ f hf)
    ((contDiff_base d ρ hρ f hf).differentiable (by simp) x)
    ((contDiff_baseInv d ρ hρ f hf).differentiable (by simp) _)
    (Eventually.of_forall (base_symm_apply d ρ hρ f hf))

theorem injective_fderiv_baseInv (z : Ambient d) :
    Injective (fderiv ℝ (baseInv d ρ hρ f hf) z) :=
  injective_fderiv_of_leftInverse (h := smoothedSheetBase d ρ f)
    ((contDiff_baseInv d ρ hρ f hf).differentiable (by simp) z)
    ((contDiff_base d ρ hρ f hf).differentiable (by simp) _)
    (Eventually.of_forall (base_apply_symm d ρ hρ f hf))

/-- The side function is regular on the base rim. -/
theorem side_regular {z : Ambient d} (hz : z ∈ S) : 0 < ‖fderiv ℝ σ z‖ := by
  have h := nearIdentityDiskDefiningFunction_derivative_bound_below _
    (smoothNearIdentityAtScale_contDiff d hρ (diskSheetBase_lipschitz_deviation hf))
    (le_refl (1/8:ℝ)) (z := z)
    (show -2*(1/8:ℝ) ≤ smoothedLensSide d ρ hρ f hf z by
      rw [(side_zero_iff d ρ hρ f hf z).mpr hz]
      norm_num)
  exact lt_of_lt_of_le (by norm_num) h

theorem rim_iff (x : Ambient d) : x ∈ S ↔ σ x = 0 := (side_zero_iff d ρ hρ f hf x).symm

/-- The nearest projection onto the base rim is smooth on the whole tube
of the proved reach. -/
theorem contDiffOn_foot (hρ₁ : ρ ≤ 1) :
    ContDiffOn ℝ ∞ (foot d ρ hρ f hf) (thickening (baseReach d ρ) S) :=
  contDiffOn_extension (smoothedLensSide_contDiff d ρ hρ f hf) (isCompact_baseRim d ρ hρ f hf)
    (rim_iff d ρ hρ f hf) (fun _ hx => side_regular d ρ hρ f hf hx)
    (baseRim_hasReach d ρ hρ f hf hρ₁)

/-- The smooth height of the cut. -/
def smoothCutHeight (w : ℝ) : Ambient d → ℝ :=
  smoothHeight (isCompact_baseRim d ρ hρ f hf) (baseReach d ρ) w
    (smoothedEquatorHeight d ρ f g hf hg)

variable {w : ℝ}

theorem contDiff_smoothCutHeight (hρ₁ : ρ ≤ 1) (hw : 0 < w) (hwR : w < baseReach d ρ) :
    ContDiff ℝ ∞ (smoothCutHeight d ρ hρ f g hf hg w) :=
  contDiff_smoothHeight _ hw hwR (contDiffOn_foot d ρ hρ f hf hρ₁)
    (smoothedEquatorHeight_spec d hρ f g hf hg).1

variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)

include hfg horder in
/-- The smooth height is admissible. -/
theorem isCutHeight_smooth (hρ₁ : ρ ≤ 1) (hw : 0 < w) (hwR : w < baseReach d ρ) :
    IsCutHeight d ρ hρ f g hf hg w (smoothCutHeight d ρ hρ f g hf hg w) where
  lower := fun z => by
    have h := abs_le.mp (abs_smoothHeight_sub_le (isCompact_baseRim d ρ hρ f hf)
      (baseReach d ρ) hw (smoothedEquatorHeight_spec d hρ f g hf hg).2.1 z)
    have hle := smoothedSheetHeight_le ρ hf hg hfg horder z
    have hm := equatorHeight_eq d ρ f g hf hg z
    simp only [NNReal.coe_one, one_mul] at h
    unfold smoothCutHeight
    linarith [h.1]
  upper := fun z => by
    have h := abs_le.mp (abs_smoothHeight_sub_le (isCompact_baseRim d ρ hρ f hf)
      (baseReach d ρ) hw (smoothedEquatorHeight_spec d hρ f g hf hg).2.1 z)
    have hle := smoothedSheetHeight_le ρ hf hg hfg horder z
    have hm := equatorHeight_eq d ρ f g hf hg z
    simp only [NNReal.coe_one, one_mul] at h
    unfold smoothCutHeight
    linarith [h.2]
  rim := fun _ hz => smoothHeight_of_mem _ (baseReach_pos d ρ hρ) w _ hz
  near := fun _ hz => smoothHeight_of_near _ _ hw _ hz
  continuous := (contDiff_smoothCutHeight d ρ hρ f g hf hg hρ₁ hw hwR).continuous

/-- The chart of the smooth cut on the whole base space. -/
def cutChart (w : ℝ) (x : Ambient d) : WithLp 2 (Ambient d × ℝ) :=
  graphPoint (smoothCutHeight d ρ hρ f g hf hg w) (smoothedSheetBase d ρ f x)

theorem contDiff_cutChart (hρ₁ : ρ ≤ 1) (hw : 0 < w) (hwR : w < baseReach d ρ) :
    ContDiff ℝ ∞ (cutChart d ρ hρ f g hf hg w) :=
  (contDiff_graphPoint (contDiff_smoothCutHeight d ρ hρ f g hf hg hρ₁ hw hwR)).comp
    (contDiff_base d ρ hρ f hf)

theorem injective_cutChart : Injective (cutChart d ρ hρ f g hf hg w) :=
  fun _ _ h => injective_base d ρ hρ f hf (graphPoint_injective _ h)

theorem cutChart_fst (x : Ambient d) :
    (cutChart d ρ hρ f g hf hg w x).fst = smoothedSheetBase d ρ f x := rfl

/-- The chart of the smooth cut is an immersion. -/
theorem injective_fderiv_cutChart (hρ₁ : ρ ≤ 1) (hw : 0 < w) (hwR : w < baseReach d ρ)
    (x : Ambient d) : Injective (fderiv ℝ (cutChart d ρ hρ f g hf hg w) x) := by
  have hfst : ContDiff ℝ ∞ (fun p : WithLp 2 (Ambient d × ℝ) => baseInv d ρ hρ f hf p.fst) :=
    (contDiff_baseInv d ρ hρ f hf).comp (fstL (Ambient d)).contDiff
  exact injective_fderiv_of_leftInverse
    (h := fun p : WithLp 2 (Ambient d × ℝ) => baseInv d ρ hρ f hf p.fst)
    ((contDiff_cutChart d ρ hρ f g hf hg hρ₁ hw hwR).differentiable (by simp) x)
    (hfst.differentiable (by simp) _)
    (Eventually.of_forall (base_symm_apply d ρ hρ f hf))

/-- The smooth cut is the image of the closed unit disk under its chart. -/
theorem cutChart_image :
    cutChart d ρ hρ f g hf hg w '' closedBall (0:Ambient d) 1 =
      gcut d ρ f (smoothCutHeight d ρ hρ f g hf hg w) := by
  unfold gcut baseDisk
  rw [image_image]
  rfl

include hfg horder in
/-- The part of the smooth cut at depth at least a collar width is a
smooth disk: it is the image of the closed unit disk under the chart of the
cut composed with a smooth collar compression of the disk. The compression
is an injective immersion on an open neighbourhood of the closed disk, maps
the closed disk into itself, and fixes every point at depth at least the
width of the correction. -/
theorem exists_core_compression (hρ₁ : ρ ≤ 1) (hw : 0 < w) (hwR : w < baseReach d ρ)
    {η b : ℝ} (hη : 0 < η) (hwb : 2*w + 2*η ≤ b) {a : ℝ} (ha : 0 < a) (haw : a ≤ w/2)
    (hne : (S).Nonempty) :
    ∃ (O : Set (Ambient d)) (K : Ambient d → Ambient d), IsOpen O ∧
      closedBall (0:Ambient d) 1 ⊆ O ∧ ContDiffOn ℝ ∞ K O ∧ InjOn K O ∧
      (∀ x ∈ O, Injective (fderiv ℝ K x)) ∧
      K '' closedBall (0:Ambient d) 1 ⊆ closedBall (0:Ambient d) 1 ∧
      (∀ x ∈ closedBall (0:Ambient d) 1, w ≤ infDist (smoothedSheetBase d ρ f x) S → K x = x) ∧
      (fun x => cutChart d ρ hρ f g hf hg w (K x)) '' closedBall (0:Ambient d) 1 =
        gcut d ρ f (smoothCutHeight d ρ hρ f g hf hg w) \ thickening a
          {p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p = 0} := by
  obtain ⟨κ, Oκ, hOκ, hsub, hκ, hκinj, hκimm, hκimage, hκid, -⟩ :=
    exists_collar_compression (smoothedLensSide_contDiff d ρ hρ f hf)
      (isCompact_baseRim d ρ hρ f hf) (rim_iff d ρ hρ f hf)
      (fun _ hx => side_regular d ρ hρ f hf hx) (baseRim_hasReach d ρ hρ f hf hρ₁) hne ha
      (show a < w by linarith) hwR
  have hbase := contDiff_base d ρ hρ f hf
  have hmapsZ : ∀ x ∈ closedBall (0:Ambient d) 1, smoothedSheetBase d ρ f x ∈ Oκ := fun x hx =>
    hsub ((side_nonpos_iff d ρ hρ f hf _).mpr ⟨x, hx, rfl⟩)
  have himage : (fun x => smoothedSheetBase d ρ f (baseInv d ρ hρ f hf (κ (smoothedSheetBase d ρ f x)))) ''
      closedBall (0:Ambient d) 1 = {z | z ∈ Z ∧ a ≤ infDist z S} := by
    have h1 : (fun x => smoothedSheetBase d ρ f (baseInv d ρ hρ f hf (κ (smoothedSheetBase d ρ f x)))) =
        fun x => κ (smoothedSheetBase d ρ f x) := by
      funext x
      exact base_apply_symm d ρ hρ f hf _
    have h2 : {z | smoothedLensSide d ρ hρ f hf z ≤ 0} = Z := by
      ext z
      exact side_nonpos_iff d ρ hρ f hf z
    rw [h1, ← image_image κ, show smoothedSheetBase d ρ f '' closedBall (0:Ambient d) 1 = Z from rfl,
      ← h2, hκimage]
    rfl
  refine ⟨smoothedSheetBase d ρ f ⁻¹' Oκ,
    fun x => baseInv d ρ hρ f hf (κ (smoothedSheetBase d ρ f x)), hOκ.preimage hbase.continuous,
    hmapsZ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_baseInv d ρ hρ f hf).comp_contDiffOn
      (hκ.comp hbase.contDiffOn (fun x hx => hx))
  · intro x hx y hy hxy
    exact injective_base d ρ hρ f hf (hκinj hx hy (injective_baseInv d ρ hρ f hf hxy))
  · intro x hx
    have hκd : DifferentiableAt ℝ κ (smoothedSheetBase d ρ f x) :=
      (hκ.contDiffAt (hOκ.mem_nhds hx)).differentiableAt (by simp)
    have hinner : DifferentiableAt ℝ (fun y => κ (smoothedSheetBase d ρ f y)) x :=
      hκd.comp x (hbase.differentiable (by simp) x)
    exact injective_fderiv_comp (g := baseInv d ρ hρ f hf)
      (h := fun y => κ (smoothedSheetBase d ρ f y))
      ((contDiff_baseInv d ρ hρ f hf).differentiable (by simp) _) hinner
      (injective_fderiv_baseInv d ρ hρ f hf _)
      (injective_fderiv_comp (g := κ) (h := smoothedSheetBase d ρ f) hκd
        (hbase.differentiable (by simp) x) (hκimm _ hx) (injective_fderiv_base d ρ hρ f hf x))
  · rintro _ ⟨x, hx, rfl⟩
    have hmem : smoothedSheetBase d ρ f (baseInv d ρ hρ f hf (κ (smoothedSheetBase d ρ f x))) ∈
        {z | z ∈ Z ∧ a ≤ infDist z S} := by
      rw [← himage]
      exact ⟨x, hx, rfl⟩
    obtain ⟨x', hx', hxe⟩ := hmem.1
    change baseInv d ρ hρ f hf (κ (smoothedSheetBase d ρ f x)) ∈ closedBall (0:Ambient d) 1
    rw [← injective_base d ρ hρ f hf hxe]
    exact hx'
  · intro x hx hwx
    change baseInv d ρ hρ f hf (κ (smoothedSheetBase d ρ f x)) = x
    rw [hκid _ ((side_nonpos_iff d ρ hρ f hf _).mpr ⟨x, hx, rfl⟩) hwx]
    exact base_symm_apply d ρ hρ f hf x
  · have hm := isCutHeight_smooth d ρ hρ f g hf hg hfg horder hρ₁ hw hwR
    rw [gcut_diff_collar d ρ hρ f g hf hg hfg horder hm hη hw hwR hwb (by linarith) haw hne,
      ← himage, image_image]
    rfl

end ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.contDiffOn_foot,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.contDiff_smoothCutHeight,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.isCutHeight_smooth,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.contDiff_cutChart,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.injective_fderiv_cutChart,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.exists_core_compression] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
