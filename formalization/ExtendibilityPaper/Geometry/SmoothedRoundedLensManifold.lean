import ExtendibilityPaper.Geometry.SmoothedRoundedLens
import ExtendibilityPaper.Geometry.SmoothSublevelManifold
import ExtendibilityPaper.Geometry.SmoothLevelHypersurface

/-! # The actual rounded lens as a smooth immersed region

An actual linear isometry identifies the Euclidean product used by the
construction with the fixed ambient model. The literal scalar sublevel and
level then inherit the atlases constructed from the proved regularity of
that same scalar function. No manifold or immersion certificate is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold NNReal

namespace ExtendibilityPaper.Geometry.SmoothedRoundedLens

theorem ambient_finrank (d : ℕ) :
    Module.finrank ℝ (WithLp 2 (Ambient d × ℝ)) = d+1 := by
  have h := (WithLp.prodContinuousLinearEquiv 2 ℝ (Ambient d) ℝ).toLinearEquiv.finrank_eq
  simpa only [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self] using h

/-- Fixed orthonormal coordinates; independent of all sheet and scale data. -/
def ambientEquiv (d : ℕ) : WithLp 2 (Ambient d × ℝ) ≃ₗᵢ[ℝ] Ambient (d+1) :=
  ((stdOrthonormalBasis ℝ (WithLp 2 (Ambient d × ℝ))).reindex
    (finCongr (ambient_finrank d))).repr

variable (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (η b : ℝ)

/-- The same actual defining function, expressed in the standard ambient. -/
def euclideanFunction (x : Ambient (d+1)) : ℝ :=
  smoothedRoundedLensFunction d ρ hρ f g hf hg η b ((ambientEquiv d).symm x)

@[simp] theorem euclideanFunction_ambientEquiv (p : WithLp 2 (Ambient d × ℝ)) :
    euclideanFunction d ρ hρ f g hf hg η b (ambientEquiv d p) =
      smoothedRoundedLensFunction d ρ hρ f g hf hg η b p := by
  simp only [euclideanFunction, LinearIsometryEquiv.symm_apply_apply]

theorem euclideanFunction_contDiff : ContDiff ℝ ∞ (euclideanFunction d ρ hρ f g hf hg η b) :=
  (smoothedRoundedLensFunction_contDiff d ρ hρ f g hf hg η b).comp
    (ambientEquiv d).symm.toContinuousLinearEquiv.contDiff

theorem euclideanFunction_hasFDerivAt (x : Ambient (d+1)) :
    HasFDerivAt (euclideanFunction d ρ hρ f g hf hg η b)
      ((fderiv ℝ (smoothedRoundedLensFunction d ρ hρ f g hf hg η b)
        ((ambientEquiv d).symm x)).comp
          (ambientEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap) x :=
  ((smoothedRoundedLensFunction_contDiff d ρ hρ f g hf hg η b).differentiable
    (by simp) _).hasFDerivAt.comp x (ambientEquiv d).symm.toContinuousLinearEquiv.hasFDerivAt

/-- Isometric coordinate transport preserves the derivative norm exactly. -/
theorem euclideanFunction_fderiv_norm (x : Ambient (d+1)) :
    ‖fderiv ℝ (euclideanFunction d ρ hρ f g hf hg η b) x‖ =
      ‖fderiv ℝ (smoothedRoundedLensFunction d ρ hρ f g hf hg η b)
        ((ambientEquiv d).symm x)‖ := by
  rw [(euclideanFunction_hasFDerivAt d ρ hρ f g hf hg η b x).fderiv]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ (ambientEquiv d).symm

/-- The literal closed rounded lens and its literal zero-level boundary. -/
abbrev Source := {x : Ambient (d+1) | euclideanFunction d ρ hρ f g hf hg η b x ≤ 0}
abbrev Boundary := {x : Ambient (d+1) | euclideanFunction d ρ hρ f g hf hg η b x = 0}

theorem source_image :
    ambientEquiv d '' smoothedRoundedLens d ρ hρ f g hf hg η b =
      {x | euclideanFunction d ρ hρ f g hf hg η b x ≤ 0} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    change euclideanFunction d ρ hρ f g hf hg η b (ambientEquiv d p) ≤ 0
    rw [euclideanFunction_ambientEquiv]
    exact hp
  · intro hx
    exact ⟨(ambientEquiv d).symm x, hx, (ambientEquiv d).apply_symm_apply x⟩

theorem boundary_image :
    ambientEquiv d '' {p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p = 0} =
      {x | euclideanFunction d ρ hρ f g hf hg η b x = 0} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa only [mem_ofPred_eq, euclideanFunction_ambientEquiv] using hp
  · intro hx
    exact ⟨(ambientEquiv d).symm x, hx, (ambientEquiv d).apply_symm_apply x⟩

/-- The old and new closed lenses are the same subset up to the actual
fixed ambient isometry; this also transports any later ball parametrization. -/
def sourceHomeomorph :
    (smoothedRoundedLens d ρ hρ f g hf hg η b) ≃ₜ Source d ρ hρ f g hf hg η b :=
  (ambientEquiv d).toHomeomorph.subtype (fun p => by
    change smoothedRoundedLensFunction d ρ hρ f g hf hg η b p ≤ 0 ↔
      euclideanFunction d ρ hρ f g hf hg η b (ambientEquiv d p) ≤ 0
    rw [euclideanFunction_ambientEquiv])

def boundaryHomeomorph :
    {p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p = 0} ≃ₜ
      Boundary d ρ hρ f g hf hg η b :=
  (ambientEquiv d).toHomeomorph.subtype (fun p => by
    change smoothedRoundedLensFunction d ρ hρ f g hf hg η b p = 0 ↔
      euclideanFunction d ρ hρ f g hf hg η b (ambientEquiv d p) = 0
    rw [euclideanFunction_ambientEquiv])

@[simp] theorem sourceHomeomorph_apply_coe
    (p : smoothedRoundedLens d ρ hρ f g hf hg η b) :
    (sourceHomeomorph d ρ hρ f g hf hg η b p).val = ambientEquiv d p.val := rfl

@[simp] theorem boundaryHomeomorph_apply_coe
    (p : {p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p = 0}) :
    (boundaryHomeomorph d ρ hρ f g hf hg η b p).val = ambientEquiv d p.val := rfl

variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)
variable (hη : 0 < η) (hηsmall : η ≤ 1/8) (hb : 4*η ≤ b)
include hfg horder hη hηsmall hb

theorem euclideanFunction_level_regular (x : Boundary d ρ hρ f g hf hg η b) :
    (1/5:ℝ) ≤ ‖fderiv ℝ (euclideanFunction d ρ hρ f g hf hg η b) x.val‖ := by
  rw [euclideanFunction_fderiv_norm]
  exact smoothedRoundedLensFunction_level_regular hρ hf hg hfg horder hη hηsmall hb _ x.property

theorem euclideanFunction_level_positive (x : Boundary d ρ hρ f g hf hg η b) :
    0 < ‖fderiv ℝ (euclideanFunction d ρ hρ f g hf hg η b) x.val‖ :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/5)
    (euclideanFunction_level_regular d ρ hρ f g hf hg η b hfg horder hη hηsmall hb x)

omit hηsmall in
theorem isCompact_source :
    IsCompact {x : Ambient (d+1) | euclideanFunction d ρ hρ f g hf hg η b x ≤ 0} := by
  rw [← source_image]
  exact (isCompact_smoothedRoundedLens hρ hf hg hfg horder hη (by linarith)).image
    (ambientEquiv d).continuous

omit hηsmall in
theorem isCompact_boundary :
    IsCompact {x : Ambient (d+1) | euclideanFunction d ρ hρ f g hf hg η b x = 0} := by
  rw [← boundary_image]
  exact (isCompact_smoothedRoundedLens_level hρ hf hg hfg horder hη (by linarith)).image
    (ambientEquiv d).continuous

local notation "Φ" => euclideanFunction d ρ hρ f g hf hg η b
local notation "hΦ" => euclideanFunction_contDiff d ρ hρ f g hf hg η b
local notation "hReg" => euclideanFunction_level_positive d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
local notation "M" => Source d ρ hρ f g hf hg η b
local notation "N" => Boundary d ρ hρ f g hf hg η b

/-- The actual halfspace atlas supplied by scalar sublevel flattening. -/
@[instance_reducible] def sourceChartedSpace : ChartedSpace (EuclideanHalfSpace (d+1)) M :=
  SmoothSublevel.sublevelChartedSpace hΦ hReg

/-- The actual zero-level atlas, in the fixed horizontal Euclidean model. -/
@[instance_reducible] def boundaryChartedSpace : ChartedSpace (Ambient (d+1-1)) N :=
  SmoothLevel.levelChartedSpace hΦ hReg

local notation "sourceAtlas" => sourceChartedSpace d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
local notation "boundaryAtlas" => boundaryChartedSpace d ρ hρ f g hf hg η b hfg horder hη hηsmall hb

theorem source_isManifold :
    letI := sourceAtlas
    IsManifold (𝓡∂ (d+1)) ∞ M :=
  SmoothSublevel.sublevel_isManifold hΦ hReg

theorem boundary_isManifold :
    letI := boundaryAtlas
    IsManifold (𝓡 (d+1-1)) ∞ N :=
  SmoothLevel.level_isManifold hΦ hReg

/-- The genuine immersed region is the literal ambient inclusion. -/
def immersion :
    letI := sourceAtlas
    letI := boundaryAtlas
    ImmersedRegion (d+1) M N :=
  SmoothSublevel.immersedRegion hΦ hReg

@[simp] theorem immersion_map (x : M) :
    letI := sourceAtlas
    letI := boundaryAtlas
    (immersion d ρ hρ f g hf hg η b hfg horder hη hηsmall hb).map x = x.val := rfl

@[simp] theorem immersion_boundaryMap (x : N) :
    letI := sourceAtlas
    letI := boundaryAtlas
    (immersion d ρ hρ f g hf hg η b hfg horder hη hηsmall hb).boundaryMap x = x.val := rfl

theorem immersion_isClosedEmbedding :
    letI := sourceAtlas
    letI := boundaryAtlas
    Topology.IsClosedEmbedding
      (immersion d ρ hρ f g hf hg η b hfg horder hη hηsmall hb).map :=
  SmoothSublevel.isClosedEmbedding_sublevel_coe hΦ

/-- The actual smooth normalized gradient of the defining function. -/
def normal :
    letI := sourceAtlas
    letI := boundaryAtlas
    (immersion d ρ hρ f g hf hg η b hfg horder hη hηsmall hb).UnitNormal := by
  letI := sourceAtlas
  letI := boundaryAtlas
  exact {
    map := SmoothLevel.levelNormalMap hΦ hReg
    norm_one x := SmoothLevel.norm_normal Φ (hReg x)
    orthogonal x v := SmoothLevel.level_normal_orthogonal hΦ hReg x v }

@[simp] theorem normal_map (x : N) :
    letI := sourceAtlas
    letI := boundaryAtlas
    (normal d ρ hρ f g hf hg η b hfg horder hη hηsmall hb).map x =
      SmoothLevel.normal Φ x.val := rfl

omit hηsmall in
theorem source_compactSpace : CompactSpace M :=
  isCompact_iff_compactSpace.mp (isCompact_source d ρ hρ f g hf hg η b hfg horder hη hb)

omit hηsmall in
theorem boundary_compactSpace : CompactSpace N :=
  isCompact_iff_compactSpace.mp (isCompact_boundary d ρ hρ f g hf hg η b hfg horder hη hb)

end ExtendibilityPaper.Geometry.SmoothedRoundedLens

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.ambientEquiv,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.euclideanFunction_contDiff,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.euclideanFunction_fderiv_norm,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.sourceHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.boundaryHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.euclideanFunction_level_regular,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.isCompact_source,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.isCompact_boundary,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.source_isManifold,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.boundary_isManifold,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.immersion,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.immersion_map,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.immersion_boundaryMap,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.immersion_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.normal,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.normal_map,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.source_compactSpace,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.boundary_compactSpace] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
