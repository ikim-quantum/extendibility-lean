import ExtendibilityPaper.Geometry.SmoothedRoundedLensDiskDiffeomorph
import ExtendibilityPaper.Geometry.SmoothDiskAmbientDiffeomorph
import ExtendibilityPaper.Geometry.SmoothDiskRegularLevelTameness
import ExtendibilityPaper.Geometry.SmoothedRoundedLensCollar
import ExtendibilityPaper.Geometry.CanonicalAmbientSplit

/-! A genuine smooth disk embedding for the rounded replacement. The source
uses the canonical last-coordinate split, so the marked equator is literal.
Boundary tameness is derived from the actual scalar level estimates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothedRoundedLens

variable (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (η b : ℝ)
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)
variable (hη : 0 < η) (hηsmall : η ≤ 1/8) (hb : 4*η ≤ b)

def diskAmbientDiffeomorph :
    Diffeomorph (𝓡 (d+1)) (𝓡 (d+1)) (Ambient (d+1)) (Ambient (d+1)) ∞ :=
  ((CanonicalAmbientSplit.split d).toContinuousLinearEquiv.toDiffeomorph.trans
    (smoothedRoundedLensDiskDiffeomorph hρ f g hf hg hfg horder hη hηsmall hb)).trans
      (ambientEquiv d).toContinuousLinearEquiv.toDiffeomorph

def diskEmbedding : SmoothDiskEmbedding (d+1) :=
  SmoothDiskEmbedding.ofAmbientDiffeomorph
    (diskAmbientDiffeomorph d ρ hρ f g hf hg η b hfg horder hη hηsmall hb)

local notation "F" => diskEmbedding d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
local notation "D" => smoothedRoundedLensDiskDiffeomorph hρ f g hf hg hfg horder hη hηsmall hb
local notation "Φ" => euclideanFunction d ρ hρ f g hf hg η b

theorem diskEmbedding_image : (F).image = {x | Φ x≤0} := by
  rw [diskEmbedding,SmoothDiskEmbedding.ofAmbientDiffeomorph_image]
  change (ambientEquiv d ∘ (D ∘ CanonicalAmbientSplit.split d)) '' closedBall 0 1 = _
  rw [image_comp,image_comp,CanonicalAmbientSplit.image_closedBall,
    smoothedRoundedLensDiskDiffeomorph_image_closedBall]
  exact source_image d ρ hρ f g hf hg η b

theorem diskEmbedding_boundary_range : range (F).boundaryMap = {x | Φ x=0} := by
  rw [diskEmbedding,SmoothDiskEmbedding.ofAmbientDiffeomorph_boundary_range]
  change (ambientEquiv d ∘ (D ∘ CanonicalAmbientSplit.split d)) '' sphere 0 1 = _
  rw [image_comp,image_comp,CanonicalAmbientSplit.image_sphere,
    smoothedRoundedLensDiskDiffeomorph_image_sphere]
  exact boundary_image d ρ hρ f g hf hg η b

theorem diskEmbedding_equator : (F).equator (Fin.last d) =
    ambientEquiv d '' smoothedEquator d ρ f g hf hg := by
  rw [diskEmbedding,SmoothDiskEmbedding.ofAmbientDiffeomorph_equator]
  change (ambientEquiv d ∘ (D ∘ CanonicalAmbientSplit.split d)) ''
    {x : Ambient (d+1) | ‖x‖=1 ∧ x (Fin.last d)=0} = _
  simp only [← mem_sphere_zero_iff_norm]
  rw [image_comp,image_comp,CanonicalAmbientSplit.image_equator]
  have he : {p : WithLp 2 (Ambient d × ℝ) | p∈sphere 0 1 ∧ p.snd=0} =
      {p : WithLp 2 (Ambient d × ℝ) | ‖p.fst‖=1 ∧ p.snd=0} := by
    ext p
    constructor
    · rintro ⟨hp,hz⟩
      refine ⟨?_,hz⟩
      have hp' : p=WithLp.toLp 2 (p.fst,0) := congrArg (WithLp.toLp 2) (Prod.ext rfl hz)
      have hn := congrArg norm hp'
      rw [WithLp.norm_toLp_fst] at hn
      exact hn.symm.trans (mem_sphere_zero_iff_norm.mp hp)
    · rintro ⟨hp,hz⟩
      refine ⟨?_,hz⟩
      have hp' : p=WithLp.toLp 2 (p.fst,0) := congrArg (WithLp.toLp 2) (Prod.ext rfl hz)
      have hn := congrArg norm hp'
      rw [WithLp.norm_toLp_fst] at hn
      exact mem_sphere_zero_iff_norm.mpr (hn.trans hp)
  rw [he,smoothedRoundedLensDiskDiffeomorph_equator_image]

/-- Actual hypersurface tameness of the actual smooth disk, with no supplied
normal, collar, tube or disk-regularity certificate. -/
theorem diskEmbedding_isTameBoundary : (F).IsTameBoundary (collarRadius d ρ hρ η hη) := by
  apply (F).isTameBoundary_of_boundary_eq_level
    (euclideanFunction_contDiff d ρ hρ f g hf hg η b)
    (fun x hx => euclideanFunction_level_positive d ρ hρ f g hf hg η b hfg horder hη hηsmall hb ⟨x,hx⟩)
    (diskEmbedding_boundary_range d ρ hρ f g hf hg η b hfg horder hη hηsmall hb)
    (collarRadius_pos d ρ hρ η hη)
  · intro x hx v
    exact euclidean_normal_shape_bound d ρ hρ f g hf hg η b hfg horder hη hηsmall hb ⟨x,hx⟩ v
  · exact euclidean_normalMap_injOn d ρ hρ f g hf hg η b hfg horder hη hηsmall hb

end ExtendibilityPaper.Geometry.SmoothedRoundedLens

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothedRoundedLens.diskAmbientDiffeomorph,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.diskEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.diskEmbedding_image,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.diskEmbedding_boundary_range,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.diskEmbedding_equator,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.diskEmbedding_isTameBoundary] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
