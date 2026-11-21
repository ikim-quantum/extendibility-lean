import ExtendibilityPaper.Geometry.SmoothedRoundedLens
import ExtendibilityPaper.Geometry.SmoothMaximumZeroProfile

/-! # Explicit closed-ball topology of the actual rounded lens

The zero threshold of the actual nested smooth maximum gives literal vertical
intervals, with positive continuous width. The homeomorphism retains the
physical base and the affine vertical parameter. This is a topological
homeomorphism, not an assertion about a smooth disk parametrization.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff NNReal
namespace ExtendibilityPaper.Geometry

section VerticalProfile
variable {E : Type*}

def roundedGraphLensLower (η b : ℝ) (hη : 0 < η) (ψ lower : E → ℝ) (z : E) : ℝ :=
  lower z - b - smoothMaximumZeroThreshold η hη (ψ z)

def roundedGraphLensUpper (η b : ℝ) (hη : 0 < η) (ψ upper : E → ℝ) (z : E) : ℝ :=
  upper z + b + smoothMaximumZeroThreshold η hη (ψ z)

theorem roundedGraphLens_vertical_gap {η b : ℝ} (hη : 0 < η) (hb : 4*η ≤ b)
    (ψ lower upper : E → ℝ) {z : E} (horder : lower z ≤ upper z) :
    roundedGraphLensLower η b hη ψ lower z < roundedGraphLensUpper η b hη ψ upper z := by
  have hθ := (smoothMaximumZeroThreshold_mem hη (ψ z)).1
  unfold roundedGraphLensLower roundedGraphLensUpper
  linarith

theorem roundedGraphLens_mem_iff_vertical {η b : ℝ} (hη : 0 < η) (hb : 4*η ≤ b)
    (ψ lower upper : E → ℝ) (horder : ∀ z, lower z ≤ upper z)
    (p : WithLp 2 (E × ℝ)) :
    p ∈ roundedGraphLens η b ψ lower upper ↔
      ψ p.fst ≤ 0 ∧ roundedGraphLensLower η b hη ψ lower p.fst ≤ p.snd ∧
        p.snd ≤ roundedGraphLensUpper η b hη ψ upper p.fst := by
  have hfiber (hψ : ψ p.fst ≤ 0) :
      roundedGraphLensFunction η b ψ lower upper p ≤ 0 ↔
        roundedGraphLensLower η b hη ψ lower p.fst ≤ p.snd ∧
          p.snd ≤ roundedGraphLensUpper η b hη ψ upper p.fst := by
    let mid := (lower p.fst + upper p.fst)/2
    let H := (upper p.fst - lower p.fst)/2 + b
    let t := p.snd-mid
    have hH : 2*η ≤ H := by dsimp [H]; linarith [horder p.fst]
    have hh := smoothMaximumZeroThreshold_nested_nonpos_iff hη hψ hH t
    have he : smoothMaximum η (ψ p.fst) (smoothMaximum η (-t-H) (t-H)) =
        roundedGraphLensFunction η b ψ lower upper p := by
      unfold roundedGraphLensFunction
      congr 1
      congr 1 <;> dsimp [t, H, mid] <;> ring
    rw [he] at hh
    rw [hh, abs_le]
    dsimp [t, H, mid, roundedGraphLensLower, roundedGraphLensUpper]
    constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
  constructor
  · intro hp
    have hψ := (roundedGraphLens_subset_constraints hη b ψ lower upper hp).1
    exact ⟨hψ, (hfiber hψ).mp hp⟩
  · rintro ⟨hψ, hp⟩
    exact (hfiber hψ).mpr hp

variable [TopologicalSpace E]

theorem continuous_roundedGraphLensLower {η b : ℝ} (hη : 0 < η)
    {ψ lower : E → ℝ} (hψ : Continuous ψ) (hl : Continuous lower) :
    Continuous (roundedGraphLensLower η b hη ψ lower) :=
  (hl.sub continuous_const).sub ((smoothMaximumZeroThreshold_continuous hη).comp hψ)

theorem continuous_roundedGraphLensUpper {η b : ℝ} (hη : 0 < η)
    {ψ upper : E → ℝ} (hψ : Continuous ψ) (hu : Continuous upper) :
    Continuous (roundedGraphLensUpper η b hη ψ upper) :=
  (hu.add continuous_const).add ((smoothMaximumZeroThreshold_continuous hη).comp hψ)

end VerticalProfile

section VerticalHomeomorph
variable {X E : Type*} [TopologicalSpace X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {η b : ℝ} (hη : 0 < η) (hb : 4*η ≤ b)
variable (e : X ≃ₜ E) (S : Set X) (ψ lower upper : E → ℝ)
variable (hbase : ∀ z, ψ z ≤ 0 ↔ z ∈ e '' S)
variable (hψ : Continuous ψ) (hl : Continuous lower) (hu : Continuous upper)
variable (horder : ∀ z, lower z ≤ upper z)

include hb hbase horder in
omit [NormedSpace ℝ E] in
theorem roundedGraphLens_eq_image_verticalIntervalRegion :
    roundedGraphLens η b ψ lower upper = WithLp.toLp 2 ''
      verticalIntervalRegion (e '' S) (roundedGraphLensLower η b hη ψ lower)
        (roundedGraphLensUpper η b hη ψ upper) := by
  ext p
  constructor
  · intro hp
    have hh := (roundedGraphLens_mem_iff_vertical hη hb ψ lower upper horder p).mp hp
    exact ⟨(p.fst, p.snd), ⟨(hbase p.fst).mp hh.1, hh.2⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact (roundedGraphLens_mem_iff_vertical hη hb ψ lower upper horder _).mpr
      ⟨(hbase p.1).mpr hp.1, hp.2⟩

/-- The explicit actual base map followed by the exact rounded vertical
intervals. The Euclidean product coordinates are retained literally. -/
def roundedGraphLensHomeomorphOver : (S × Icc (0 : ℝ) 1) ≃ₜ
    roundedGraphLens η b ψ lower upper :=
  (verticalIntervalHomeomorphOver e S
    (roundedGraphLensLower η b hη ψ lower) (roundedGraphLensUpper η b hη ψ upper)
    (continuous_roundedGraphLensLower hη hψ hl) (continuous_roundedGraphLensUpper hη hψ hu)
    (fun z _ => roundedGraphLens_vertical_gap hη hb ψ lower upper (horder z))).trans
    (((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toHomeomorph.isEmbedding.homeomorphImage
      (verticalIntervalRegion (e '' S) (roundedGraphLensLower η b hη ψ lower)
        (roundedGraphLensUpper η b hη ψ upper))).trans
      (Homeomorph.setCongr
        (roundedGraphLens_eq_image_verticalIntervalRegion hη hb e S ψ lower upper hbase horder).symm))

@[simp] theorem roundedGraphLensHomeomorphOver_apply (p : S × Icc (0 : ℝ) 1) :
    (roundedGraphLensHomeomorphOver hη hb e S ψ lower upper hbase hψ hl hu horder p).val =
      WithLp.toLp 2 (e p.1.val,
        (1-p.2.val) * roundedGraphLensLower η b hη ψ lower (e p.1.val) +
          p.2.val * roundedGraphLensUpper η b hη ψ upper (e p.1.val)) := by
  change WithLp.toLp 2 ((verticalIntervalHomeomorphOver e S
    (roundedGraphLensLower η b hη ψ lower) (roundedGraphLensUpper η b hη ψ upper)
    (continuous_roundedGraphLensLower hη hψ hl) (continuous_roundedGraphLensUpper hη hψ hu)
    (fun z _ => roundedGraphLens_vertical_gap hη hb ψ lower upper (horder z)) p).val) = _
  rw [verticalIntervalHomeomorphOver_apply]

end VerticalHomeomorph

section ActualSmoothedLens
variable {d : ℕ} {ρ η b : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (hb : 4*η ≤ b)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)

theorem smoothedLensSide_apply_base (x : Ambient d) :
    smoothedLensSide d ρ hρ f hf (smoothedSheetBase d ρ f x) = ‖x‖^2-1 := by
  simp only [smoothedLensSide, nearIdentityDiskDefiningFunction, nearIdentityInverse_left]

/-- Cylinder coordinates on the literal rounded lens defined from the raw
microscopic sheets, using the actual smoothed base diffeomorphism. -/
def smoothedRoundedLensHomeomorph :
    (closedBall (0 : Ambient d) 1 × Icc (0 : ℝ) 1) ≃ₜ
      smoothedRoundedLens d ρ hρ f g hf hg η b :=
  roundedGraphLensHomeomorphOver hη hb
    (smoothNearIdentityAtScaleDiffeomorph d ρ (diskSheetBase f) hρ
      (diskSheetBase_lipschitz_deviation hf)).toHomeomorph
    (closedBall (0 : Ambient d) 1) (smoothedLensSide d ρ hρ f hf)
    (smoothedSheetHeight d ρ f hf) (smoothedSheetHeight d ρ g hg)
    (smoothedLensSide_nonpos_iff d ρ hρ f hf)
    (smoothedLensSide_contDiff d ρ hρ f hf).continuous
    (smoothedSheetHeight_spec d hρ f hf).1.continuous
    (smoothedSheetHeight_spec d hρ g hg).1.continuous
    (smoothedSheetHeight_le ρ hf hg hfg horder)

/-- The parametrization explicitly retains the raw disk coordinate and the
interval parameter, for later hemisphere and pointwise comparison proofs. -/
@[simp] theorem smoothedRoundedLensHomeomorph_apply
    (p : closedBall (0 : Ambient d) 1 × Icc (0 : ℝ) 1) :
    (smoothedRoundedLensHomeomorph hρ hη hb f g hf hg hfg horder p).val =
      WithLp.toLp 2 (smoothedSheetBase d ρ f p.1.val,
        (1-p.2.val) *
          (smoothedSheetHeight d ρ f hf (smoothedSheetBase d ρ f p.1.val) - b -
            smoothMaximumZeroThreshold η hη
              (‖p.1.val‖^2-1)) +
        p.2.val *
          (smoothedSheetHeight d ρ g hg (smoothedSheetBase d ρ f p.1.val) + b +
            smoothMaximumZeroThreshold η hη
              (‖p.1.val‖^2-1))) := by
  have hh := roundedGraphLensHomeomorphOver_apply hη hb
    (smoothNearIdentityAtScaleDiffeomorph d ρ (diskSheetBase f) hρ
      (diskSheetBase_lipschitz_deviation hf)).toHomeomorph
    (closedBall (0 : Ambient d) 1) (smoothedLensSide d ρ hρ f hf)
    (smoothedSheetHeight d ρ f hf) (smoothedSheetHeight d ρ g hg)
    (smoothedLensSide_nonpos_iff d ρ hρ f hf)
    (smoothedLensSide_contDiff d ρ hρ f hf).continuous
    (smoothedSheetHeight_spec d hρ f hf).1.continuous
    (smoothedSheetHeight_spec d hρ g hg).1.continuous
    (smoothedSheetHeight_le ρ hf hg hfg horder) p
  change (smoothedRoundedLensHomeomorph hρ hη hb f g hf hg hfg horder p).val =
    WithLp.toLp 2 (smoothedSheetBase d ρ f p.1.val,
      (1-p.2.val) * roundedGraphLensLower η b hη (smoothedLensSide d ρ hρ f hf)
        (smoothedSheetHeight d ρ f hf) (smoothedSheetBase d ρ f p.1.val) +
      p.2.val * roundedGraphLensUpper η b hη (smoothedLensSide d ρ hρ f hf)
        (smoothedSheetHeight d ρ g hg) (smoothedSheetBase d ρ f p.1.val)) at hh
  simpa only [roundedGraphLensLower, roundedGraphLensUpper, smoothedLensSide_apply_base] using hh

/-- A genuine homeomorphism from the standard closed Euclidean (d+1)-ball
onto the actual rounded body. It asserts no smoothness of this map. -/
def smoothedRoundedLensClosedBallHomeomorph :
    closedBall (0 : Ambient (d+1)) 1 ≃ₜ smoothedRoundedLens d ρ hρ f g hf hg η b :=
  (euclideanClosedCylinderBallHomeomorph d).symm.trans
    (smoothedRoundedLensHomeomorph hρ hη hb f g hf hg hfg horder)

end ActualSmoothedLens
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.roundedGraphLens_vertical_gap,
      ``ExtendibilityPaper.Geometry.roundedGraphLens_mem_iff_vertical,
      ``ExtendibilityPaper.Geometry.continuous_roundedGraphLensLower,
      ``ExtendibilityPaper.Geometry.continuous_roundedGraphLensUpper,
      ``ExtendibilityPaper.Geometry.roundedGraphLensHomeomorphOver,
      ``ExtendibilityPaper.Geometry.roundedGraphLensHomeomorphOver_apply,
      ``ExtendibilityPaper.Geometry.smoothedLensSide_apply_base,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensHomeomorph,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensClosedBallHomeomorph] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
