import ExtendibilityPaper.SectionNine.ReverseEquatorialHalfStretch
import ExtendibilityPaper.Geometry.SmoothedRoundedLensDiskDiffeomorph

/-! # The half-ball chart of the rounded lens along the smooth cut

The standard radial parametrization of the rounded cylinder followed by the
stretch with the smooth cut height is a global smooth diffeomorphism. It
carries the closed unit ball onto the rounded lens, the unit sphere onto
its boundary, the flat equatorial disk onto the smooth cut, and the two
closed half-balls onto the two capped pieces. Thus each capped piece is a
smooth half-ball with its flat face on the cut. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff NNReal Manifold
namespace ExtendibilityPaper.SectionNine.ReverseEquatorialHalf
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.SmoothedRoundedLens
open ExtendibilityPaper.SectionNine.ReverseEquatorialCut
open ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth

theorem image_setOf_of_iff {X Y : Type*} (D : X ≃ Y) {P : X → Prop} {Q : Y → Prop}
    (h : ∀ p, Q (D p) ↔ P p) : D '' {p | P p} = {q | Q q} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (h p).mpr hp
  · intro hq
    exact ⟨D.symm q, (h _).mp (by rw [D.apply_symm_apply]; exact hq), D.apply_symm_apply q⟩

variable (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (η b : ℝ)
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)
variable (hη : 0 < η) (hηsmall : η ≤ 1/8) (hb : 4*η ≤ b)
variable {w : ℝ}

local notation "lo" => smoothedSheetHeight d ρ f hf
local notation "up" => smoothedSheetHeight d ρ g hg
local notation "Φ" => smoothedRoundedLensFunction d ρ hρ f g hf hg η b
local notation "K" => smoothedRoundedLens d ρ hρ f g hf hg η b
local notation "m" => smoothCutHeight d ρ hρ f g hf hg w

include hfg horder hb hη in
/-- The data of the stretch for the smooth cut height. -/
theorem stretchData_smooth (hρ₁ : ρ ≤ 1) (hw : 0 < w) (hwR : w < baseReach d ρ)
    (hw3 : 3*w < b - η) : StretchData (b - η) w lo up m where
  pos := by linarith
  width_nonneg := hw.le
  width_lt := hw3
  lower_smooth := (smoothedSheetHeight_spec d hρ f hf).1
  upper_smooth := (smoothedSheetHeight_spec d hρ g hg).1
  height_smooth := contDiff_smoothCutHeight d ρ hρ f g hf hg hρ₁ hw hwR
  lower_le := (isCutHeight_smooth d ρ hρ f g hf hg hfg horder hρ₁ hw hwR).lower
  le_upper := (isCutHeight_smooth d ρ hρ f g hf hg hfg horder hρ₁ hw hwR).upper

/-- The half-ball chart in the product coordinates of the lens. -/
def halfLensDiffeomorph (hρ₁ : ρ ≤ 1) (hw : 0 < w) (hwR : w < baseReach d ρ)
    (hw3 : 3*w < b - η) :
    Diffeomorph 𝓘(ℝ,WithLp 2 (Ambient d × ℝ)) 𝓘(ℝ,WithLp 2 (Ambient d × ℝ))
      (WithLp 2 (Ambient d × ℝ)) (WithLp 2 (Ambient d × ℝ)) ∞ :=
  (standardRoundedCylinderDiffeomorph hη hηsmall hb).trans
    (cutLensDiffeomorph (stretchData_smooth d ρ hρ f g hf hg η b hfg horder hη hb hρ₁ hw hwR hw3)
      (smoothNearIdentityAtScaleDiffeomorph d ρ (diskSheetBase f) hρ
        (diskSheetBase_lipschitz_deviation hf)))

section Images
variable (hρ₁ : ρ ≤ 1) (hw : 0 < w) (hwR : w < baseReach d ρ) (hw3 : 3*w < b - η)

local notation "D" => halfLensDiffeomorph d ρ hρ f g hf hg η b hfg horder hη hηsmall hb hρ₁ hw hwR hw3

theorem halfLensDiffeomorph_image_closedBall : D '' closedBall 0 1 = K := by
  unfold halfLensDiffeomorph
  rw [Diffeomorph.coe_trans, image_comp, standardRoundedCylinderDiffeomorph_image_closedBall]
  exact cutLensDiffeomorph_image _ _ hη hb le_rfl (smoothedSheetHeight_le ρ hf hg hfg horder)
    (smoothedLensSide_apply_base hρ f hf)

theorem halfLensDiffeomorph_mem_iff (p : WithLp 2 (Ambient d × ℝ)) : D p ∈ K ↔ ‖p‖ ≤ 1 := by
  rw [← halfLensDiffeomorph_image_closedBall d ρ hρ f g hf hg η b hfg horder hη hηsmall hb hρ₁ hw
    hwR hw3, (show Function.Injective (⇑(D)) from (D).injective).mem_set_image,
    mem_closedBall_zero_iff]

theorem halfLensDiffeomorph_image_sphere : D '' sphere 0 1 = {p | Φ p = 0} := by
  have hs : sphere (0:WithLp 2 (Ambient d × ℝ)) 1 = frontier (closedBall 0 1) := by
    rw [frontier_closedBall]
    norm_num
  rw [hs]
  change (D).toHomeomorph '' frontier (closedBall 0 1) = _
  rw [(D).toHomeomorph.image_frontier]
  change frontier (D '' closedBall 0 1) = _
  rw [halfLensDiffeomorph_image_closedBall]
  exact SmoothLevel.frontier_closedSublevel
    (smoothedRoundedLensFunction_contDiff d ρ hρ f g hf hg η b).continuous
    (fun x hx => by
      have hh := smoothedRoundedLensFunction_level_regular hρ hf hg hfg horder hη hηsmall hb x hx
      exact fun he => by rw [he, norm_zero] at hh; norm_num at hh)

theorem halfLensDiffeomorph_level_iff (p : WithLp 2 (Ambient d × ℝ)) : Φ (D p) = 0 ↔ ‖p‖ = 1 := by
  have h : D p ∈ D '' sphere 0 1 ↔ Φ (D p) = 0 := by
    rw [halfLensDiffeomorph_image_sphere d ρ hρ f g hf hg η b hfg horder hη hηsmall hb hρ₁ hw
      hwR hw3]
    rfl
  rw [← h, (show Function.Injective (⇑(D)) from (D).injective).mem_set_image,
    mem_sphere_zero_iff_norm]

theorem halfLensDiffeomorph_above_iff (p : WithLp 2 (Ambient d × ℝ)) :
    m (D p).fst ≤ (D p).snd ↔ 0 ≤ p.snd := by
  have h1 := cutLensDiffeomorph_above_iff
    (stretchData_smooth d ρ hρ f g hf hg η b hfg horder hη hb hρ₁ hw hwR hw3)
    (smoothNearIdentityAtScaleDiffeomorph d ρ (diskSheetBase f) hρ
      (diskSheetBase_lipschitz_deviation hf))
    (standardRoundedCylinderDiffeomorph hη hηsmall hb p)
  have h2 := standardRoundedCylinderDiffeomorph_snd_nonneg_iff hη hηsmall hb p
  rw [← h2, ← h1]
  exact Iff.rfl

theorem halfLensDiffeomorph_below_iff (p : WithLp 2 (Ambient d × ℝ)) :
    (D p).snd ≤ m (D p).fst ↔ p.snd ≤ 0 := by
  have h1 := cutLensDiffeomorph_below_iff
    (stretchData_smooth d ρ hρ f g hf hg η b hfg horder hη hb hρ₁ hw hwR hw3)
    (smoothNearIdentityAtScaleDiffeomorph d ρ (diskSheetBase f) hρ
      (diskSheetBase_lipschitz_deviation hf))
    (standardRoundedCylinderDiffeomorph hη hηsmall hb p)
  have h2 := standardRoundedCylinderDiffeomorph_snd_nonpos_iff hη hηsmall hb p
  rw [← h2, ← h1]
  exact Iff.rfl

/-- The closed upper half-ball goes onto the piece above the cut. -/
theorem halfLensDiffeomorph_image_upper :
    D '' {p | ‖p‖ ≤ 1 ∧ 0 ≤ p.snd} = gupper d ρ hρ f g hf hg η b m :=
  image_setOf_of_iff (D).toEquiv (Q := fun q => q ∈ K ∧ m q.fst ≤ q.snd) fun p => by
    change (D p ∈ K ∧ m (D p).fst ≤ (D p).snd) ↔ _
    rw [halfLensDiffeomorph_mem_iff, halfLensDiffeomorph_above_iff]

/-- The closed lower half-ball goes onto the piece below the cut. -/
theorem halfLensDiffeomorph_image_lower :
    D '' {p | ‖p‖ ≤ 1 ∧ p.snd ≤ 0} = glower d ρ hρ f g hf hg η b m :=
  image_setOf_of_iff (D).toEquiv (Q := fun q => q ∈ K ∧ q.snd ≤ m q.fst) fun p => by
    change (D p ∈ K ∧ (D p).snd ≤ m (D p).fst) ↔ _
    rw [halfLensDiffeomorph_mem_iff, halfLensDiffeomorph_below_iff]

end Images

end ExtendibilityPaper.SectionNine.ReverseEquatorialHalf

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialHalf.halfLensDiffeomorph,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialHalf.halfLensDiffeomorph_image_closedBall,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialHalf.halfLensDiffeomorph_image_sphere,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialHalf.halfLensDiffeomorph_image_upper,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialHalf.halfLensDiffeomorph_image_lower] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
