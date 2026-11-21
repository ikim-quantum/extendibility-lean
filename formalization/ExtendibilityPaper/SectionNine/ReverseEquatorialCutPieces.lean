import ExtendibilityPaper.SectionNine.ReverseEquatorialCutDisk

/-! # The cut is a disk and the two capped pieces are balls

The equatorial cut of the smooth replacement is the image of the closed
unit disk under an explicit embedding. The parts of the rounded body above
and below the cut cover the body, meet exactly in the cut, and each is
homeomorphic to the closed unit ball of the ambient dimension. These are
topological statements; no smoothness of the pieces at the rim is claimed. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology
open scoped ContDiff NNReal
namespace ExtendibilityPaper.SectionNine.ReverseEquatorialCut
open ExtendibilityPaper.Geometry

variable (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)
variable {η b w : ℝ}

local notation "S" => baseRim d ρ f
local notation "Z" => baseDisk d ρ f
local notation "lo" => smoothedSheetHeight d ρ f hf
local notation "up" => smoothedSheetHeight d ρ g hg
local notation "σ" => smoothedLensSide d ρ hρ f hf
local notation "K" => smoothedRoundedLens d ρ hρ f g hf hg η b
local notation "m" => cutHeight d ρ hρ f g hf hg w

/-- The part of the body on and above the cut. -/
def upperPiece (η b w : ℝ) : Set (WithLp 2 (Ambient d × ℝ)) :=
  {p | p ∈ smoothedRoundedLens d ρ hρ f g hf hg η b ∧ cutHeight d ρ hρ f g hf hg w p.fst ≤ p.snd}

/-- The part of the body on and below the cut. -/
def lowerPiece (η b w : ℝ) : Set (WithLp 2 (Ambient d × ℝ)) :=
  {p | p ∈ smoothedRoundedLens d ρ hρ f g hf hg η b ∧ p.snd ≤ cutHeight d ρ hρ f g hf hg w p.fst}

theorem upperPiece_union_lowerPiece :
    upperPiece d ρ hρ f g hf hg η b w ∪ lowerPiece d ρ hρ f g hf hg η b w = K := by
  ext p
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    rcases le_total (m p.fst) p.snd with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩

section
variable (hη : 0 < η) (hw : 0 < w) (hwb : 2*w + 2*η ≤ b)
include hfg horder hη hw hwb

/-- The two pieces meet exactly in the cut. -/
theorem upperPiece_inter_lowerPiece :
    upperPiece d ρ hρ f g hf hg η b w ∩ lowerPiece d ρ hρ f g hf hg η b w =
      cut d ρ hρ f g hf hg w := by
  ext p
  constructor
  · rintro ⟨⟨hK, h1⟩, ⟨_, h2⟩⟩
    have hs := (roundedGraphLens_subset_constraints hη b _ _ _ hK).1
    refine ⟨p.fst, (side_nonpos_iff d ρ hρ f hf p.fst).mp hs, ?_⟩
    have he : p.snd = m p.fst := le_antisymm h2 h1
    change WithLp.toLp 2 (p.fst, m p.fst) = p
    rw [← he]
    rfl
  · rintro ⟨z, hz, rfl⟩
    have hK := (cutPoint_mem_lens_iff d ρ hρ f g hf hg hfg horder hη hw hwb z).mpr hz
    exact ⟨⟨hK, le_rfl⟩, ⟨hK, le_rfl⟩⟩

end

section Homeomorphs
variable (hρ₁ : ρ ≤ 1) (hη : 0 < η) (hb : 4*η ≤ b) (hw : 0 < w) (hwR : w < baseReach d ρ)
  (hwb : 2*w + 2*η ≤ b)

include hρ₁ hw hwR in
/-- The cut is the image of the closed unit disk under an explicit
embedding, the graph of the corrected midpoint over the smoothed base. -/
theorem exists_cut_homeomorph :
    ∃ h : closedBall (0:Ambient d) 1 ≃ₜ ↥(cut d ρ hρ f g hf hg w),
      ∀ x, (h x).val = cutPoint d ρ hρ f g hf hg w (smoothedSheetBase d ρ f x.val) := by
  let φ : closedBall (0:Ambient d) 1 → WithLp 2 (Ambient d × ℝ) :=
    fun x => cutPoint d ρ hρ f g hf hg w (smoothedSheetBase d ρ f x.val)
  have hc : Continuous φ :=
    (continuous_graphPoint (continuous_cutHeight d ρ hρ f g hf hg hρ₁ hw hwR)).comp
      ((continuous_base d ρ hρ f hf).comp continuous_subtype_val)
  have hi : Function.Injective φ := fun x y h =>
    Subtype.ext (injective_base d ρ hρ f hf (graphPoint_injective _ h))
  have hemb := (hc.isClosedEmbedding hi).isEmbedding
  have hrange : range φ = cut d ρ hρ f g hf hg w := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x.val, x.property, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hrange), fun x => rfl⟩

include hfg horder hρ₁ hη hb hw hwR hwb in
/-- The piece above the cut is a topological closed ball. -/
theorem exists_upperPiece_homeomorph :
    Nonempty (closedBall (0:Ambient (d+1)) 1 ≃ₜ ↥(upperPiece d ρ hρ f g hf hg η b w)) := by
  let e := (smoothNearIdentityAtScaleDiffeomorph d ρ (diskSheetBase f) hρ
    (diskSheetBase_lipschitz_deviation hf)).toHomeomorph
  have hbase : e '' closedBall (0:Ambient d) 1 = {z | σ z ≤ 0} := by
    ext z
    exact (side_nonpos_iff d ρ hρ f hf z).symm
  have hmc := continuous_cutHeight d ρ hρ f g hf hg hρ₁ hw hwR
  have hLc := continuous_roundedGraphLensUpper (b := b) hη
    (smoothedLensSide_contDiff d ρ hρ f hf).continuous
    (smoothedSheetHeight_spec d hρ g hg).1.continuous
  have hgap : ∀ x ∈ e '' closedBall (0:Ambient d) 1,
      m x < roundedGraphLensUpper η b hη σ up x := by
    intro x _
    have h1 := cutHeight_upper d ρ hρ f g hf hg hfg horder hw x
    have hθ := (smoothMaximumZeroThreshold_mem hη (σ x)).1
    unfold roundedGraphLensUpper
    linarith
  let H1 := verticalIntervalHomeomorphOver e (closedBall (0:Ambient d) 1) m
    (roundedGraphLensUpper η b hη σ up) hmc hLc hgap
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ (Ambient d) ℝ).symm.toHomeomorph
  have hset : T '' verticalIntervalRegion (e '' closedBall (0:Ambient d) 1) m
      (roundedGraphLensUpper η b hη σ up) = upperPiece d ρ hρ f g hf hg η b w := by
    rw [hbase]
    exact (upperPiece_eq hη hb (smoothedSheetHeight_le ρ hf hg hfg horder) (fun z => by
      have h1 := cutHeight_lower d ρ hρ f g hf hg hfg horder hw z
      linarith)).symm
  exact ⟨(euclideanClosedCylinderBallHomeomorph d).symm.trans
    (H1.trans ((T.image _).trans (Homeomorph.setCongr hset)))⟩

include hfg horder hρ₁ hη hb hw hwR hwb in
/-- The piece below the cut is a topological closed ball. -/
theorem exists_lowerPiece_homeomorph :
    Nonempty (closedBall (0:Ambient (d+1)) 1 ≃ₜ ↥(lowerPiece d ρ hρ f g hf hg η b w)) := by
  let e := (smoothNearIdentityAtScaleDiffeomorph d ρ (diskSheetBase f) hρ
    (diskSheetBase_lipschitz_deviation hf)).toHomeomorph
  have hbase : e '' closedBall (0:Ambient d) 1 = {z | σ z ≤ 0} := by
    ext z
    exact (side_nonpos_iff d ρ hρ f hf z).symm
  have hmc := continuous_cutHeight d ρ hρ f g hf hg hρ₁ hw hwR
  have hLc := continuous_roundedGraphLensLower (b := b) hη
    (smoothedLensSide_contDiff d ρ hρ f hf).continuous
    (smoothedSheetHeight_spec d hρ f hf).1.continuous
  have hgap : ∀ x ∈ e '' closedBall (0:Ambient d) 1,
      roundedGraphLensLower η b hη σ lo x < m x := by
    intro x _
    have h1 := cutHeight_lower d ρ hρ f g hf hg hfg horder hw x
    have hθ := (smoothMaximumZeroThreshold_mem hη (σ x)).1
    unfold roundedGraphLensLower
    linarith
  let H1 := verticalIntervalHomeomorphOver e (closedBall (0:Ambient d) 1)
    (roundedGraphLensLower η b hη σ lo) m hLc hmc hgap
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ (Ambient d) ℝ).symm.toHomeomorph
  have hset : T '' verticalIntervalRegion (e '' closedBall (0:Ambient d) 1)
      (roundedGraphLensLower η b hη σ lo) m = lowerPiece d ρ hρ f g hf hg η b w := by
    rw [hbase]
    exact (lowerPiece_eq hη hb (smoothedSheetHeight_le ρ hf hg hfg horder) (fun z => by
      have h1 := cutHeight_upper d ρ hρ f g hf hg hfg horder hw z
      linarith)).symm
  exact ⟨(euclideanClosedCylinderBallHomeomorph d).symm.trans
    (H1.trans ((T.image _).trans (Homeomorph.setCongr hset)))⟩

end Homeomorphs

end ExtendibilityPaper.SectionNine.ReverseEquatorialCut

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.upperPiece_union_lowerPiece,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.upperPiece_inter_lowerPiece,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.exists_cut_homeomorph,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.exists_upperPiece_homeomorph,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.exists_lowerPiece_homeomorph] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
