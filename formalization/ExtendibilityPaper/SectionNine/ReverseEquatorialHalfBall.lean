import ExtendibilityPaper.SectionNine.ReverseEquatorialHalfChart

/-! # The two capped pieces as smooth half-balls with the cut as marked face

A marked equatorial cut is a smooth equatorial cut together with one global
smooth diffeomorphism of the ambient space, the half-ball chart. It carries
the closed unit ball onto the body, the unit sphere onto the boundary
sphere, and the two closed half-balls onto the two capped pieces. Hence the
flat equatorial disk goes onto the cut, the two closed hemispheres onto the
two marked patches, and the round equator onto the marked equator. The
chart is constructed for the smooth replacement and carried to the
physical scale. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff NNReal Manifold
namespace ExtendibilityPaper.SectionNine.ReverseEquatorialHalf
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.SmoothedRoundedLens
open ExtendibilityPaper.SectionNine.ReverseEquatorialCut
open ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth

/-- A smooth equatorial cut with a global half-ball chart. -/
structure MarkedEquatorialCut {d : ℕ} (F : SmoothDiskEmbedding (d+1)) (width clearance : ℝ)
    extends SmoothEquatorialCut F width clearance where
  halfChart : Diffeomorph (𝓡 (d+1)) (𝓡 (d+1)) (Ambient (d+1)) (Ambient (d+1)) ∞
  half_ball : halfChart '' closedBall 0 1 = F.image
  half_sphere : halfChart '' sphere 0 1 = range F.boundaryMap
  half_upper : halfChart '' {x | ‖x‖ ≤ 1 ∧ 0 ≤ x (Fin.last d)} = upper
  half_lower : halfChart '' {x | ‖x‖ ≤ 1 ∧ x (Fin.last d) ≤ 0} = lower

namespace MarkedEquatorialCut
variable {d : ℕ} {F : SmoothDiskEmbedding (d+1)} {width clearance : ℝ}

/-- The flat equatorial disk goes onto the cut. -/
theorem half_flat (E : MarkedEquatorialCut F width clearance) :
    E.halfChart '' {x | ‖x‖ ≤ 1 ∧ x (Fin.last d) = 0} = E.cut := by
  have h : {x : Ambient (d+1) | ‖x‖ ≤ 1 ∧ x (Fin.last d) = 0} =
      {x | ‖x‖ ≤ 1 ∧ 0 ≤ x (Fin.last d)} ∩ {x | ‖x‖ ≤ 1 ∧ x (Fin.last d) ≤ 0} := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2.ge⟩, ⟨h1, h2.le⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩
      exact ⟨h1, le_antisymm h3 h2⟩
  rw [h, image_inter (f := ⇑E.halfChart) E.halfChart.injective, E.half_upper, E.half_lower, E.inter]

/-- The closed upper hemisphere goes onto the marked upper patch. -/
theorem half_upperCap (E : MarkedEquatorialCut F width clearance) :
    E.halfChart '' {x | ‖x‖ = 1 ∧ 0 ≤ x (Fin.last d)} = F.upperPatch (Fin.last d) := by
  have h : {x : Ambient (d+1) | ‖x‖ = 1 ∧ 0 ≤ x (Fin.last d)} =
      {x | ‖x‖ ≤ 1 ∧ 0 ≤ x (Fin.last d)} ∩ sphere 0 1 := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.le, h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩
      exact ⟨h1, h2⟩
  rw [h, image_inter (f := ⇑E.halfChart) E.halfChart.injective, E.half_upper, E.half_sphere, E.upper_boundary]

/-- The closed lower hemisphere goes onto the marked lower patch. -/
theorem half_lowerCap (E : MarkedEquatorialCut F width clearance) :
    E.halfChart '' {x | ‖x‖ = 1 ∧ x (Fin.last d) ≤ 0} = F.lowerPatch (Fin.last d) := by
  have h : {x : Ambient (d+1) | ‖x‖ = 1 ∧ x (Fin.last d) ≤ 0} =
      {x | ‖x‖ ≤ 1 ∧ x (Fin.last d) ≤ 0} ∩ sphere 0 1 := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.le, h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩
      exact ⟨h1, h2⟩
  rw [h, image_inter (f := ⇑E.halfChart) E.halfChart.injective, E.half_lower, E.half_sphere, E.lower_boundary]

/-- The round equator goes onto the marked equator. -/
theorem half_equator (E : MarkedEquatorialCut F width clearance) :
    E.halfChart '' {x | ‖x‖ = 1 ∧ x (Fin.last d) = 0} = F.equator (Fin.last d) := by
  have h : {x : Ambient (d+1) | ‖x‖ = 1 ∧ x (Fin.last d) = 0} =
      {x | ‖x‖ ≤ 1 ∧ x (Fin.last d) = 0} ∩ sphere 0 1 := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.le, h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩
      exact ⟨h1, h2⟩
  rw [h, image_inter (f := ⇑E.halfChart) E.halfChart.injective, E.half_flat, E.half_sphere, E.cut_rim]

/-- Smaller widths and clearances remain valid. -/
def mono (E : MarkedEquatorialCut F width clearance) {width' clearance' : ℝ}
    (hw : width' ≤ width) (hc : clearance' ≤ clearance) :
    MarkedEquatorialCut F width' clearance' where
  toSmoothEquatorialCut := E.toSmoothEquatorialCut.mono hw hc
  halfChart := E.halfChart
  half_ball := E.half_ball
  half_sphere := E.half_sphere
  half_upper := E.half_upper
  half_lower := E.half_lower

variable [NeZero (d+1)]

/-- A positive similarity carries the marked cut to the similar disk. -/
def similarity (E : MarkedEquatorialCut F width clearance) (c : Ambient (d+1)) (s : ℝ)
    (hs : 0 < s) (L : Ambient (d+1) ≃ₗᵢ[ℝ] Ambient (d+1)) :
    MarkedEquatorialCut (F.similarity c s hs L) (s*width) (s*clearance) where
  toSmoothEquatorialCut := E.toSmoothEquatorialCut.similarity c s hs L
  halfChart := E.halfChart.trans (ambientSimilarity c s hs L)
  half_ball := by
    rw [Diffeomorph.coe_trans, image_comp, E.half_ball, SmoothDiskEmbedding.similarity_image]
    rfl
  half_sphere := by
    rw [Diffeomorph.coe_trans, image_comp, E.half_sphere,
      SmoothDiskEmbedding.similarity_boundary_range]
    rfl
  half_upper := by
    rw [Diffeomorph.coe_trans, image_comp, E.half_upper]
    rfl
  half_lower := by
    rw [Diffeomorph.coe_trans, image_comp, E.half_lower]
    rfl

end MarkedEquatorialCut

section Lens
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

local notation "S" => baseRim d ρ f
local notation "F" => SmoothedRoundedLens.diskEmbedding d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
local notation "A" => ambientEquiv d
local notation "m" => smoothCutHeight d ρ hρ f g hf hg w

theorem split_image_half (d : ℕ) (P : ℝ → Prop) :
    CanonicalAmbientSplit.split d '' {x : Ambient (d+1) | ‖x‖ ≤ 1 ∧ P (x (Fin.last d))} =
      {p : WithLp 2 (Ambient d × ℝ) | ‖p‖ ≤ 1 ∧ P p.snd} := by
  ext p
  constructor
  · rintro ⟨x, ⟨hx, hP⟩, rfl⟩
    exact ⟨by rw [CanonicalAmbientSplit.norm_split]; exact hx, hP⟩
  · rintro ⟨hp, hP⟩
    refine ⟨(CanonicalAmbientSplit.split d).symm p, ⟨?_, ?_⟩,
      (CanonicalAmbientSplit.split d).apply_symm_apply p⟩
    · rw [LinearIsometryEquiv.norm_map]
      exact hp
    · rw [CanonicalAmbientSplit.split_symm_last]
      exact hP

/-- The marked equatorial cut of the smooth disk embedding of the rounded
lens. -/
def markedLensEquatorialCut (hρ₁ : ρ ≤ 1) (hw : 0 < w) (hwR : w < baseReach d ρ)
    (hwb : 2*w + 2*η ≤ b) (hw3 : 3*w < b - η) (hS : (S).Nonempty) :
    MarkedEquatorialCut (F) (w/2) ((b - 2*η - w)/2) where
  toSmoothEquatorialCut := smoothLensEquatorialCut d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
    hρ₁ hw hwR hwb hS
  halfChart := ((CanonicalAmbientSplit.split d).toContinuousLinearEquiv.toDiffeomorph.trans
    (halfLensDiffeomorph d ρ hρ f g hf hg η b hfg horder hη hηsmall hb hρ₁ hw hwR hw3)).trans
      (ambientEquiv d).toContinuousLinearEquiv.toDiffeomorph
  half_ball := by
    change (ambientEquiv d ∘ (halfLensDiffeomorph d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
      hρ₁ hw hwR hw3 ∘ CanonicalAmbientSplit.split d)) '' closedBall 0 1 = _
    rw [image_comp, image_comp, CanonicalAmbientSplit.image_closedBall,
      halfLensDiffeomorph_image_closedBall, diskEmbedding_image_eq]
  half_sphere := by
    change (ambientEquiv d ∘ (halfLensDiffeomorph d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
      hρ₁ hw hwR hw3 ∘ CanonicalAmbientSplit.split d)) '' sphere 0 1 = _
    rw [image_comp, image_comp, CanonicalAmbientSplit.image_sphere,
      halfLensDiffeomorph_image_sphere, diskEmbedding_boundary_eq]
  half_upper := by
    change (ambientEquiv d ∘ (halfLensDiffeomorph d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
      hρ₁ hw hwR hw3 ∘ CanonicalAmbientSplit.split d)) ''
        {x : Ambient (d+1) | ‖x‖ ≤ 1 ∧ 0 ≤ x (Fin.last d)} = A '' gupper d ρ hρ f g hf hg η b m
    rw [image_comp, image_comp, split_image_half d (fun t => 0 ≤ t),
      halfLensDiffeomorph_image_upper]
  half_lower := by
    change (ambientEquiv d ∘ (halfLensDiffeomorph d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
      hρ₁ hw hwR hw3 ∘ CanonicalAmbientSplit.split d)) ''
        {x : Ambient (d+1) | ‖x‖ ≤ 1 ∧ x (Fin.last d) ≤ 0} = A '' glower d ρ hρ f g hf hg η b m
    rw [image_comp, image_comp, split_image_half d (fun t => t ≤ 0),
      halfLensDiffeomorph_image_lower]

end Lens

section Actual
variable (d : ℕ) [NeZero d]
variable (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)

/-- The marked equatorial cut of the actual normalized replacement disk. -/
def markedReplacementEquatorialCut :
    MarkedEquatorialCut (replacementDiskEmbedding d t ht ht1 f g hf hg hfg horder)
      (cutWidth d t) (t/16) := by
  have hc := smoothedBaseReachCoefficient_pos d
  have hc8 := smoothedBaseReachCoefficient_le d
  have hw : 0 < baseReach d (t/32) / 2 := by
    unfold baseReach
    positivity
  have hwR : baseReach d (t/32) / 2 < baseReach d (t/32) := by linarith
  have hwt : baseReach d (t/32) / 2 ≤ t/512 := by
    unfold baseReach
    nlinarith
  have E := markedLensEquatorialCut d (t/32) (by positivity) f g hf hg (t/32) (t/4) hfg horder
    (by positivity) (by linarith) (by linarith) (w := baseReach d (t/32) / 2)
    (by linarith) hw hwR (by linarith) (by linarith) (baseRim_nonempty d (t/32) f)
  refine E.mono ?_ ?_
  · unfold cutWidth baseReach
    apply le_of_eq
    ring
  · linarith

variable (δ r : ℝ) (hδ : 0 < δ) (hr : 0 < r) (hδr : δ ≤ r)
variable (c : Ambient (d+1)) (L : Ambient (d+1) ≃ₗᵢ[ℝ] Ambient (d+1))

/-- The marked equatorial cut of the actual replacement disk at the
physical scale. Each capped piece is the image of a closed half-ball under
one global smooth diffeomorphism, with the flat face on the cut. -/
def markedPhysicalEquatorialCut :
    MarkedEquatorialCut
      (PhysicalSmoothReplacement.diskEmbedding d δ r hδ hr hδr f g hf hg hfg horder c L)
      (cutWidth d δ) (δ/16) := by
  have E := (markedReplacementEquatorialCut d (δ/r) (div_pos hδ hr) ((div_le_one hr).mpr hδr)
    f g hf hg hfg horder).similarity c r hr L
  refine E.mono ?_ ?_
  · unfold cutWidth
    apply le_of_eq
    field_simp
  · apply le_of_eq
    field_simp

end Actual

end ExtendibilityPaper.SectionNine.ReverseEquatorialHalf

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialHalf.MarkedEquatorialCut.half_flat,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialHalf.MarkedEquatorialCut.half_upperCap,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialHalf.MarkedEquatorialCut.half_equator,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialHalf.MarkedEquatorialCut.similarity,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialHalf.markedLensEquatorialCut,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialHalf.markedReplacementEquatorialCut,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialHalf.markedPhysicalEquatorialCut] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
