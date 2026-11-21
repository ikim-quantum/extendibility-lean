import ExtendibilityPaper.SectionNine.ReverseEquatorialCutPieces
import ExtendibilityPaper.Geometry.SmoothedRoundedLensDiskReach
import ExtendibilityPaper.Geometry.SmoothDiskSimilarity

/-! # The equatorial cut of the replacement disk embedding

The cut of the rounded lens is transported to the smooth disk embedding of
Proposition 7.6. Its boundary is the marked equator, the two capped pieces
meet the boundary sphere exactly in the two marked patches, the cut near
the rim has its nearest boundary point on the equator, and the upper and
lower faces are at a uniform distance from the cut. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology
open scoped ContDiff NNReal Manifold
namespace ExtendibilityPaper.SectionNine.ReverseEquatorialCut
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.SmoothedRoundedLens

/-- A cross-section of a smooth disk through its marked equator. -/
structure EquatorialCut {d : ℕ} (F : SmoothDiskEmbedding (d+1)) (width clearance : ℝ) where
  cut : Set (Ambient (d+1))
  upper : Set (Ambient (d+1))
  lower : Set (Ambient (d+1))
  top : Set (Ambient (d+1))
  bottom : Set (Ambient (d+1))
  cut_disk : Nonempty (closedBall (0:Ambient d) 1 ≃ₜ cut)
  cut_subset : cut ⊆ F.image
  cut_rim : cut ∩ range F.boundaryMap = F.equator (Fin.last d)
  cover : upper ∪ lower = F.image
  inter : upper ∩ lower = cut
  upper_ball : Nonempty (closedBall (0:Ambient (d+1)) 1 ≃ₜ upper)
  lower_ball : Nonempty (closedBall (0:Ambient (d+1)) 1 ≃ₜ lower)
  upper_boundary : upper ∩ range F.boundaryMap = F.upperPatch (Fin.last d)
  lower_boundary : lower ∩ range F.boundaryMap = F.lowerPatch (Fin.last d)
  ribbon : ∀ x ∈ cut, infDist x (range F.boundaryMap) < width →
    ∃ γ ∈ F.equator (Fin.last d), dist x γ = infDist x (range F.boundaryMap)
  core : ∀ x ∈ cut, min width clearance ≤ infDist x (range F.boundaryMap) ∨
    ∃ γ ∈ F.equator (Fin.last d), dist x γ = infDist x (range F.boundaryMap)
  top_subset : top ⊆ F.upperPatch (Fin.last d)
  bottom_subset : bottom ⊆ F.lowerPatch (Fin.last d)
  clearance_top : ∀ x ∈ cut, ∀ q ∈ top, clearance ≤ dist x q
  clearance_bottom : ∀ x ∈ cut, ∀ q ∈ bottom, clearance ≤ dist x q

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

local notation "S" => baseRim d ρ f
local notation "lo" => smoothedSheetHeight d ρ f hf
local notation "up" => smoothedSheetHeight d ρ g hg
local notation "μ" => smoothedEquatorHeight d ρ f g hf hg
local notation "Φ" => smoothedRoundedLensFunction d ρ hρ f g hf hg η b
local notation "F" => SmoothedRoundedLens.diskEmbedding d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
local notation "D" => smoothedRoundedLensDiskDiffeomorph hρ f g hf hg hfg horder hη hηsmall hb
local notation "A" => ambientEquiv d

/-- The global parametrization keeps the side of the midpoint graph. -/
theorem diskDiffeomorph_above_iff (p : WithLp 2 (Ambient d × ℝ)) :
    μ (D p).fst ≤ (D p).snd ↔ 0 ≤ p.snd := by
  have h1 := graphLensAmbientDiffeomorph_above_midpoint_iff
    (smoothNearIdentityAtScaleDiffeomorph d ρ (diskSheetBase f) hρ
      (diskSheetBase_lipschitz_deviation hf)) (by linarith : 0 < b)
    (smoothedSheetHeight_spec d hρ f hf).1 (smoothedSheetHeight_spec d hρ g hg).1
    (smoothedSheetHeight_le ρ hf hg hfg horder)
    (standardRoundedCylinderDiffeomorph hη hηsmall hb p)
  have h2 := standardRoundedCylinderDiffeomorph_snd_nonneg_iff hη hηsmall hb p
  rw [← h2, ← h1, equatorHeight_eq]
  exact Iff.rfl

theorem diskDiffeomorph_below_iff (p : WithLp 2 (Ambient d × ℝ)) :
    (D p).snd ≤ μ (D p).fst ↔ p.snd ≤ 0 := by
  have h1 := graphLensAmbientDiffeomorph_below_midpoint_iff
    (smoothNearIdentityAtScaleDiffeomorph d ρ (diskSheetBase f) hρ
      (diskSheetBase_lipschitz_deviation hf)) (by linarith : 0 < b)
    (smoothedSheetHeight_spec d hρ f hf).1 (smoothedSheetHeight_spec d hρ g hg).1
    (smoothedSheetHeight_le ρ hf hg hfg horder)
    (standardRoundedCylinderDiffeomorph hη hηsmall hb p)
  have h2 := standardRoundedCylinderDiffeomorph_snd_nonpos_iff hη hηsmall hb p
  rw [← h2, ← h1, equatorHeight_eq]
  exact Iff.rfl

/-- The marked upper patch is the part of the boundary on or above the
midpoint graph. -/
theorem diskEmbedding_upperPatch :
    (F).upperPatch (Fin.last d) = A '' {q | Φ q = 0 ∧ μ q.fst ≤ q.snd} := by
  rw [SmoothedRoundedLens.diskEmbedding, SmoothDiskEmbedding.ofAmbientDiffeomorph_upperPatch]
  change (ambientEquiv d ∘ (D ∘ CanonicalAmbientSplit.split d)) ''
    {x : Ambient (d+1) | ‖x‖=1 ∧ 0 ≤ x (Fin.last d)} = _
  simp only [← mem_sphere_zero_iff_norm]
  rw [image_comp, image_comp, CanonicalAmbientSplit.image_upperHemisphere]
  congr 1
  ext q
  constructor
  · rintro ⟨p, ⟨hp, hs⟩, rfl⟩
    refine ⟨?_, (diskDiffeomorph_above_iff d ρ hρ f g hf hg η b hfg horder hη hηsmall hb p).mpr hs⟩
    have hmem : D p ∈ D '' sphere 0 1 := ⟨p, hp, rfl⟩
    rw [smoothedRoundedLensDiskDiffeomorph_image_sphere] at hmem
    exact hmem
  · rintro ⟨hq, hs⟩
    have hmem : q ∈ D '' sphere 0 1 := by
      rw [smoothedRoundedLensDiskDiffeomorph_image_sphere]
      exact hq
    obtain ⟨p, hp, rfl⟩ := hmem
    exact ⟨p, ⟨hp, (diskDiffeomorph_above_iff d ρ hρ f g hf hg η b hfg horder hη hηsmall hb p).mp hs⟩,
      rfl⟩

/-- The marked lower patch is the part of the boundary on or below the
midpoint graph. -/
theorem diskEmbedding_lowerPatch :
    (F).lowerPatch (Fin.last d) = A '' {q | Φ q = 0 ∧ q.snd ≤ μ q.fst} := by
  rw [SmoothedRoundedLens.diskEmbedding, SmoothDiskEmbedding.ofAmbientDiffeomorph_lowerPatch]
  change (ambientEquiv d ∘ (D ∘ CanonicalAmbientSplit.split d)) ''
    {x : Ambient (d+1) | ‖x‖=1 ∧ x (Fin.last d) ≤ 0} = _
  simp only [← mem_sphere_zero_iff_norm]
  rw [image_comp, image_comp, CanonicalAmbientSplit.image_lowerHemisphere]
  congr 1
  ext q
  constructor
  · rintro ⟨p, ⟨hp, hs⟩, rfl⟩
    refine ⟨?_, (diskDiffeomorph_below_iff d ρ hρ f g hf hg η b hfg horder hη hηsmall hb p).mpr hs⟩
    have hmem : D p ∈ D '' sphere 0 1 := ⟨p, hp, rfl⟩
    rw [smoothedRoundedLensDiskDiffeomorph_image_sphere] at hmem
    exact hmem
  · rintro ⟨hq, hs⟩
    have hmem : q ∈ D '' sphere 0 1 := by
      rw [smoothedRoundedLensDiskDiffeomorph_image_sphere]
      exact hq
    obtain ⟨p, hp, rfl⟩ := hmem
    exact ⟨p, ⟨hp, (diskDiffeomorph_below_iff d ρ hρ f g hf hg η b hfg horder hη hηsmall hb p).mp hs⟩,
      rfl⟩

theorem diskEmbedding_image_eq :
    (F).image = A '' smoothedRoundedLens d ρ hρ f g hf hg η b := by
  rw [SmoothedRoundedLens.diskEmbedding_image, ← SmoothedRoundedLens.source_image]

theorem diskEmbedding_boundary_eq : range (F).boundaryMap = A '' {q | Φ q = 0} := by
  rw [SmoothedRoundedLens.diskEmbedding_boundary_range, ← SmoothedRoundedLens.boundary_image]

variable {w : ℝ}

section Sides
variable (hw : 0 < w) (hwb : 2*w + 2*η ≤ b)
include hw hwb hfg horder hη

/-- On the boundary the corrected cut and the midpoint graph select the
same side. -/
theorem boundary_above_cut_iff {q : WithLp 2 (Ambient d × ℝ)} (hq : Φ q = 0) :
    cutHeight d ρ hρ f g hf hg w q.fst ≤ q.snd ↔ μ q.fst ≤ q.snd := by
  have hl := cutHeight_lower d ρ hρ f g hf hg hfg horder hw q.fst
  have hu := cutHeight_upper d ρ hρ f g hf hg hfg horder hw q.fst
  have hle := smoothedSheetHeight_le ρ hf hg hfg horder q.fst
  have hm := equatorHeight_eq d ρ f g hf hg q.fst
  rcases boundary_trichotomy hη hq with h | h | h
  · rw [cutHeight_of_mem_rim d ρ hρ f g hf hg w ((side_zero_iff d ρ hρ f hf _).mp h.1)]
  · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · exact ⟨fun h' => by linarith, fun h' => by linarith⟩

theorem boundary_below_cut_iff {q : WithLp 2 (Ambient d × ℝ)} (hq : Φ q = 0) :
    q.snd ≤ cutHeight d ρ hρ f g hf hg w q.fst ↔ q.snd ≤ μ q.fst := by
  have hl := cutHeight_lower d ρ hρ f g hf hg hfg horder hw q.fst
  have hu := cutHeight_upper d ρ hρ f g hf hg hfg horder hw q.fst
  have hle := smoothedSheetHeight_le ρ hf hg hfg horder q.fst
  have hm := equatorHeight_eq d ρ f g hf hg q.fst
  rcases boundary_trichotomy hη hq with h | h | h
  · rw [cutHeight_of_mem_rim d ρ hρ f g hf hg w ((side_zero_iff d ρ hρ f hf _).mp h.1)]
  · exact ⟨fun h' => by linarith, fun h' => by linarith⟩
  · exact ⟨fun _ => by linarith, fun _ => by linarith⟩

end Sides

/-- The equatorial cut of the smooth disk embedding of the rounded lens,
with all of its properties. -/
def lensEquatorialCut (hρ₁ : ρ ≤ 1) (hw : 0 < w) (hwR : w < baseReach d ρ)
    (hwb : 2*w + 2*η ≤ b) (hS : (S).Nonempty) :
    EquatorialCut (F) (w/2) ((b - 2*η - w)/2) where
  cut := A '' cut d ρ hρ f g hf hg w
  upper := A '' upperPiece d ρ hρ f g hf hg η b w
  lower := A '' lowerPiece d ρ hρ f g hf hg η b w
  top := A '' {q | Φ q = 0 ∧ up q.fst + b - 2*η ≤ q.snd}
  bottom := A '' {q | Φ q = 0 ∧ q.snd ≤ lo q.fst - b + 2*η}
  cut_disk := by
    obtain ⟨h, _⟩ := exists_cut_homeomorph d ρ hρ f g hf hg hρ₁ hw hwR
    exact ⟨h.trans ((A).toHomeomorph.image _)⟩
  cut_subset := by
    rw [diskEmbedding_image_eq]
    exact image_mono (cut_subset_lens d ρ hρ f g hf hg hfg horder hη hw hwb)
  cut_rim := by
    rw [diskEmbedding_boundary_eq, ← image_inter (A).injective,
      cut_inter_boundary d ρ hρ f g hf hg hfg horder hη hw hwb,
      SmoothedRoundedLens.diskEmbedding_equator]
  cover := by
    rw [diskEmbedding_image_eq, ← image_union, upperPiece_union_lowerPiece]
  inter := by
    rw [← image_inter (A).injective,
      upperPiece_inter_lowerPiece d ρ hρ f g hf hg hfg horder hη hw hwb]
  upper_ball := by
    obtain ⟨h⟩ := exists_upperPiece_homeomorph d ρ hρ f g hf hg hfg horder hρ₁ hη hb hw hwR hwb
    exact ⟨h.trans ((A).toHomeomorph.image _)⟩
  lower_ball := by
    obtain ⟨h⟩ := exists_lowerPiece_homeomorph d ρ hρ f g hf hg hfg horder hρ₁ hη hb hw hwR hwb
    exact ⟨h.trans ((A).toHomeomorph.image _)⟩
  upper_boundary := by
    rw [diskEmbedding_boundary_eq, ← image_inter (A).injective, diskEmbedding_upperPatch]
    congr 1
    ext q
    constructor
    · rintro ⟨⟨_, h1⟩, hq⟩
      exact ⟨hq, (boundary_above_cut_iff d ρ hρ f g hf hg η b hfg horder hη hw hwb hq).mp h1⟩
    · rintro ⟨hq, h1⟩
      exact ⟨⟨le_of_eq hq,
        (boundary_above_cut_iff d ρ hρ f g hf hg η b hfg horder hη hw hwb hq).mpr h1⟩, hq⟩
  lower_boundary := by
    rw [diskEmbedding_boundary_eq, ← image_inter (A).injective, diskEmbedding_lowerPatch]
    congr 1
    ext q
    constructor
    · rintro ⟨⟨_, h1⟩, hq⟩
      exact ⟨hq, (boundary_below_cut_iff d ρ hρ f g hf hg η b hfg horder hη hw hwb hq).mp h1⟩
    · rintro ⟨hq, h1⟩
      exact ⟨⟨le_of_eq hq,
        (boundary_below_cut_iff d ρ hρ f g hf hg η b hfg horder hη hw hwb hq).mpr h1⟩, hq⟩
  ribbon := by
    rintro _ ⟨_, ⟨z, _, rfl⟩, rfl⟩ hx
    rw [diskEmbedding_boundary_eq, infDist_image (A).isometry] at hx ⊢
    have hge := cutPoint_infDist_boundary_ge d ρ hρ f g hf hg hfg horder hη hw hwb (η := η) (b := b) z
    have hz : infDist z S ≤ w/2 := by
      by_contra hcon
      have h1 : w/2 ≤ min (infDist z S) ((b - 2*η - w)/2) :=
        le_min (not_le.mp hcon).le (by linarith)
      linarith
    obtain ⟨_, _, heq, hdist, hinf⟩ := cut_ribbon d ρ hρ f g hf hg hfg horder hη hw hwR hwb
      (by linarith : 2*η ≤ b) hS hz
    refine ⟨A (WithLp.toLp 2 (foot d ρ hρ f hf z, μ (foot d ρ hρ f hf z))), ?_, ?_⟩
    · rw [SmoothedRoundedLens.diskEmbedding_equator]
      exact ⟨_, heq, rfl⟩
    · rw [(A).dist_map, hdist, hinf]
  core := by
    rintro _ ⟨_, ⟨z, _, rfl⟩, rfl⟩
    rw [diskEmbedding_boundary_eq, infDist_image (A).isometry]
    have hge := cutPoint_infDist_boundary_ge d ρ hρ f g hf hg hfg horder hη hw hwb (η := η) (b := b) z
    by_cases hz : infDist z S ≤ w/2
    · right
      obtain ⟨_, _, heq, hdist, hinf⟩ := cut_ribbon d ρ hρ f g hf hg hfg horder hη hw hwR hwb
        (by linarith : 2*η ≤ b) hS hz
      refine ⟨A (WithLp.toLp 2 (foot d ρ hρ f hf z, μ (foot d ρ hρ f hf z))), ?_, ?_⟩
      · rw [SmoothedRoundedLens.diskEmbedding_equator]
        exact ⟨_, heq, rfl⟩
      · rw [(A).dist_map, hdist, hinf]
    · left
      exact (min_le_min_right _ (not_le.mp hz).le).trans hge
  top_subset := by
    rw [diskEmbedding_upperPatch]
    apply image_mono
    rintro q ⟨hq, h⟩
    have hle := smoothedSheetHeight_le ρ hf hg hfg horder q.fst
    have hm := equatorHeight_eq d ρ f g hf hg q.fst
    exact ⟨hq, by linarith⟩
  bottom_subset := by
    rw [diskEmbedding_lowerPatch]
    apply image_mono
    rintro q ⟨hq, h⟩
    have hle := smoothedSheetHeight_le ρ hf hg hfg horder q.fst
    have hm := equatorHeight_eq d ρ f g hf hg q.fst
    exact ⟨hq, by linarith⟩
  clearance_top := by
    rintro _ ⟨_, ⟨z, _, rfl⟩, rfl⟩ _ ⟨q, ⟨_, hq⟩, rfl⟩
    rw [(A).dist_map]
    exact cut_clearance_upper d ρ hρ f g hf hg hfg horder hη hw hwb z hq
  clearance_bottom := by
    rintro _ ⟨_, ⟨z, _, rfl⟩, rfl⟩ _ ⟨q, ⟨_, hq⟩, rfl⟩
    rw [(A).dist_map]
    exact cut_clearance_lower d ρ hρ f g hf hg hfg horder hη hw hwb z hq

end Lens

end ExtendibilityPaper.SectionNine.ReverseEquatorialCut

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.diskEmbedding_upperPatch,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.diskEmbedding_lowerPatch,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.boundary_above_cut_iff,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.boundary_below_cut_iff,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.lensEquatorialCut] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
