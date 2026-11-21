import ExtendibilityPaper.SectionNine.ReverseEquatorialCutReplacement
import ExtendibilityPaper.Geometry.PhysicalSmoothReplacement
import ExtendibilityPaper.Geometry.ReachSimilarity

/-! # The equatorial cut at the physical scale

The cut of the normalized replacement is carried through the similarity
that restores the physical scale. All lengths scale by the similarity
ratio. For the actual replacement disk at physical thickness δ the ribbon
width is a dimensional constant times δ and the clearance from the upper
and lower faces is δ/16. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology
open scoped ContDiff NNReal Manifold Pointwise
namespace ExtendibilityPaper.SectionNine.ReverseEquatorialCut
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.SmoothedRoundedLens

section Similarity
variable {n : ℕ}

theorem dist_similarity (c : Ambient n) {s : ℝ} (hs : 0 < s) (L : Ambient n ≃ₗᵢ[ℝ] Ambient n)
    (x y : Ambient n) : dist (c + s • L x) (c + s • L y) = s * dist x y := by
  rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hs.le, L.dist_map]

theorem similarity_injective (c : Ambient n) {s : ℝ} (hs : 0 < s)
    (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) : Function.Injective (fun x : Ambient n => c + s • L x) :=
  (ambientSimilarity c s hs L).injective

theorem infDist_similarity (c : Ambient n) {s : ℝ} (hs : 0 < s)
    (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) (x : Ambient n) (B : Set (Ambient n)) :
    infDist (c + s • L x) ((fun y => c + s • L y) '' B) = s * infDist x B := by
  have himage : (fun y => c + s • L y) '' B =
      (IsometryEquiv.addLeft c) '' ((fun y => s • y) '' (L '' B)) := by
    rw [Set.image_image, Set.image_image]
    rfl
  rw [himage]
  have h1 : c + s • L x = IsometryEquiv.addLeft c (s • L x) := rfl
  rw [h1, infDist_image (IsometryEquiv.addLeft c).isometry]
  change infDist (s • L x) (s • (L '' B)) = _
  rw [infDist_smul₀ hs.ne', Real.norm_of_nonneg hs.le, infDist_image L.isometry]

end Similarity

namespace EquatorialCut
variable {d : ℕ} {F : SmoothDiskEmbedding (d+1)} {width clearance : ℝ}

/-- Smaller widths and clearances remain valid. -/
def mono (E : EquatorialCut F width clearance) {width' clearance' : ℝ}
    (hw : width' ≤ width) (hc : clearance' ≤ clearance) :
    EquatorialCut F width' clearance' where
  cut := E.cut
  upper := E.upper
  lower := E.lower
  top := E.top
  bottom := E.bottom
  cut_disk := E.cut_disk
  cut_subset := E.cut_subset
  cut_rim := E.cut_rim
  cover := E.cover
  inter := E.inter
  upper_ball := E.upper_ball
  lower_ball := E.lower_ball
  upper_boundary := E.upper_boundary
  lower_boundary := E.lower_boundary
  ribbon := fun x hx h => E.ribbon x hx (h.trans_le hw)
  core := fun x hx => (E.core x hx).imp_left fun h => (min_le_min hw hc).trans h
  top_subset := E.top_subset
  bottom_subset := E.bottom_subset
  clearance_top := fun x hx q hq => hc.trans (E.clearance_top x hx q hq)
  clearance_bottom := fun x hx q hq => hc.trans (E.clearance_bottom x hx q hq)

/-- Within the ribbon a cut point is equally far from both marked patches
and from the whole boundary, and its nearest point is on the equator. -/
theorem patch_infDist_eq (E : EquatorialCut F width clearance) {x : Ambient (d+1)}
    (hx : x ∈ E.cut) (h : infDist x (range F.boundaryMap) < width) :
    infDist x (F.lowerPatch (Fin.last d)) = infDist x (range F.boundaryMap) ∧
    infDist x (F.upperPatch (Fin.last d)) = infDist x (range F.boundaryMap) ∧
    infDist x (F.equator (Fin.last d)) = infDist x (range F.boundaryMap) := by
  obtain ⟨γ, hγ, hd⟩ := E.ribbon x hx h
  have hl := F.equator_subset_lowerPatch (Fin.last d) hγ
  have hu := F.equator_subset_upperPatch (Fin.last d) hγ
  have hsubl : F.lowerPatch (Fin.last d) ⊆ range F.boundaryMap := image_subset_range _ _
  have hsubu : F.upperPatch (Fin.last d) ⊆ range F.boundaryMap := image_subset_range _ _
  have hsube : F.equator (Fin.last d) ⊆ range F.boundaryMap := image_subset_range _ _
  refine ⟨le_antisymm (hd ▸ infDist_le_dist_of_mem hl) (infDist_le_infDist_of_subset hsubl ⟨γ, hl⟩),
    le_antisymm (hd ▸ infDist_le_dist_of_mem hu) (infDist_le_infDist_of_subset hsubu ⟨γ, hu⟩),
    le_antisymm (hd ▸ infDist_le_dist_of_mem hγ) (infDist_le_infDist_of_subset hsube ⟨γ, hγ⟩)⟩

variable [NeZero (d+1)]

/-- A positive similarity carries the cut to the similar disk and scales
its width and clearance. -/
def similarity (E : EquatorialCut F width clearance) (c : Ambient (d+1)) (s : ℝ) (hs : 0 < s)
    (L : Ambient (d+1) ≃ₗᵢ[ℝ] Ambient (d+1)) :
    EquatorialCut (F.similarity c s hs L) (s*width) (s*clearance) where
  cut := (fun x => c + s • L x) '' E.cut
  upper := (fun x => c + s • L x) '' E.upper
  lower := (fun x => c + s • L x) '' E.lower
  top := (fun x => c + s • L x) '' E.top
  bottom := (fun x => c + s • L x) '' E.bottom
  cut_disk := by
    obtain ⟨h⟩ := E.cut_disk
    exact ⟨h.trans ((ambientSimilarity c s hs L).toHomeomorph.image E.cut)⟩
  cut_subset := by
    rw [SmoothDiskEmbedding.similarity_image]
    exact image_mono E.cut_subset
  cut_rim := by
    rw [SmoothDiskEmbedding.similarity_boundary_range,
      ← image_inter (similarity_injective c hs L), E.cut_rim,
      SmoothDiskEmbedding.similarity_equator]
  cover := by
    rw [SmoothDiskEmbedding.similarity_image, ← image_union, E.cover]
  inter := by
    rw [← image_inter (similarity_injective c hs L), E.inter]
  upper_ball := by
    obtain ⟨h⟩ := E.upper_ball
    exact ⟨h.trans ((ambientSimilarity c s hs L).toHomeomorph.image E.upper)⟩
  lower_ball := by
    obtain ⟨h⟩ := E.lower_ball
    exact ⟨h.trans ((ambientSimilarity c s hs L).toHomeomorph.image E.lower)⟩
  upper_boundary := by
    rw [SmoothDiskEmbedding.similarity_boundary_range,
      ← image_inter (similarity_injective c hs L), E.upper_boundary,
      SmoothDiskEmbedding.similarity_upperPatch]
  lower_boundary := by
    rw [SmoothDiskEmbedding.similarity_boundary_range,
      ← image_inter (similarity_injective c hs L), E.lower_boundary,
      SmoothDiskEmbedding.similarity_lowerPatch]
  ribbon := by
    rintro _ ⟨x, hx, rfl⟩ h
    rw [SmoothDiskEmbedding.similarity_boundary_range, infDist_similarity c hs L] at h ⊢
    obtain ⟨γ, hγ, hd⟩ := E.ribbon x hx (lt_of_mul_lt_mul_left h hs.le)
    refine ⟨c + s • L γ, ?_, ?_⟩
    · rw [SmoothDiskEmbedding.similarity_equator]
      exact ⟨γ, hγ, rfl⟩
    · rw [dist_similarity c hs L, hd]
  core := by
    rintro _ ⟨x, hx, rfl⟩
    rw [SmoothDiskEmbedding.similarity_boundary_range, infDist_similarity c hs L]
    rcases E.core x hx with h | ⟨γ, hγ, hd⟩
    · left
      rw [← mul_min_of_nonneg _ _ hs.le]
      exact mul_le_mul_of_nonneg_left h hs.le
    · right
      refine ⟨c + s • L γ, ?_, ?_⟩
      · rw [SmoothDiskEmbedding.similarity_equator]
        exact ⟨γ, hγ, rfl⟩
      · rw [dist_similarity c hs L, hd]
  top_subset := by
    rw [SmoothDiskEmbedding.similarity_upperPatch]
    exact image_mono E.top_subset
  bottom_subset := by
    rw [SmoothDiskEmbedding.similarity_lowerPatch]
    exact image_mono E.bottom_subset
  clearance_top := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [dist_similarity c hs L]
    exact mul_le_mul_of_nonneg_left (E.clearance_top x hx q hq) hs.le
  clearance_bottom := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [dist_similarity c hs L]
    exact mul_le_mul_of_nonneg_left (E.clearance_bottom x hx q hq) hs.le

end EquatorialCut

section Actual
variable (d : ℕ) [NeZero d]

theorem baseRim_nonempty (ρ : ℝ) (f : Ambient d → Ambient d × ℝ) : (baseRim d ρ f).Nonempty :=
  ⟨smoothedSheetBase d ρ f (EuclideanSpace.single 0 1), EuclideanSpace.single 0 1, by simp, rfl⟩

omit [NeZero d] in
theorem smoothedBaseReachCoefficient_le : smoothedBaseReachCoefficient d ≤ 1/8 := by
  unfold smoothedBaseReachCoefficient
  have hC := (mollifierSecondDerivativeConstant d).coe_nonneg
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- The ribbon width of the cut, a dimensional constant times the thickness. -/
def cutWidth (t : ℝ) : ℝ := smoothedBaseReachCoefficient d * t / 128

omit [NeZero d] in
theorem cutWidth_pos {t : ℝ} (ht : 0 < t) : 0 < cutWidth d t := by
  unfold cutWidth
  have := smoothedBaseReachCoefficient_pos d
  positivity

variable (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)

/-- The equatorial cut of the actual normalized replacement disk. -/
def replacementEquatorialCut :
    EquatorialCut (replacementDiskEmbedding d t ht ht1 f g hf hg hfg horder)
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
  have E := lensEquatorialCut d (t/32) (by positivity) f g hf hg (t/32) (t/4) hfg horder
    (by positivity) (by linarith) (by linarith) (w := baseReach d (t/32) / 2)
    (by linarith) hw hwR (by linarith) (baseRim_nonempty d (t/32) f)
  refine E.mono ?_ ?_
  · unfold cutWidth baseReach
    apply le_of_eq
    ring
  · linarith

variable (δ r : ℝ) (hδ : 0 < δ) (hr : 0 < r) (hδr : δ ≤ r)
variable (c : Ambient (d+1)) (L : Ambient (d+1) ≃ₗᵢ[ℝ] Ambient (d+1))

/-- The equatorial cut of the actual replacement disk at the physical
scale. The ribbon width is a dimensional constant times the physical
thickness δ, and the clearance from the upper and lower faces is δ/16. -/
def physicalEquatorialCut :
    EquatorialCut (PhysicalSmoothReplacement.diskEmbedding d δ r hδ hr hδr f g hf hg hfg horder c L)
      (cutWidth d δ) (δ/16) := by
  have E := (replacementEquatorialCut d (δ/r) (div_pos hδ hr) ((div_le_one hr).mpr hδr)
    f g hf hg hfg horder).similarity c r hr L
  refine E.mono ?_ ?_
  · unfold cutWidth
    apply le_of_eq
    field_simp
  · apply le_of_eq
    field_simp

end Actual

end ExtendibilityPaper.SectionNine.ReverseEquatorialCut

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.EquatorialCut.mono,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.EquatorialCut.patch_infDist_eq,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.EquatorialCut.similarity,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.replacementEquatorialCut,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.physicalEquatorialCut] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
