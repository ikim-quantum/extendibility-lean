import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleCommonTameness

/-!
# Actual normal offsets of the three compatible holed pieces

The previously constructed collars place every inward offset in the literal
piece. Their full product-boundary normal strips are injective at the common
dimension-dependent scale, including both inner and outer components.
-/

noncomputable section
open Set Metric
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth)

include htame hΓ haR hL hcover hmargin in
theorem regularCompatibleUpperHoled_inward_mem
    (z : F.RegularCompatibleUpperHoledBoundary i a ha L) (t : EuclideanHalfSpace 1)
    (ht : t.val 0 < regularCompatibleTameRadius d a) :
    F.regularCompatibleLeftDefiningFunction i a ha L
      (z.val - t.val 0 • SmoothLevel.normal
        (F.regularCompatibleLeftDefiningFunction i a ha L) z.val) ≤ 0 := by
  let := F.regularCompatibleUpperHoledSourceChartedSpace i htame hΓ ha haR hL hcover hmargin
  let := F.regularCompatibleUpperHoledBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin
  let P := F.regularCompatibleUpperHoledPoint i htame hΓ ha haR hL hcover hmargin
  have hp : (z,t) ∈ P.collar.chart.source := by
    rw [P.collar.source_eq]
    exact ht
  have hmem : F.regularCompatibleLeftDefiningFunction i a ha L
      (P.f.map (P.collar.chart (z,t))) ≤ 0 := (P.collar.chart (z,t)).property
  rw [P.collar.normal_formula (z,t) hp] at hmem
  exact hmem

include htame hΓ haR hL hcover hmargin in
theorem regularCompatibleUpperHoled_normalMap_injOn :
    InjOn (NormalTube.normalMap
      (Subtype.val : F.RegularCompatibleUpperHoledBoundary i a ha L → Ambient d)
      (fun z => SmoothLevel.normal (F.regularCompatibleLeftDefiningFunction i a ha L) z.val))
      (univ ×ˢ Ioo (-regularCompatibleTameRadius d a) (regularCompatibleTameRadius d a)) :=
  SmoothHoledBall.normalMap_injOn
    (F.contDiff_regularCompatibleUpperFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleUpperHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleUpperHoled_innerRegular i htame hΓ ha haR)
    (regularCompatibleTameRadius_pos d ha)
    (F.regularCompatibleTameRadius_le_outerRadius ha hcover hmargin)
    (F.regularCompatibleUpperLevel_tameDepth i ha hcover hmargin)
    (F.regularCompatibleUpper_tameNormalMap_injOn i htame hΓ ha haR)

include htame hΓ haR hL hcover hmargin in
theorem regularCompatibleLowerHoled_inward_mem
    (z : F.RegularCompatibleLowerHoledBoundary i a ha L) (t : EuclideanHalfSpace 1)
    (ht : t.val 0 < regularCompatibleTameRadius d a) :
    F.regularCompatibleRightDefiningFunction i a ha L
      (z.val - t.val 0 • SmoothLevel.normal
        (F.regularCompatibleRightDefiningFunction i a ha L) z.val) ≤ 0 := by
  let := F.regularCompatibleLowerHoledSourceChartedSpace i htame hΓ ha haR hL hcover hmargin
  let := F.regularCompatibleLowerHoledBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin
  let P := F.regularCompatibleLowerHoledPoint i htame hΓ ha haR hL hcover hmargin
  have hp : (z,t) ∈ P.collar.chart.source := by
    rw [P.collar.source_eq]
    exact ht
  have hmem : F.regularCompatibleRightDefiningFunction i a ha L
      (P.f.map (P.collar.chart (z,t))) ≤ 0 := (P.collar.chart (z,t)).property
  rw [P.collar.normal_formula (z,t) hp] at hmem
  exact hmem

include htame hΓ haR hL hcover hmargin in
theorem regularCompatibleLowerHoled_normalMap_injOn :
    InjOn (NormalTube.normalMap
      (Subtype.val : F.RegularCompatibleLowerHoledBoundary i a ha L → Ambient d)
      (fun z => SmoothLevel.normal (F.regularCompatibleRightDefiningFunction i a ha L) z.val))
      (univ ×ˢ Ioo (-regularCompatibleTameRadius d a) (regularCompatibleTameRadius d a)) :=
  SmoothHoledBall.normalMap_injOn
    (F.contDiff_regularCompatibleLowerFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleLowerHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleLowerHoled_innerRegular i htame hΓ ha haR)
    (regularCompatibleTameRadius_pos d ha)
    (F.regularCompatibleTameRadius_le_outerRadius ha hcover hmargin)
    (F.regularCompatibleLowerLevel_tameDepth i ha hcover hmargin)
    (F.regularCompatibleLower_tameNormalMap_injOn i htame hΓ ha haR)

include htame hΓ haR hL hcover hmargin in
theorem regularCompatibleCommonHoled_inward_mem
    (z : F.RegularCompatibleCommonHoledBoundary i a ha L) (t : EuclideanHalfSpace 1)
    (ht : t.val 0 < regularCompatibleTameRadius d a) :
    F.regularCompatibleCommonDefiningFunction i a ha L
      (z.val - t.val 0 • SmoothLevel.normal
        (F.regularCompatibleCommonDefiningFunction i a ha L) z.val) ≤ 0 := by
  let := F.regularCompatibleCommonHoledSourceChartedSpace i htame hΓ ha haR hL hcover hmargin
  let := F.regularCompatibleCommonHoledBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin
  let P := F.regularCompatibleCommonHoledPoint i htame hΓ ha haR hL hcover hmargin
  have hp : (z,t) ∈ P.collar.chart.source := by
    rw [P.collar.source_eq]
    exact ht
  have hmem : F.regularCompatibleCommonDefiningFunction i a ha L
      (P.f.map (P.collar.chart (z,t))) ≤ 0 := (P.collar.chart (z,t)).property
  rw [P.collar.normal_formula (z,t) hp] at hmem
  exact hmem

include htame hΓ haR hL hcover hmargin in
theorem regularCompatibleCommonHoled_normalMap_injOn :
    InjOn (NormalTube.normalMap
      (Subtype.val : F.RegularCompatibleCommonHoledBoundary i a ha L → Ambient d)
      (fun z => SmoothLevel.normal (F.regularCompatibleCommonDefiningFunction i a ha L) z.val))
      (univ ×ˢ Ioo (-regularCompatibleTameRadius d a) (regularCompatibleTameRadius d a)) :=
  SmoothHoledBall.normalMap_injOn
    (F.contDiff_regularCompatibleCommonFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleCommonHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleCommonHoled_innerRegular i htame hΓ ha haR)
    (regularCompatibleTameRadius_pos d ha)
    (F.regularCompatibleTameRadius_le_outerRadius ha hcover hmargin)
    (F.regularCompatibleCommonLevel_tameDepth i ha hcover hmargin)
    (F.regularCompatibleCommon_tameNormalMap_injOn i htame hΓ ha haR)

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperHoled_inward_mem,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperHoled_normalMap_injOn,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerHoled_inward_mem,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerHoled_normalMap_injOn,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommonHoled_inward_mem,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommonHoled_normalMap_injOn] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
