import ExtendibilityPaper.SectionNine.ReverseArmMetricDiskRegular
import ExtendibilityPaper.SectionNine.ReverseArmMetricDiskContinuation
import ExtendibilityPaper.SectionNine.ReverseArmHeightWallMetric
import ExtendibilityPaper.Geometry.SmoothDiskPrescribedSmoothingRoundification
import ExtendibilityPaper.Geometry.SmoothDiskAmbientDiffeomorph

/-! # The default hole of a completed arm is a smooth disk

For a disk of tame radius `R ≥ 12a` whose near patch about the pole `n` has
reach `R`, the default hole of thickness `a` is the image of a smooth
embedded disk, it is roundifiable about the centre of the patch together
with its strict sublevel, and it is an admissible hole between the wall radii
`5a/4` and `3a/2 + a/1024`.

The seed is the closed sublevel at `3a/2` of the mollified distance to the
near patch, which is roundifiable by the patch roundification. It is the
member `τ = 5a/4` of the clipping family, because there the slab of
half-width `9a/4` contains the cap tube with margin. Every member with
`τ ≥ 0` has a regular zero level, and all members lie in the closed
neighborhood of radius `2a` of the patch, so the sublevel continuation
brings roundifiability down to `τ = 0`. No property of the final hole is
assumed.

For the two poles of a coordinate axis this gives both completed arms of
Theorem 9.13 with the default holes and separation `a/4`, from tameness of
the boundary sphere and reach of the equator alone. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Metric Topology Filter
open scoped ContDiff InnerProductSpace Manifold
namespace ExtendibilityPaper.SectionNine.ReverseArmMetricDisk
open ExtendibilityPaper.Geometry RoundBall MicroRecipe ReverseParallelCore ReverseCompletedArm
  ReverseCompletedArmTameness ReverseArmPhysicalDefiners ReverseArmHeightWall
  ExtendibilityPaper.Geometry.SmoothRoundIsotopy

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (n : Ambient d) (hn : ‖n‖ = 1)
variable (normal : F.toImmersedRegion.UnitNormal) {R : ℝ}
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable (hreach : HasReach (nearPatch F n) R)
variable {a : ℝ} (ha : 0 < a)

local notation "ht" => F.signedNormalHeight normal hTube

section Values

include hn in
/-- Off the closed neighborhood of radius `2a` of the near patch every
member of the clipping family is positive. -/
theorem clipFunctional_pos_of_far (τ : ℝ) {x : Ambient d}
    (hx : x ∉ cthickening (2*a) (nearPatch F n)) : 0 < clipFunctional F n a ha τ x := by
  have hσ := capKernel_pos ha
  have hσeq : capKernel a = a/1024 := rfl
  have hfar : 2*a < infDist x (nearPatch F n) := by
    by_contra hcon
    obtain ⟨y,hy,hxy⟩ := (isCompact_nearPatch F n).exists_infDist_eq_dist
      (nearPatch_nonempty F n hn) x
    exact hx (mem_cthickening_of_dist_le x y (2*a) _ hy (by rw [← hxy]; exact not_lt.mp hcon))
  obtain ⟨herr1,-⟩ := abs_le.mp (smoothDistance_error_le (nearPatch F n) (capKernel a) hσ x)
  have hU : 0 < capFunctional F n a ha x := by
    change 0 < smoothDistance (nearPatch F n) (capKernel a) hσ x - 3*a/2
    linarith
  exact hU.trans_le ((le_max_left _ _).trans
    (max_le_smoothMaximum (clipWidth_pos ha) _ (slabFunctional F a x - τ)))

include hn hTube ha in
/-- The value of the slab functional at a point close to the near patch, in
terms of its distance to the boundary sphere. -/
theorem slabFunctional_near (hR : 12*a ≤ R) {x : Ambient d}
    (hD : infDist x (nearPatch F n) ≤ 2*a) :
    infDist x (range F.boundaryMap) ≤ infDist x (nearPatch F n) ∧
      (infDist x (range F.boundaryMap) ≤ a/2 → slabFunctional F a x ≤ -(a/2)) ∧
      (a/2 ≤ infDist x (range F.boundaryMap) →
        slabFunctional F a x = infDist x (range F.boundaryMap) - a) := by
  have hne := nearPatch_nonempty F n hn
  have P := slabProfile_isSlabProfile (η := a) (b₀ := a) (ℓ := 1) ha one_pos
  have hbd : infDist x (range F.boundaryMap) ≤ infDist x (nearPatch F n) :=
    infDist_le_infDist_of_subset (nearPatch_subset F n) hne
  have hz : x ∈ thickening R (range F.boundaryMap) :=
    (mem_thickening_iff_infDist_lt (boundary_nonempty F)).mpr (by linarith)
  have hht : |ht x| = infDist x (range F.boundaryMap) := F.abs_signedNormalHeight normal hTube hz
  have hsval : slabFunctional F a x = slabProfile a a 1 (ht x) :=
    slabDefiner_eq_height F normal hTube P hz
  refine ⟨hbd,fun h => ?_,fun h => ?_⟩
  · rw [hsval]
    exact slabProfile_le_of_small ha (by rw [hht]; exact h)
  · rw [hsval, slabProfile_eq_abs ha (by rw [hht]; exact h) (by rw [hht]; linarith), hht]

include hn hTube in
/-- At the slab parameter `5a/4` the slab is inactive on the cap tube. -/
theorem slab_inactive_top (hR : 12*a ≤ R) {x : Ambient d}
    (hU : capFunctional F n a ha x ≤ 0) :
    clipWidth a ≤ capFunctional F n a ha x - (slabFunctional F a x - 5*a/4) := by
  have hσ := capKernel_pos ha
  have hσeq : capKernel a = a/1024 := rfl
  have hηeq : clipWidth a = a/8 := rfl
  have hUeq : capFunctional F n a ha x =
      smoothDistance (nearPatch F n) (capKernel a) hσ x - 3*a/2 := rfl
  obtain ⟨herr1,herr2⟩ := abs_le.mp (smoothDistance_error_le (nearPatch F n) (capKernel a) hσ x)
  have hD : infDist x (nearPatch F n) ≤ 2*a := by linarith
  obtain ⟨hbd,hsmall,hlarge⟩ := slabFunctional_near F n hn normal hTube ha hR hD
  have h0 : 0 ≤ infDist x (range F.boundaryMap) := infDist_nonneg
  rcases le_total (infDist x (range F.boundaryMap)) (a/2) with h | h
  · have := hsmall h
    linarith
  · rw [hlarge h]
    linarith

include hn hTube in
/-- The member `τ = 5a/4` is the closed sublevel of the mollified distance. -/
theorem clippedHole_top (hR : 12*a ≤ R) :
    clippedHole F n a ha (5*a/4) =
      smoothDistanceSublevel (nearPatch F n) (3*a/2) (capKernel a) (capKernel_pos ha) := by
  have hη := clipWidth_pos ha
  ext x
  change smoothMaximum (clipWidth a) (capFunctional F n a ha x) (slabFunctional F a x - 5*a/4) ≤ 0 ↔
    smoothDistance (nearPatch F n) (capKernel a) (capKernel_pos ha) x ≤ 3*a/2
  have hUiff : capFunctional F n a ha x ≤ 0 ↔
      smoothDistance (nearPatch F n) (capKernel a) (capKernel_pos ha) x ≤ 3*a/2 := by
    change smoothDistance (nearPatch F n) (capKernel a) (capKernel_pos ha) x - 3*a/2 ≤ 0 ↔ _
    exact sub_nonpos
  rw [← hUiff]
  constructor
  · intro h
    exact ((le_max_left _ _).trans (max_le_smoothMaximum hη _ _)).trans h
  · intro h
    rw [smoothMaximum_eq_left hη (slab_inactive_top F n hn normal hTube ha hR h)]
    exact h

include hn hTube in
/-- The strict sublevel of the member `τ = 5a/4`. -/
theorem clippedInterior_top (hR : 12*a ≤ R) :
    clippedInterior F n a ha (5*a/4) =
      {x | smoothDistance (nearPatch F n) (capKernel a) (capKernel_pos ha) x < 3*a/2} := by
  have hη := clipWidth_pos ha
  ext x
  change smoothMaximum (clipWidth a) (capFunctional F n a ha x) (slabFunctional F a x - 5*a/4) < 0 ↔
    smoothDistance (nearPatch F n) (capKernel a) (capKernel_pos ha) x < 3*a/2
  have hUiff : capFunctional F n a ha x < 0 ↔
      smoothDistance (nearPatch F n) (capKernel a) (capKernel_pos ha) x < 3*a/2 := by
    change smoothDistance (nearPatch F n) (capKernel a) (capKernel_pos ha) x - 3*a/2 < 0 ↔ _
    exact sub_neg
  rw [← hUiff]
  constructor
  · intro h
    exact ((le_max_left _ _).trans (max_le_smoothMaximum hη _ _)).trans_lt h
  · intro h
    rw [smoothMaximum_eq_left hη (slab_inactive_top F n hn normal hTube ha hR h.le)]
    exact h

end Values

section Sandwich

include hn hTube in
/-- The default hole is an admissible hole between the wall radii `5a/4` and
`3a/2 + a/1024`. -/
theorem defaultHole_sandwich (hR : 12*a ≤ R) :
    MetricSandwich F n a (5*a/4) (3*a/2 + a/1024) (defaultHole F n a ha) := by
  have hη := clipWidth_pos ha
  have hσ := capKernel_pos ha
  have hσeq : capKernel a = a/1024 := rfl
  have hηeq : clipWidth a = a/8 := rfl
  constructor
  · rintro x ⟨hxa,hxc⟩
    have hxc' : infDist x (nearPatch F n) ≤ 5*a/4 := hxc
    have hxa' : infDist x (range F.boundaryMap) ≤ a := infDist_le_of_mem_cthickening F ha.le hxa
    obtain ⟨-,herr2⟩ := abs_le.mp (smoothDistance_error_le (nearPatch F n) (capKernel a) hσ x)
    have hU : capFunctional F n a ha x ≤ -(3*a/16) := by
      change smoothDistance (nearPatch F n) (capKernel a) hσ x - 3*a/2 ≤ _
      linarith
    obtain ⟨-,hsmall,hlarge⟩ := slabFunctional_near F n hn normal hTube ha hR
      (by linarith : infDist x (nearPatch F n) ≤ 2*a)
    have hV : slabFunctional F a x ≤ 0 := by
      rcases le_total (infDist x (range F.boundaryMap)) (a/2) with h | h
      · linarith [hsmall h]
      · rw [hlarge h]
        linarith
    change smoothMaximum (clipWidth a) (capFunctional F n a ha x) (slabFunctional F a x - 0) ≤ 0
    rw [sub_zero]
    by_cases h : clipWidth a ≤ |capFunctional F n a ha x - slabFunctional F a x|
    · rw [smoothMaximum_eq_max hη h]
      exact max_le (by linarith) hV
    · have h2 := smoothMaximum_le_max_add hη (capFunctional F n a ha x) (slabFunctional F a x)
      have h3 := abs_lt.mp (not_le.mp h)
      have hm : max (capFunctional F n a ha x) (slabFunctional F a x) ≤ -(clipWidth a/2) :=
        max_le (by linarith) (by linarith [h3.1])
      linarith
  · intro x hx
    have hx' : smoothMaximum (clipWidth a) (capFunctional F n a ha x) (slabFunctional F a x - 0) ≤ 0 :=
      hx
    rw [sub_zero] at hx'
    have hmax := (max_le_smoothMaximum hη (capFunctional F n a ha x) (slabFunctional F a x)).trans
      hx'
    have hU : capFunctional F n a ha x ≤ 0 := (le_max_left _ _).trans hmax
    have hV : slabFunctional F a x ≤ 0 := (le_max_right _ _).trans hmax
    obtain ⟨herr1,-⟩ := abs_le.mp (smoothDistance_error_le (nearPatch F n) (capKernel a) hσ x)
    have hUeq : capFunctional F n a ha x =
        smoothDistance (nearPatch F n) (capKernel a) hσ x - 3*a/2 := rfl
    have hD : infDist x (nearPatch F n) ≤ 3*a/2 + a/1024 := by linarith
    obtain ⟨-,hsmall,hlarge⟩ := slabFunctional_near F n hn normal hTube ha hR
      (by linarith : infDist x (nearPatch F n) ≤ 2*a)
    have hslab : infDist x (range F.boundaryMap) ≤ a := by
      rcases le_total (infDist x (range F.boundaryMap)) (a/2) with h | h
      · linarith
      · rw [hlarge h] at hV
        linarith
    refine ⟨?_,hD⟩
    obtain ⟨y,hy,hxy⟩ := F.isCompact_boundary.exists_infDist_eq_dist (boundary_nonempty F) x
    exact mem_cthickening_of_dist_le x y a _ hy (hxy ▸ hslab)

end Sandwich

section Disk

omit [NeZero d] in
/-- A roundifiable body is the image of a smooth embedded disk. -/
theorem exists_disk_of_roundifiable [NeZero d] {S O : Set (Ambient d)} {c : Ambient d}
    (h : Roundifiable S O c) : ∃ G : SmoothDiskEmbedding d, G.image = S := by
  obtain ⟨B,-,hround⟩ := h
  obtain ⟨r,hr,-,H,-,-,-,hS,-,-⟩ := hround 1 one_pos
  refine ⟨(SmoothDiskEmbedding.round c r hr).postcompose (H 1).symm,?_⟩
  rw [SmoothDiskEmbedding.postcompose_image, SmoothDiskEmbedding.round_image, ← hS,
    (H 1).symm_image_image]

include hn hTube hc hreach in
/-- **Every clipped cap tube is roundifiable.** For every slab parameter
between `0` and `5a/4` the clipped hole and its strict sublevel are carried
onto arbitrarily small concentric round balls about the centre of the near
patch by a compactly supported smooth ambient isotopy. -/
theorem clippedHole_roundifiable (hR : 12*a ≤ R) {τ : ℝ} (hτ : τ ∈ Icc 0 (5*a/4)) :
    Roundifiable (clippedHole F n a ha τ) (clippedInterior F n a ha τ)
      (F.stereographicBoundaryParam n hn 0) := by
  have hR0 : 0 < R := by linarith
  have himage := F.image_stereographicBoundaryParam_closedBall n hn
  have hseed := F.patch_smoothDistance_roundifiable normal n hn hc hTube hR0
    (by rw [himage]; exact hreach) (w := 3*a/2) (σ := capKernel a) (by positivity)
    (by linarith) (capKernel_pos ha) (by unfold capKernel; linarith)
  rw [himage] at hseed
  have htop : Roundifiable (clippedHole F n a ha (5*a/4)) (clippedInterior F n a ha (5*a/4))
      (F.stereographicBoundaryParam n hn 0) := by
    rw [clippedHole_top F n hn normal hTube ha hR, clippedInterior_top F n hn normal hTube ha hR]
    exact hseed
  refine (roundifiable_sublevel_iff (Φ := clipFunctional F n a ha) (a := τ) (b := 5*a/4)
    (K := cthickening (2*a) (nearPatch F n)) hτ.2
    (contDiff_clipFamily F n normal hTube hc ha hR) (isCompact_nearPatch F n).cthickening
    (fun σ _ x hx => clipFunctional_pos_of_far F n hn ha σ hx) (fun σ hσ x hx => ?_)
    (F.stereographicBoundaryParam n hn 0)).mpr htop
  have hg := clip_gradient F n hn normal hTube hc hreach ha hR (hτ.1.trans hσ.1) hx
  linarith

include hn hTube hc hreach in
/-- **The default hole is roundifiable.** -/
theorem defaultHole_roundifiable (hR : 12*a ≤ R) :
    Roundifiable (defaultHole F n a ha) (clippedInterior F n a ha 0)
      (F.stereographicBoundaryParam n hn 0) :=
  clippedHole_roundifiable F n hn normal hTube hc hreach ha hR
    ⟨le_rfl,by positivity⟩

include hn hTube hc hreach in
/-- **The default hole is a smooth disk and an admissible hole.** -/
theorem exists_defaultHole_disk (hR : 12*a ≤ R) :
    ∃ G : SmoothDiskEmbedding d, G.image = defaultHole F n a ha ∧
      MetricSandwich F n a (5*a/4) (3*a/2 + a/1024) G.image := by
  obtain ⟨G,hG⟩ := exists_disk_of_roundifiable
    (defaultHole_roundifiable F n hn normal hTube hc hreach ha hR)
  exact ⟨G,hG,hG ▸ defaultHole_sandwich F n hn normal hTube ha hR⟩

end Disk

section Arms
variable (i : Fin d)

local notation "e" => EuclideanSpace.single i (1:ℝ)

include hTube in
/-- **Both completed arms of Theorem 9.13 with the default holes.** For a
boundary sphere tame at `R ≥ 12a` whose equator has reach `R`, the default
holes about the two poles are images of smooth embedded disks, and with
these two disks the completed arms hold with separation `a/4`. -/
theorem exists_default_completedArms (hΓ : HasReach (F.equator i) R) (hR : 12*a ≤ R) :
    ∃ (Gu Gl : SmoothDiskEmbedding d) (q : Configuration (Ambient d)),
      Gu.image = defaultHole F (e : Ambient d) a ha ∧
      Gl.image = defaultHole F (-(e : Ambient d)) a ha ∧
      CompletedArms F i a (a/4)
        (F.smoothInnerDisk normal (by linarith : 0 < R) hTube ha (by linarith : a ≤ R/4) hc)
        q Gu Gl := by
  have hR0 : 0 < R := by linarith
  have htame : F.IsTameBoundary R := ⟨hR0,normal,hc,hTube⟩
  have hru : HasReach (nearPatch F (e : Ambient d)) R := by
    rw [nearPatch_pole F i]
    exact F.upperPatch_hasReach i htame hΓ
  have hrl : HasReach (nearPatch F (-(e : Ambient d))) R := by
    rw [nearPatch_neg_pole F i]
    exact F.lowerPatch_hasReach i htame hΓ
  obtain ⟨Gu,hGu,Su⟩ := exists_defaultHole_disk F (e : Ambient d) (norm_pole i) normal hTube hc
    hru ha hR
  obtain ⟨Gl,hGl,Sl⟩ := exists_defaultHole_disk F (-(e : Ambient d)) (norm_neg_pole i) normal
    hTube hc hrl ha hR
  obtain ⟨q,hq⟩ := completedArms_of_metricSandwich F normal i hTube hc hR0 ha
    (by linarith : 8*a ≤ R) (by positivity : (0:ℝ) < a/4) (by linarith : a + a/4 ≤ 5*a/4)
    (by linarith : 3*a/2 + a/1024 < 2*a) (by linarith : a + a/4 ≤ 5*a/4)
    (by linarith : 3*a/2 + a/1024 < 2*a) Gu Gl Su Sl
  exact ⟨Gu,Gl,q,hGu,hGl,hq⟩

end Arms

end ExtendibilityPaper.SectionNine.ReverseArmMetricDisk

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.clippedHole_top,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.clippedInterior_top,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.defaultHole_sandwich,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.exists_disk_of_roundifiable,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.clippedHole_roundifiable,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.defaultHole_roundifiable,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.exists_defaultHole_disk,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.exists_default_completedArms] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.exists_defaultHole_disk
#print axioms ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.exists_default_completedArms
