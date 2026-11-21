import ExtendibilityPaper.Geometry.SmoothDiskCoordinates
import ExtendibilityPaper.Geometry.SmoothChartSupportedMotion
import ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Actual smooth motions supported in the original disk interior

The raw disk embedding itself gives a smooth chart from the open unit ball
onto the physical disk interior. Compactly supported coordinate motions are
conjugated through this actual chart and extended by identity. No ambient
extension of the disk embedding or supplied inverse is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- The given disk representative is smooth at every open-ball point. -/
theorem contDiffAt_ambientMap_interior {x : Ambient d} (hx : x∈ball 0 1) :
    ContDiffAt ℝ ∞ F.ambientMap x :=
  (F.contDiffOn_ambientMap x (ball_subset_closedBall hx)).contDiffAt
    (closedBall_mem_nhds_of_mem hx)

/-- The ordinary derivative on the interior is an actual linear equivalence. -/
theorem exists_ambientMap_interior_derivative_equiv {x : Ambient d} (hx : x∈ball 0 1) :
    ∃ A : Ambient d ≃L[ℝ] Ambient d,
      HasFDerivAt F.ambientMap (A : Ambient d →L[ℝ] Ambient d) x := by
  obtain ⟨A,hA⟩ := F.exists_ambientMap_derivative_equiv (ball_subset_closedBall hx)
  exact ⟨A,hA.hasFDerivAt (closedBall_mem_nhds_of_mem hx)⟩

theorem ambientMap_isLocalHomeomorphOn_interior :
    IsLocalHomeomorphOn F.ambientMap (ball 0 1) := by
  intro x hx
  have hC := F.contDiffAt_ambientMap_interior hx
  obtain ⟨A,hA⟩ := F.exists_ambientMap_interior_derivative_equiv hx
  exact ⟨hC.toOpenPartialHomeomorph _ hA (by simp),
    hC.mem_toOpenPartialHomeomorph_source hA (by simp),rfl⟩

theorem ambientMap_isOpenMap_interior :
    IsOpenMap ((ball 0 1).domRestrict F.ambientMap) := by
  have hlocal : IsLocalHomeomorph ((ball 0 1).domRestrict F.ambientMap) := by
    apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    exact F.ambientMap_isLocalHomeomorphOn_interior.comp
      isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      (fun x _ => x.property)
  exact hlocal.isOpenMap

/-- The actual original disk coordinates, with the full physical interior
as target and the actual ambient representative as forward function. -/
def interiorChart : OpenPartialHomeomorph (Ambient d) (Ambient d) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((F.ambientMap_injOn.mono ball_subset_closedBall).toPartialEquiv F.ambientMap (ball 0 1))
    (F.contDiffOn_ambientMap.continuousOn.mono ball_subset_closedBall)
    F.ambientMap_isOpenMap_interior isOpen_ball

@[simp] theorem interiorChart_apply (x : Ambient d) : F.interiorChart x=F.ambientMap x := rfl
@[simp] theorem interiorChart_source : F.interiorChart.source=ball 0 1 := rfl
@[simp] theorem interiorChart_target : F.interiorChart.target=interior F.image :=
  F.ambientMap_image_ball

theorem contDiffOn_interiorChart : ContDiffOn ℝ ∞ F.interiorChart F.interiorChart.source :=
  F.contDiffOn_ambientMap.mono ball_subset_closedBall

/-- The inverse is derived by the inverse function theorem from the raw
injective disk differential. -/
theorem contDiffOn_interiorChart_symm :
    ContDiffOn ℝ ∞ F.interiorChart.symm F.interiorChart.target := by
  intro y hy
  have hx := F.interiorChart.map_target hy
  obtain ⟨A,hA⟩ := F.exists_ambientMap_interior_derivative_equiv hx
  exact (F.interiorChart.contDiffAt_symm hy hA
    (F.contDiffAt_ambientMap_interior hx)).contDiffWithinAt

/-- The support radius is strictly internal; it need not encode any geometry
or any previously chosen ambient extension. -/
theorem closedBall_subset_interiorChart_source {r : ℝ} (hr : r<1) :
    closedBall (0 : Ambient d) r⊆F.interiorChart.source := by
  intro x hx
  exact lt_of_le_of_lt hx hr

/-- Transport a concrete coordinate diffeomorphism supported strictly inside
the parameter disk to a global physical diffeomorphism. -/
def interiorSupportedMotion {r : ℝ} (hr : r<1) (h : Ambient d ≃ₘ[ℝ] Ambient d)
    (hfix : ∀ x, x∉closedBall (0 : Ambient d) r → h x=x) : Ambient d ≃ₘ[ℝ] Ambient d :=
  SmoothChartSupportedMotion.ambientDiffeomorph F.interiorChart h (isCompact_closedBall _ _)
    (F.closedBall_subset_interiorChart_source hr) hfix
    F.contDiffOn_interiorChart F.contDiffOn_interiorChart_symm

theorem interiorSupportedMotion_apply {r : ℝ} (hr : r<1)
    (h : Ambient d ≃ₘ[ℝ] Ambient d)
    (hfix : ∀ x, x∉closedBall (0 : Ambient d) r → h x=x)
    {x : Ambient d} (hx : x∈ball 0 1) :
    F.interiorSupportedMotion hr h hfix (F.ambientMap x)=F.ambientMap (h x) :=
  SmoothChartSupportedMotion.ambientDiffeomorph_apply F.interiorChart h (isCompact_closedBall _ _)
    (F.closedBall_subset_interiorChart_source hr) hfix
    F.contDiffOn_interiorChart F.contDiffOn_interiorChart_symm hx

theorem interiorSupportedMotion_symm_apply {r : ℝ} (hr : r<1)
    (h : Ambient d ≃ₘ[ℝ] Ambient d)
    (hfix : ∀ x, x∉closedBall (0 : Ambient d) r → h x=x)
    {x : Ambient d} (hx : x∈ball 0 1) :
    (F.interiorSupportedMotion hr h hfix).symm (F.ambientMap x)=F.ambientMap (h.symm x) :=
  SmoothChartSupportedMotion.ambientDiffeomorph_symm_apply F.interiorChart h (isCompact_closedBall _ _)
    (F.closedBall_subset_interiorChart_source hr) hfix
    F.contDiffOn_interiorChart F.contDiffOn_interiorChart_symm hx

/-- The entire complement of the actual compact transported support is fixed. -/
theorem interiorSupportedMotion_fixed {r : ℝ} (hr : r<1)
    (h : Ambient d ≃ₘ[ℝ] Ambient d)
    (hfix : ∀ x, x∉closedBall (0 : Ambient d) r → h x=x)
    {y : Ambient d} (hy : y∉F.ambientMap '' closedBall 0 r) :
    F.interiorSupportedMotion hr h hfix y=y :=
  SmoothChartSupportedMotion.ambientDiffeomorph_fixed F.interiorChart h (isCompact_closedBall _ _)
    (F.closedBall_subset_interiorChart_source hr) hfix
    F.contDiffOn_interiorChart F.contDiffOn_interiorChart_symm hy

/-- In particular, the whole exterior and the original disk boundary are fixed. -/
theorem interiorSupportedMotion_fixed_outside_interior {r : ℝ} (hr : r<1)
    (h : Ambient d ≃ₘ[ℝ] Ambient d)
    (hfix : ∀ x, x∉closedBall (0 : Ambient d) r → h x=x)
    {y : Ambient d} (hy : y∉interior F.image) :
    F.interiorSupportedMotion hr h hfix y=y := by
  apply F.interiorSupportedMotion_fixed hr h hfix
  rintro ⟨x,hx,rfl⟩
  apply hy
  rw [←F.ambientMap_image_ball]
  exact ⟨x,F.closedBall_subset_interiorChart_source hr hx,rfl⟩

theorem interiorSupportedMotion_preserves_interior {r : ℝ} (hr : r<1)
    (h : Ambient d ≃ₘ[ℝ] Ambient d)
    (hfix : ∀ x, x∉closedBall (0 : Ambient d) r → h x=x) (y : Ambient d) :
    F.interiorSupportedMotion hr h hfix y∈interior F.image ↔ y∈interior F.image := by
  constructor
  · intro hh
    by_contra hy
    rw [F.interiorSupportedMotion_fixed_outside_interior hr h hfix hy] at hh
    exact hy hh
  · intro hy
    by_contra hh
    have he := F.interiorSupportedMotion_fixed_outside_interior hr h hfix hh
    have he' := (F.interiorSupportedMotion hr h hfix).injective he
    exact hh (he'.symm ▸ hy)

omit [NeZero d] in
/-- Compact support in the open disk forces preservation of the entire
closed parameter disk, including its pointwise fixed boundary. -/
theorem interiorCoordinateMotion_closedBall_iff {r : ℝ} (hr : r<1)
    (h : Ambient d ≃ₘ[ℝ] Ambient d)
    (hfix : ∀ x, x∉closedBall (0 : Ambient d) r → h x=x) (x : Ambient d) :
    h x∈closedBall (0 : Ambient d) 1 ↔ x∈closedBall (0 : Ambient d) 1 := by
  have hout : ∀z, z∉closedBall (0 : Ambient d) 1 → h z=z := by
    intro z hz
    exact hfix z (fun hh => hz (closedBall_subset_closedBall hr.le hh))
  constructor
  · intro hh
    by_contra hx
    rw [hout x hx] at hh
    exact hx hh
  · intro hx
    by_contra hh
    have he := h.injective (hout (h x) hh)
    exact hh (he.symm ▸ hx)

/-- The closed physical disk is preserved as well as its open interior. -/
theorem interiorSupportedMotion_preserves_image {r : ℝ} (hr : r<1)
    (h : Ambient d ≃ₘ[ℝ] Ambient d)
    (hfix : ∀ x, x∉closedBall (0 : Ambient d) r → h x=x) (y : Ambient d) :
    F.interiorSupportedMotion hr h hfix y∈F.image ↔ y∈F.image := by
  by_cases hy : y∈interior F.image
  · exact iff_of_true
      (interior_subset ((F.interiorSupportedMotion_preserves_interior hr h hfix y).mpr hy))
      (interior_subset hy)
  · rw [F.interiorSupportedMotion_fixed_outside_interior hr h hfix hy]

/-- Conjugacy also holds on the closed parameter disk: at its boundary
both the coordinate and physical motions are exactly the identity. -/
theorem interiorSupportedMotion_apply_disk {r : ℝ} (hr : r<1)
    (h : Ambient d ≃ₘ[ℝ] Ambient d)
    (hfix : ∀ x, x∉closedBall (0 : Ambient d) r → h x=x)
    (x : RoundBall.Source d) :
    F.interiorSupportedMotion hr h hfix (F.map x)=F.ambientMap (h x.val) := by
  by_cases hx : x.val∈ball (0 : Ambient d) 1
  · simpa only [F.ambientMap_coe] using F.interiorSupportedMotion_apply hr h hfix hx
  · have hxr : x.val∉closedBall (0 : Ambient d) r :=
      fun hh => hx (F.closedBall_subset_interiorChart_source hr hh)
    rw [hfix x.val hxr,F.ambientMap_coe]
    apply F.interiorSupportedMotion_fixed hr h hfix
    rintro ⟨u,hu,he⟩
    have hu1 : u∈closedBall (0 : Ambient d) 1 :=
      ball_subset_closedBall (F.closedBall_subset_interiorChart_source hr hu)
    have hue : u=x.val := F.ambientMap_injOn hu1 x.property
      (he.trans (F.ambientMap_coe x).symm)
    exact hxr (hue ▸ hu)

/-- The actual support transported by the original disk is compact and
strictly internal. It is independent of time and of the coordinate motion. -/
theorem isCompact_interiorMotionSupport (r : ℝ) :
    IsCompact (F.ambientMap '' closedBall (0 : Ambient d) r) := by
  by_cases hr : r≤1
  · exact (isCompact_closedBall _ _).image_of_continuousOn
      (F.contDiffOn_ambientMap.continuousOn.mono (closedBall_subset_closedBall hr))
  · have he : F.ambientMap '' closedBall (0 : Ambient d) r=F.image := by
      apply Subset.antisymm
      · rintro _ ⟨x,hx,rfl⟩
        exact ⟨RoundBall.sourceRetraction d x,rfl⟩
      · rw [←F.ambientMap_image_closedBall]
        exact image_mono (closedBall_subset_closedBall (le_of_not_ge hr))
    rw [he]
    exact F.isCompact_image

theorem interiorMotionSupport_subset_interior {r : ℝ} (hr : r<1) :
    F.ambientMap '' closedBall (0 : Ambient d) r⊆interior F.image := by
  rw [←F.ambientMap_image_ball]
  exact image_mono (F.closedBall_subset_interiorChart_source hr)

/-- The actual transported slice at every real parameter value. -/
def interiorSupportedIsotopy {r : ℝ} (hr : r<1)
    (H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
    (hfix : ∀ u x, x∉closedBall (0 : Ambient d) r → H u x=x) (u : ℝ) :
    Ambient d ≃ₘ[ℝ] Ambient d := F.interiorSupportedMotion hr (H u) (hfix u)

theorem contDiff_interiorSupportedIsotopy {r : ℝ} (hr : r<1)
    (H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
    (hfix : ∀ u x, x∉closedBall (0 : Ambient d) r → H u x=x)
    (hH : ContDiff ℝ ∞ (fun p : ℝ×Ambient d => H p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ×Ambient d => F.interiorSupportedIsotopy hr H hfix p.1 p.2) :=
  SmoothChartSupportedMotion.contDiff_ambientDiffeomorph_family F.interiorChart
    (isCompact_closedBall _ _) (F.closedBall_subset_interiorChart_source hr)
    F.contDiffOn_interiorChart F.contDiffOn_interiorChart_symm H hfix hH

/-- The inverse family is also jointly smooth, with no inverse-family premise. -/
theorem contDiff_interiorSupportedIsotopy_symm {r : ℝ} (hr : r<1)
    (H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
    (hfix : ∀ u x, x∉closedBall (0 : Ambient d) r → H u x=x)
    (hH : ContDiff ℝ ∞ (fun p : ℝ×Ambient d => H p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ×Ambient d => (F.interiorSupportedIsotopy hr H hfix p.1).symm p.2) :=
  SmoothDiffeomorphFamilyInverse.contDiff_inverse_family _
    (F.contDiff_interiorSupportedIsotopy hr H hfix hH)

/-- Identity at an initial time is preserved by the actual conjugation. -/
theorem interiorSupportedIsotopy_zero {r : ℝ} (hr : r<1)
    (H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
    (hfix : ∀ u x, x∉closedBall (0 : Ambient d) r → H u x=x)
    (hzero : ∀ x, H 0 x=x) (y : Ambient d) :
    F.interiorSupportedIsotopy hr H hfix 0 y=y := by
  by_cases hy : y∈interior F.image
  · rw [←F.ambientMap_image_ball] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    change F.interiorSupportedMotion hr (H 0) (hfix 0) (F.ambientMap x)=_
    rw [F.interiorSupportedMotion_apply hr (H 0) (hfix 0) hx,hzero]
  · exact F.interiorSupportedMotion_fixed_outside_interior hr (H 0) (hfix 0) hy

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffAt_ambientMap_interior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_ambientMap_interior_derivative_equiv,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientMap_isLocalHomeomorphOn_interior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientMap_isOpenMap_interior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interiorChart,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interiorChart_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interiorChart_source,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interiorChart_target,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffOn_interiorChart,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffOn_interiorChart_symm,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.closedBall_subset_interiorChart_source,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interiorSupportedMotion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interiorSupportedMotion_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interiorSupportedMotion_symm_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interiorSupportedMotion_fixed,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interiorSupportedMotion_fixed_outside_interior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interiorSupportedMotion_preserves_interior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interiorCoordinateMotion_closedBall_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interiorSupportedMotion_preserves_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interiorSupportedMotion_apply_disk,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_interiorMotionSupport,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interiorMotionSupport_subset_interior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interiorSupportedIsotopy,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_interiorSupportedIsotopy,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_interiorSupportedIsotopy_symm,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interiorSupportedIsotopy_zero] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
