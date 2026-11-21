import ExtendibilityPaper.SectionNine.MergingWholeTrenchDiskClose
import ExtendibilityPaper.SectionNine.MergingWholeTrenchDiskSoft
import ExtendibilityPaper.SectionNine.MergingWholeTrenchDiskLevel
import ExtendibilityPaper.Geometry.SmoothDiskSmoothOuterMotion
import ExtendibilityPaper.Geometry.SmoothDiskAmbientDiffeomorph

/-!
# The rounded tube body is a smooth disk

The trench centers are slid from height `b/2` to height `b`. Every slid body
has a global defining function with compact regular zero level. For nearby
center heights the next level is a normal graph over the current one, by
compactness of the level and the explicit dependence of the slid functions on
the center height; the regular-level step isotopy then carries one slid body
onto the next. Composing along the interval gives an ambient diffeomorphism
from the original rounded tube body onto the parallel ball, which is the
image of the smooth outer disk of the sphere.

Every step fixes all points at distance at least `3b/4` from both rims, so the
resulting disk parametrization agrees there with the smooth outer disk.
No isotopy is assumed. Only the convex tube body is treated.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function Filter
open scoped InnerProductSpace ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

/-- The region at distance at least `3b/4` from both rims. -/
def farFromRims (b : ℝ) : Set (Ambient d) :=
  {z | ∀ j, 3*b/4 ≤ infDist z (F.boundaryMap '' rim i j)}

variable {b c : ℝ} (H : TubeData F i ν s b c)
include H

/-- Each slid body is carried onto every slid body with nearby center height
by an ambient diffeomorphism fixing the region far from both rims. -/
theorem slideBody_local_step (hb8 : b ≤ s/8) {h : ℝ} (hh : h ∈ Icc (b/2) b) :
    ∃ δ > 0, ∀ h' ∈ Icc (b/2) b, |h' - h| < δ →
      ∃ Ψ : Ambient d ≃ₘ[ℝ] Ambient d,
        Ψ '' slideBody F i ν hs tube b c h = slideBody F i ν hs tube b c h' ∧
        ∀ z ∈ farFromRims F i b, Ψ z = z := by
  have hb := H.hb
  have hc0 := H.hc0
  have hbh := hh.1
  have hhb := hh.2
  have hhs : 2*h ≤ s/4 := by linarith
  have hrange : (range F.boundaryMap).Nonempty :=
    (physical_rim_nonempty F i H.dim false).mono (image_subset_range _ _)
  have hfr := frontier_slideBody F i ν hs tube H hbh hhs
  have hfrc := isCompact_frontier_slideBody F i ν hs tube H hbh hhs
  obtain ⟨G,hGs,hGle,hGzero,hGgerm⟩ := exists_global_defining isOpen_thickening
    (contDiffOn_slideWhole F i ν hs tube H hbh) (isClosed_slideBody F i ν hs tube H hbh hhs) hfrc
    (fun x hx => mem_slideBody_iff_of_tube F i ν hs tube H hx) hfr
  have hsublevel : {x | G x ≤ 0} = slideBody F i ν hs tube b c h := Set.ext fun x => hGle x
  have hsubc : IsCompact {x | G x ≤ 0} :=
    hsublevel ▸ isCompact_slideBody F i ν hs tube H hbh hhs
  have hzeroΦ : ∀ x, G x = 0 → x ∈ thickening s (range F.boundaryMap) ∧
      slideWhole F i ν hs tube b c h x = 0 := by
    intro x hx
    have hxf := (hGzero x).mp hx
    rw [hfr] at hxf
    exact hxf
  have hreg : ∀ x, G x = 0 → 0 < ‖fderiv ℝ G x‖ := by
    intro x hx
    have hgerm : G =ᶠ[𝓝 x] slideWhole F i ν hs tube b c h :=
      hGgerm.filter_mono (nhds_le_nhdsSet ((hGzero x).mp hx))
    rw [hgerm.fderiv_eq]
    exact lt_of_lt_of_le (by norm_num)
      (slideWhole_gradient F i ν hs tube H hbh hhs (hzeroΦ x hx).1 (hzeroΦ x hx).2)
  obtain ⟨U,hUopen,hUsub,hUeq⟩ := mem_nhdsSet_iff_exists.mp hGgerm
  have hfrΩ : frontier (slideBody F i ν hs tube b c h) ⊆ thickening s (range F.boundaryMap) :=
    fun x hx => by rw [hfr] at hx; exact hx.1
  obtain ⟨ε₀,hε₀,hεsub⟩ := hfrc.exists_cthickening_subset_open (hUopen.inter isOpen_thickening)
    (subset_inter hUsub hfrΩ)
  obtain ⟨r,m,hr,hrε,hm,hdata⟩ := LevelStep.exists_data hGs hsubc hreg
    (lt_min hε₀ (by positivity : (0:ℝ) < b/8))
  have hrb : r ≤ b/8 := hrε.trans (min_le_right _ _)
  have htubept : ∀ x, G x = 0 → ∀ t, |t| < r →
      x + t • SmoothLevel.normal G x ∈ U ∩ thickening s (range F.boundaryMap) := by
    intro x hx t ht
    apply hεsub
    apply mem_cthickening_of_dist_le _ x _ _ ((hGzero x).mp hx)
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,SmoothLevel.norm_normal G (hreg x hx),mul_one,
      Real.norm_eq_abs]
    exact ht.le.trans (hrε.trans (min_le_left _ _))
  have hCΩ : cthickening (3*b/4) (range F.boundaryMap) ⊆ thickening s (range F.boundaryMap) :=
    cthickening_subset_thickening' hs (by linarith [H.hbs]) _
  have hμ : ∃ μ > 0, ∀ z ∈ cthickening (3*b/4) (range F.boundaryMap),
      z ∉ thickening r (frontier (slideBody F i ν hs tube b c h)) →
      μ ≤ |slideWhole F i ν hs tube b c h z| := by
    have hCc : IsCompact (cthickening (3*b/4) (range F.boundaryMap) \
        thickening r (frontier (slideBody F i ν hs tube b c h))) :=
      F.isCompact_boundary.cthickening.diff isOpen_thickening
    rcases (cthickening (3*b/4) (range F.boundaryMap) \
        thickening r (frontier (slideBody F i ν hs tube b c h))).eq_empty_or_nonempty with he | hne
    · refine ⟨1,one_pos,fun z hz hzn => ?_⟩
      have : z ∈ cthickening (3*b/4) (range F.boundaryMap) \
          thickening r (frontier (slideBody F i ν hs tube b c h)) := ⟨hz,hzn⟩
      rw [he] at this
      exact absurd this (notMem_empty z)
    · have hcont : ContinuousOn (fun z => |slideWhole F i ν hs tube b c h z|)
          (cthickening (3*b/4) (range F.boundaryMap) \
            thickening r (frontier (slideBody F i ν hs tube b c h))) :=
        ((contDiffOn_slideWhole F i ν hs tube H hbh).continuousOn.mono
          (sdiff_subset.trans hCΩ)).abs
      obtain ⟨z₀,hz₀,hmin⟩ := hCc.exists_isMinOn hne hcont
      refine ⟨|slideWhole F i ν hs tube b c h z₀|,?_,fun z hz hzn => hmin ⟨hz,hzn⟩⟩
      apply abs_pos.mpr
      intro hzero
      apply hz₀.2
      apply self_subset_thickening hr
      rw [hfr]
      exact ⟨hCΩ hz₀.1,hzero⟩
  obtain ⟨μ,hμpos,hμ⟩ := hμ
  set Λ := (2*s + 2*b)/b + 72/(c*b) + 1 with hΛ
  have hΛpos : 0 < Λ := by positivity
  have hΛ₁ : (2*s + 2*b)/b ≤ Λ := by
    have : 0 ≤ 72/(c*b) := by positivity
    linarith
  have hΛ₂ : 72/(c*b) ≤ Λ := by
    have : 0 ≤ (2*s + 2*b)/b := by positivity
    linarith
  refine ⟨min m μ/(2*Λ),by positivity,?_⟩
  intro h' hh' hclose
  have hbh' := hh'.1
  have hh'b := hh'.2
  have hδ : |h' - h| * Λ < min m μ := by
    have h2 := (lt_div_iff₀ (by positivity : (0:ℝ) < 2*Λ)).mp hclose
    nlinarith [abs_nonneg (h' - h)]
  have hval : ∀ z ∈ thickening s (range F.boundaryMap),
      |slideWhole F i ν hs tube b c h' z - slideWhole F i ν hs tube b c h z| ≤ |h' - h| * Λ := by
    intro z hz
    refine (abs_slideWhole_sub_le F i ν hs tube H h h' z).trans ?_
    have hn : |F.signedNormalHeight outN outTube z| < s := by
      rw [F.abs_signedNormalHeight outN outTube hz]
      exact (mem_thickening_iff_infDist_lt hrange).mp hz
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hΛ₁) (abs_nonneg _)
    rw [div_le_div_iff_of_pos_right hb,abs_of_pos (by linarith : 0 < h),
      abs_of_pos (by linarith : 0 < h')]
    linarith
  have hgrad : ∀ z, ‖fderiv ℝ (slideWhole F i ν hs tube b c h') z -
      fderiv ℝ (slideWhole F i ν hs tube b c h) z‖ ≤ |h' - h| * Λ := fun z =>
    (norm_fderiv_slideWhole_sub_le F i ν hs tube H hbh hhb hbh' hh'b hb8 z).trans
      (mul_le_mul_of_nonneg_left hΛ₂ (abs_nonneg _))
  have D : LevelStep.Data G (slideWhole F i ν hs tube b c h') r (r/4) := by
    apply hdata
    intro x hx t ht
    obtain ⟨hzU,hzΩ⟩ := htubept x hx t ht
    have hGz : G (x + t • SmoothLevel.normal G x) =
        slideWhole F i ν hs tube b c h (x + t • SmoothLevel.normal G x) := hUeq hzU
    have hGgermz : G =ᶠ[𝓝 (x + t • SmoothLevel.normal G x)] slideWhole F i ν hs tube b c h := by
      filter_upwards [hUopen.mem_nhds hzU] with y hy
      exact hUeq hy
    refine ⟨((contDiffOn_slideWhole F i ν hs tube H hbh') _ hzΩ).contDiffAt
      (isOpen_thickening.mem_nhds hzΩ),?_,?_⟩
    · rw [hGz]
      exact (hval _ hzΩ).trans (hδ.le.trans (min_le_left _ _))
    · rw [hGgermz.fderiv_eq]
      exact (hgrad _).trans (hδ.le.trans (min_le_left _ _))
  have hfarRim (z : Ambient d) (hz : z ∉ cthickening (3*b/4) (range F.boundaryMap)) (j : Bool) :
      5*b/8 ≤ infDist z (F.boundaryMap '' rim i j) := by
    have hnot : ¬ infDist z (range F.boundaryMap) ≤ 3*b/4 := fun hle =>
      hz ((ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hrange) (by positivity)).mpr hle)
    have hsub := infDist_le_infDist_of_subset (x := z)
      (image_subset_range F.boundaryMap (rim i j)) (physical_rim_nonempty F i H.dim j)
    linarith
  refine ⟨LevelStep.isotopy D 1,?_,?_⟩
  · rw [← hsublevel]
    apply LevelStep.isotopy_one_image D
    · intro x hx t ht
      exact mem_slideBody_iff_of_tube F i ν hs tube H (htubept x hx t ht).2
    · intro z hz
      rw [hGle z]
      have hz' : z ∉ thickening r (frontier (slideBody F i ν hs tube b c h)) := by
        intro hzt
        apply hz
        have hset : {x | G x = 0} = frontier (slideBody F i ν hs tube b c h) :=
          Set.ext fun x => hGzero x
        rw [hset]
        exact hzt
      by_cases hzC : z ∈ cthickening (3*b/4) (range F.boundaryMap)
      · have hzΩ := hCΩ hzC
        rw [mem_slideBody_iff_of_tube F i ν hs tube H hzΩ,
          mem_slideBody_iff_of_tube F i ν hs tube H hzΩ]
        have hlow := hμ z hzC hz'
        have hlt : |slideWhole F i ν hs tube b c h' z - slideWhole F i ν hs tube b c h z| < μ :=
          lt_of_le_of_lt (hval z hzΩ) (hδ.trans_le (min_le_right _ _))
        obtain ⟨hl,hu⟩ := abs_lt.mp hlt
        rcases le_or_gt (slideWhole F i ν hs tube b c h z) 0 with hneg | hpos
        · rw [abs_of_nonpos hneg] at hlow
          exact ⟨fun _ => hneg,fun _ => by linarith⟩
        · rw [abs_of_pos hpos] at hlow
          exact ⟨fun hle => by linarith,fun hle => by linarith⟩
      · have hfar := hfarRim z hzC
        rw [mem_slideBody_iff_of_far F i ν hs tube H hbh' hfar,
          mem_slideBody_iff_of_far F i ν hs tube H hbh hfar]
  · intro z hz
    apply LevelStep.isotopy_one_fixed D
    intro x hx hdist
    have hfar : ∀ j, 5*b/8 ≤ infDist x (F.boundaryMap '' rim i j) := fun j => by
      have h₁ := infDist_le_infDist_add_dist (s := F.boundaryMap '' rim i j) (x := z) (y := x)
      linarith [hz j]
    rw [slideWhole_eq_top F i ν hs tube H hbh' hfar,
      ← slideWhole_eq_top F i ν hs tube H hbh hfar]
    exact (hzeroΦ x hx).2

omit H in
/-- **The rounded tube body is a smooth disk.** For a sphere tame at `s` in
dimension at least two, trench scale `0 < b ≤ s/8`, rounding width
`0 < c ≤ 1/32`, caps separated by `s` and rims with reach `s`, there is an
ambient diffeomorphism carrying the rounded tube body onto the parallel ball
and fixing every point at distance at least `3b/4` from both rims. Hence the
body is the image of a smooth embedded disk, whose parametrization agrees
with the smooth outer disk of the sphere wherever that lands far from both rims. -/
theorem roundedTubeBody_smooth_disk (hd : 2 ≤ d)
    (curv : F.toImmersedRegion.CurvatureBound ν s) (hb : 0 < b) (hb8 : b ≤ s/8)
    (hc0 : 0 < c) (hc1 : c ≤ 1/32)
    (hsep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s ≤ dist p q)
    (hΓ : ∀ j, HasReach (F.boundaryMap '' rim i j) s) :
    ∃ Ψ : Ambient d ≃ₘ[ℝ] Ambient d,
      Ψ '' roundedTubeBody F i ν hs tube b c = cthickening (b/2) F.image ∧
      (∀ z ∈ farFromRims F i b, Ψ z = z) ∧
      ∃ D : SmoothDiskEmbedding d, D.image = roundedTubeBody F i ν hs tube b c ∧
        ∀ x, (F.smoothOuterDisk ν hs tube (b/2)
            (by rw [abs_of_pos (by positivity)]; linarith) curv).map x ∈ farFromRims F i b →
          D.map x = (F.smoothOuterDisk ν hs tube (b/2)
            (by rw [abs_of_pos (by positivity)]; linarith) curv).map x := by
  have H : TubeData F i ν s b c := ⟨hd,curv,hb,by linarith,hc0,hc1,hsep,hΓ⟩
  obtain ⟨Ψ,hΨ,hfix⟩ := exists_diffeomorph_of_local_steps
    (𝒯 := fun h => slideBody F i ν hs tube b c h) (farFromRims F i b) (by linarith : b/2 ≤ b)
    (fun h hh => slideBody_local_step F i ν hs tube H hb8 hh)
  simp only [slideBody_half,slideBody_full F i ν hs tube hd hb hc0 hc1] at hΨ
  refine ⟨Ψ,hΨ,hfix,(F.smoothOuterDisk ν hs tube (b/2)
    (by rw [abs_of_pos (by positivity)]; linarith) curv).postcompose Ψ.symm,?_,?_⟩
  · rw [SmoothDiskEmbedding.postcompose_image,
      F.smoothOuterDisk_image ν hs tube (b/2) _ curv (by positivity),← hΨ,Ψ.symm_image_image]
  · intro x hx
    rw [SmoothDiskEmbedding.postcompose_map]
    exact Ψ.injective ((Ψ.apply_symm_apply _).trans (hfix _ hx).symm)

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.slideBody_local_step,
      ``ExtendibilityPaper.SectionNine.StandardMerging.roundedTubeBody_smooth_disk] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
