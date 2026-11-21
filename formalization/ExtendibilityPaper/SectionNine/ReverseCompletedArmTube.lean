import ExtendibilityPaper.Geometry.SmoothDiskAmbientNormalChart
import ExtendibilityPaper.Geometry.SmoothedRoundedLensDiskDiffeomorph
import ExtendibilityPaper.Geometry.SmoothDiskAmbientDiffeomorph

/-! # A rounded normal tube over a stereographic cap is a smoothly embedded disk

The hole of a completed arm in Theorem 9.13 is built here as a set. In the
signed normal coordinates of a tame smooth disk, take the standard rounded
cylinder over the stereographic disk of radius `ρ` about a pole, with normal
half-height `ℓ*b`. Its two flat faces lie on the two parallel hypersurfaces
at signed depth `±ℓ*b`, and its side turns smoothly into them. The set is the
image of the closed unit ball under one smooth injective immersion, so it is
the image of a smooth disk embedding. No smooth ball is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Metric Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseCompletedArm
open ExtendibilityPaper.Geometry RoundBall

section Chart
variable {d : ℕ} [NeZero d]

/-- The image of a smooth disk under an open chart that is smooth in both
directions is again a smooth disk. -/
theorem exists_disk_chart_image (e : OpenPartialHomeomorph (Ambient d) (Ambient d))
    (smooth : ContDiffOn ℝ ∞ e e.source) (inverse : ContDiffOn ℝ ∞ e.symm e.target)
    (F₀ : SmoothDiskEmbedding d) (inside : F₀.image ⊆ e.source) :
    ∃ L : SmoothDiskEmbedding d, L.image = e '' F₀.image := by
  have hm (x : RoundBall.Source d) : F₀.map x ∈ e.source := inside ⟨x,rfl⟩
  have hs := smooth.contMDiffOn.comp_contMDiff F₀.map.contMDiff hm
  let L : SmoothDiskEmbedding d := {
    map := ⟨e ∘ F₀.map,hs⟩
    injective := fun x y h => F₀.injective (e.injOn (hm x) (hm y) h)
    differential_injective := by
      intro x
      have eq : e.symm ∘ (e ∘ F₀.map) = F₀.map := funext (fun y => e.left_inv (hm y))
      have hi := F₀.differential_injective x
      have der := (inverse.contDiffAt (e.open_target.mem_nhds (e.map_source (hm x)))).contMDiffAt
      rw [←eq,mfderiv_comp x (der.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))] at hi
      exact fun v w h => hi (congrArg (mfderiv (𝓡 d) (𝓡 d) e.symm _) h) }
  exact ⟨L,range_comp e F₀.map⟩

end Chart

section Cylinder

/-- Inside its transition window the smooth absolute value stays below the
window size. -/
theorem smoothAbs_le_of_abs_le {η x : ℝ} (hη : 0 < η) (hx : |x| ≤ η) : smoothAbs η x ≤ η := by
  have hc := smoothAbs_convexOn hη
  have h1 := smoothAbs_eq_abs hη (x := η) (by rw [abs_of_pos hη])
  have h2 := smoothAbs_eq_abs hη (x := -η) (by rw [abs_neg, abs_of_pos hη])
  rw [abs_of_pos hη] at h1
  rw [abs_neg, abs_of_pos hη] at h2
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have ha : 0 ≤ (η - x)/(2*η) := div_nonneg (by linarith) (by linarith)
  have hb : 0 ≤ (η + x)/(2*η) := div_nonneg (by linarith) (by linarith)
  have hab : (η - x)/(2*η) + (η + x)/(2*η) = 1 := by field_simp; ring
  have h := hc.2 (mem_univ (-η)) (mem_univ η) ha hb hab
  simp only [smul_eq_mul] at h
  have hx' : (η - x)/(2*η) * (-η) + (η + x)/(2*η) * η = x := by field_simp; ring
  rw [hx', h1, h2] at h
  have hsum : (η - x)/(2*η) * η + (η + x)/(2*η) * η = η := by field_simp; ring
  linarith

/-- A sufficient condition for the smooth maximum to be nonpositive. -/
theorem smoothMaximum_nonpos {η a b : ℝ} (hη : 0 < η) (ha : a ≤ 0) (hb : b ≤ 0)
    (hab : a + b + η ≤ 0) : smoothMaximum η a b ≤ 0 := by
  by_cases h : η ≤ |a-b|
  · rw [smoothMaximum_eq_max hη h]
    exact max_le ha hb
  · have hs := smoothAbs_le_of_abs_le hη (not_le.mp h).le
    unfold smoothMaximum
    linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rounding of the standard cylinder is confined to the corner. The
whole column over the disk of squared radius `1-η` belongs to it. -/
theorem mem_standardRoundedCylinder_of_flat {η b : ℝ} (hη : 0 < η) (hb : 4*η ≤ b)
    {p : WithLp 2 (E × ℝ)} (hz : ‖p.fst‖^2 ≤ 1 - η) (hy : |p.snd| ≤ b) :
    p ∈ standardRoundedCylinder η b := by
  change smoothMaximum η (‖p.fst‖^2-1) (smoothMaximum η (0-b-p.snd) (p.snd-0-b)) ≤ 0
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  have hin : smoothMaximum η (0-b-p.snd) (p.snd-0-b) ≤ 0 :=
    smoothMaximum_nonpos hη (by linarith) (by linarith) (by linarith)
  exact smoothMaximum_nonpos hη (by linarith) hin (by linarith)

/-- The standard rounded cylinder lies in the closed unit cylinder. -/
theorem standardRoundedCylinder_bounds {η b : ℝ} (hη : 0 < η) {p : WithLp 2 (E × ℝ)}
    (hp : p ∈ standardRoundedCylinder η b) : ‖p.fst‖ ≤ 1 ∧ |p.snd| ≤ b := by
  obtain ⟨q,⟨hq1,hq2⟩,rfl⟩ := standardRoundedCylinder_subset_cylinder hη b hp
  exact ⟨mem_closedBall_zero_iff.mp hq1,abs_le.mpr hq2⟩

end Cylinder

section Tube
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖ = 1)

local notation "W" => WithLp 2 (normalHyperplane n × ℝ)

/-- The rounded normal tube over the stereographic disk of radius `ρ`, with
normal half-height `ℓ*b`. -/
def roundedTube (η b ρ ℓ : ℝ) : Set (Ambient d) :=
  (fun w : W => F.stereographicNormalMap normal n hn (ρ • w.fst, ℓ * w.snd)) ''
    standardRoundedCylinder η b

/-- The orthogonal frame of a unit vector, read in the Euclidean product. -/
def frameSplit : Ambient d ≃L[ℝ] W :=
  (normalFrame n hn).symm.trans (WithLp.prodContinuousLinearEquiv 2 ℝ (normalHyperplane n) ℝ).symm

theorem frameSplit_symm_apply (w : W) :
    (frameSplit n hn).symm w = (w.fst : Ambient d) + w.snd • n := rfl

theorem norm_frameSplit_symm (w : W) : ‖(frameSplit n hn).symm w‖ = ‖w‖ := by
  have hz : ⟪(w.fst : Ambient d), n⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.fst.property
  have h1 : ‖(w.fst : Ambient d) + w.snd • n‖^2 = ‖w‖^2 := by
    rw [norm_add_sq_real, inner_smul_right, hz, norm_smul, hn, WithLp.prod_norm_sq_eq_of_L2]
    simp
  rw [frameSplit_symm_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

theorem frameSplit_image_closedBall :
    frameSplit n hn '' closedBall (0 : Ambient d) 1 = closedBall (0 : W) 1 := by
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    have h := norm_frameSplit_symm n hn (frameSplit n hn x)
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    rwa [← h]
  · intro hw
    refine ⟨(frameSplit n hn).symm w,?_,(frameSplit n hn).apply_symm_apply w⟩
    rw [mem_closedBall_zero_iff] at hw ⊢
    rwa [norm_frameSplit_symm]

/-- Independent rescaling of the horizontal and normal coordinates. -/
def frameScale {ρ ℓ : ℝ} (hρ : ρ ≠ 0) (hℓ : ℓ ≠ 0) :
    (normalHyperplane n × ℝ) ≃L[ℝ] (normalHyperplane n × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ρ • ContinuousLinearMap.fst ℝ (normalHyperplane n) ℝ).prod
      (ℓ • ContinuousLinearMap.snd ℝ (normalHyperplane n) ℝ))
    ((ρ⁻¹ • ContinuousLinearMap.fst ℝ (normalHyperplane n) ℝ).prod
      (ℓ⁻¹ • ContinuousLinearMap.snd ℝ (normalHyperplane n) ℝ))
    (fun p => by
      apply Prod.ext
      · simp [smul_smul, inv_mul_cancel₀ hρ]
      · change ℓ⁻¹ * (ℓ * p.2) = p.2
        rw [← mul_assoc, inv_mul_cancel₀ hℓ, one_mul])
    (fun p => by
      apply Prod.ext
      · simp [smul_smul, mul_inv_cancel₀ hρ]
      · change ℓ * (ℓ⁻¹ * p.2) = p.2
        rw [← mul_assoc, mul_inv_cancel₀ hℓ, one_mul])

@[simp] theorem frameScale_apply {ρ ℓ : ℝ} (hρ : ρ ≠ 0) (hℓ : ℓ ≠ 0)
    (p : normalHyperplane n × ℝ) : frameScale n hρ hℓ p = (ρ • p.1, ℓ * p.2) := rfl

variable {R : ℝ} (hc : F.toImmersedRegion.CurvatureBound normal R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

include hc hTube in
/-- The rounded normal tube is the image of a smooth disk embedding. -/
theorem exists_roundedTube_disk {η b ρ ℓ : ℝ} (hη : 0 < η) (hηsmall : η ≤ 1/8) (hb : 4*η ≤ b)
    (hρ : 0 < ρ) (hℓ : 0 < ℓ) (hR : ℓ*b < R) :
    ∃ G : SmoothDiskEmbedding d, G.image = roundedTube F normal n hn η b ρ ℓ := by
  let D := standardRoundedCylinderDiffeomorph (E := normalHyperplane n) hη hηsmall hb
  let M : W ≃L[ℝ] Ambient d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (normalHyperplane n) ℝ).trans
      ((frameScale n hρ.ne' hℓ.ne').trans (normalFrame n hn))
  let Ψ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞ :=
    (frameSplit n hn).toDiffeomorph.trans (D.trans M.toDiffeomorph)
  let G₀ := (SmoothDiskEmbedding.round (0 : Ambient d) 1 one_pos).postcompose Ψ
  have hG₀ : G₀.image = M '' standardRoundedCylinder η b := by
    rw [SmoothDiskEmbedding.postcompose_image, SmoothDiskEmbedding.round_image]
    change (M ∘ (D ∘ frameSplit n hn)) '' closedBall 0 1 = _
    rw [image_comp, image_comp, frameSplit_image_closedBall,
      standardRoundedCylinderDiffeomorph_image_closedBall]
  let e := F.ambientNormalChart normal n hn hc hTube
  have hM (w : W) : (normalFrame n hn).symm (M w) = (ρ • w.fst, ℓ * w.snd) :=
    (normalFrame n hn).symm_apply_apply _
  have inside : G₀.image ⊆ e.source := by
    rw [hG₀, SmoothDiskEmbedding.ambientNormalChart_source]
    rintro _ ⟨w,hw,rfl⟩
    change |((normalFrame n hn).symm (M w)).2| < R
    rw [hM, abs_mul, abs_of_pos hℓ]
    exact (mul_le_mul_of_nonneg_left (standardRoundedCylinder_bounds hη hw).2 hℓ.le).trans_lt hR
  obtain ⟨G,hG⟩ := exists_disk_chart_image e
    (F.contDiff_ambientNormalChart normal n hn hc hTube).contDiffOn
    (F.contDiffOn_ambientNormalChart_symm normal n hn hc hTube) G₀ inside
  refine ⟨G,?_⟩
  rw [hG, hG₀, image_image]
  apply image_congr
  intro w _
  change F.stereographicNormalMap normal n hn ((normalFrame n hn).symm (M w)) = _
  rw [hM]

/-- The rounded tube lies in the closed normal tube over the closed
stereographic disk. -/
theorem roundedTube_subset {η b ρ ℓ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hℓ : 0 < ℓ) :
    roundedTube F normal n hn η b ρ ℓ ⊆ F.stereographicNormalMap normal n hn ''
      (closedBall 0 ρ ×ˢ Icc (-(ℓ*b)) (ℓ*b)) := by
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨h1,h2⟩ := standardRoundedCylinder_bounds hη hw
  refine ⟨(ρ • w.fst, ℓ * w.snd),⟨?_,?_⟩,rfl⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    simpa using mul_le_mul_of_nonneg_left h1 hρ.le
  · apply abs_le.mp
    rw [abs_mul, abs_of_pos hℓ]
    exact mul_le_mul_of_nonneg_left h2 hℓ.le

/-- The rounded tube contains the whole closed normal tube over the smaller
stereographic disk of squared radius `ρ^2*(1-η)`. Its faces there are the
two parallel hypersurfaces. -/
theorem subset_roundedTube {η b ρ ℓ : ℝ} (hη : 0 < η) (hb : 4*η ≤ b) (hρ : 0 < ρ) (hℓ : 0 < ℓ) :
    F.stereographicNormalMap normal n hn ''
      ({v | ‖v‖^2 ≤ ρ^2*(1-η)} ×ˢ Icc (-(ℓ*b)) (ℓ*b)) ⊆ roundedTube F normal n hn η b ρ ℓ := by
  rintro _ ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
  refine ⟨WithLp.toLp 2 (ρ⁻¹ • v, ℓ⁻¹ * t),?_,?_⟩
  · apply mem_standardRoundedCylinder_of_flat hη hb
    · change ‖ρ⁻¹ • v‖^2 ≤ 1 - η
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow]
      have hv' : ‖v‖^2 ≤ ρ^2*(1-η) := hv
      rw [inv_mul_le_iff₀ (by positivity)]
      exact hv'
    · change |ℓ⁻¹ * t| ≤ b
      rw [abs_mul, abs_of_pos (inv_pos.mpr hℓ), inv_mul_le_iff₀ hℓ]
      exact abs_le.mpr ht
  · change F.stereographicNormalMap normal n hn (ρ • (ρ⁻¹ • v), ℓ * (ℓ⁻¹ * t)) = _
    rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, ← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul]

end Tube

end ExtendibilityPaper.SectionNine.ReverseCompletedArm

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.exists_disk_chart_image,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.mem_standardRoundedCylinder_of_flat,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.exists_roundedTube_disk,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.roundedTube_subset,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.subset_roundedTube] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
