import ExtendibilityPaper.SectionNine.FilledDiskExteriorAmbient
import ExtendibilityPaper.Geometry.SmoothRoundIsotopyCenter
import ExtendibilityPaper.Geometry.SmoothRoundifiableRelativePath
import ExtendibilityPaper.Geometry.SmoothChartSupportedMotion

/-! Smooth ambient normalization of two nested filled disks. A radial chart
from Euclidean space onto the open unit ball lets us move the inner disk
while fixing the entire outer sphere. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.RoundShellStraightening
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

private abbrev unitChart : OpenPartialHomeomorph (Ambient d) (Ambient d) := .univUnitBall

private def liftedDisk (F : SmoothDiskEmbedding d) (hf : F.image ⊆ ball 0 1) :
    SmoothDiskEmbedding d := by
  let e := unitChart (d:=d)
  have hm (x : RoundBall.Source d) : F.map x ∈ e.target := hf ⟨x,rfl⟩
  have hs : ContMDiff (𝓡∂ d) (𝓡 d) ∞ (e.symm ∘ F.map) :=
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn.comp_contMDiff F.map.contMDiff hm
  refine ⟨⟨e.symm ∘ F.map,hs⟩,fun x y h => F.injective (e.symm.injOn (hm x) (hm y) h),?_⟩
  intro x
  have heq : e ∘ (e.symm ∘ F.map) = F.map := funext (fun y => e.right_inv (hm y))
  have hi := F.differential_injective x
  rw [← heq,mfderiv_comp x ((OpenPartialHomeomorph.contDiff_univUnitBall : ContDiff ℝ ∞ e).contMDiff.mdifferentiableAt
    (by simp)) (hs.mdifferentiableAt (by simp))] at hi
  exact fun v w h => hi (congrArg (mfderiv (𝓡 d) (𝓡 d) e (e.symm (F.map x))) h)

omit [NeZero d] in
private theorem unitChart_half_ball :
    (unitChart (d:=d)) '' closedBall 0 (Real.sqrt 3)⁻¹ = closedBall 0 (1/2) := by
  let e := unitChart (d:=d)
  have hsq : (Real.sqrt 3)^2=(3:ℝ) := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := by positivity
  have hmem (x : Ambient d) : e x ∈ closedBall 0 (1/2) ↔ x ∈ closedBall 0 (Real.sqrt 3)⁻¹ := by
    rw [mem_closedBall_zero_iff,mem_closedBall_zero_iff]
    change ‖(Real.sqrt (1+‖x‖^2))⁻¹ • x‖ ≤ 1/2 ↔ _
    have hx : 0 < Real.sqrt (1+‖x‖^2) := by positivity
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hx.le),inv_mul_le_iff₀ hx]
    rw [←sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ Real.sqrt (1+‖x‖^2)*(1/2)),
      ←sq_le_sq₀ (norm_nonneg _) (inv_nonneg.mpr hpos.le),mul_pow,Real.sq_sqrt (by positivity),
      inv_pow,hsq]
    constructor <;> intro h <;> nlinarith
  apply Subset.antisymm
  · exact fun _ ⟨x,hx,he⟩ => he ▸ (hmem x).mpr hx
  · intro y hy
    have hy₁ : y ∈ e.target := closedBall_subset_ball (by norm_num : (1/2:ℝ)<1) hy
    exact ⟨e.symm y,(hmem _).mp (by rwa [e.right_inv hy₁]),e.right_inv hy₁⟩

/-- Smooth ambient isotopy of a hole inside the open unit ball. Every point
outside the ball stays fixed, and the terminal hole is the concentric
half-radius ball. -/
theorem exists_unitBall_hole_motion (F : SmoothDiskEmbedding d) (hf : F.image ⊆ ball 0 1) :
    ∃ H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d,
      ContDiff ℝ ∞ (fun p : ℝ × Ambient d => H p.1 p.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ t x, x ∉ ball 0 1 → H t x=x) ∧
      H 1 '' F.image = closedBall 0 (1/2) := by
  let e := unitChart (d:=d)
  let G := liftedDisk F hf
  have hG : G.image=e.symm '' F.image := Set.range_comp e.symm F.map
  have hEG : e '' G.image = F.image := by
    rw [hG,image_image]
    exact Set.image_congr (fun y hy => e.right_inv (hf hy)) |>.trans (image_id _)
  obtain ⟨B,_,_,J,hJ,_,hJ₀,hfix,hend,_⟩ :=
    ((FilledDiskExterior.roundifiable G).change_center 0).exists_prescribed_radius
      (by positivity : 0 < (Real.sqrt 3)⁻¹)
  let K := closedBall (0:Ambient d) B
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKU : K ⊆ e.source := subset_univ _
  let A (t : ℝ) := J (Real.smoothTransition t)
  have hA (t : ℝ) (x : Ambient d) (hx : x ∉ K) : A t x = x :=
    hfix _ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩ x
      (fun h => hx (ball_subset_closedBall h))
  have he : ContDiffOn ℝ ∞ e e.source := OpenPartialHomeomorph.contDiff_univUnitBall.contDiffOn
  have hei : ContDiffOn ℝ ∞ e.symm e.target := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm
  let H (t : ℝ) := SmoothChartSupportedMotion.ambientDiffeomorph e (A t) hK hKU (hA t) he hei
  have hH := SmoothChartSupportedMotion.contDiff_ambientDiffeomorph_family e hK hKU he hei A hA
    (hJ.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
  refine ⟨H,hH,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ e.target
    · rw [← e.right_inv hx]
      change (SmoothChartSupportedMotion.ambientDiffeomorph e (A 0) hK hKU (hA 0) he hei) (e (e.symm x)) = _
      rw [SmoothChartSupportedMotion.ambientDiffeomorph_apply _ _ _ _ _ _ _ (e.map_target hx)]
      change e (J (Real.smoothTransition 0) (e.symm x)) = e (e.symm x)
      simp [hJ₀]
    · apply SmoothChartSupportedMotion.ambientDiffeomorph_fixed
      exact fun ⟨v,hv,heq⟩ => hx (heq ▸ e.map_source (hKU hv))
  · intro t x hx
    apply SmoothChartSupportedMotion.ambientDiffeomorph_fixed
    exact fun ⟨v,hv,heq⟩ => hx (heq ▸ e.map_source (hKU hv))
  · rw [←hEG,image_image,←unitChart_half_ball,←hend,image_image]
    apply image_congr
    intro x _
    change H 1 (e x) = e (J 1 x)
    have h := SmoothChartSupportedMotion.ambientDiffeomorph_apply e (A 1) hK hKU (hA 1) he hei
      (x:=x) (mem_univ _)
    simpa only [H,A,Real.smoothTransition.one_of_one_le (le_refl (1:ℝ))] using h

/-- Both round endpoints are reached by the same jointly smooth ambient
family. It therefore transports every material marking of the annulus. -/
theorem exists_nested_disk_motion (F G : SmoothDiskEmbedding d)
    (hGF : G.image ⊆ interior F.image) :
    ∃ H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d,
      ContDiff ℝ ∞ (fun p : ℝ × Ambient d => H p.1 p.2) ∧ (∀ x, H 0 x=x) ∧
      H 1 '' F.image = closedBall 0 1 ∧ H 1 '' G.image = closedBall 0 (1/2) := by
  obtain ⟨_,_,_,J,hJ,_,hJ₀,_,hF,hO⟩ :=
    ((FilledDiskExterior.roundifiable F).change_center 0).exists_prescribed_radius zero_lt_one
  let Q := G.postcompose (J 1)
  have hQ : Q.image ⊆ ball 0 1 := by
    rw [show Q.image = _ from G.postcompose_image (J 1),←hO]
    exact image_mono hGF
  obtain ⟨K,hK,hK₀,hfix,hG⟩ := exists_unitBall_hole_motion Q hQ
  let H (t : ℝ) := (J t).trans (K t)
  refine ⟨H,hK.comp (contDiff_fst.prodMk hJ),fun x => (congrArg (K 0) (hJ₀ x)).trans (hK₀ x),?_,?_⟩
  · change (fun x => K 1 (J 1 x)) '' F.image = _
    rw [←image_image (K 1) (J 1),hF]
    exact SmoothDiffeomorphMovingHoledBallImages.image_closedBall K 1 0 1 (hfix 1)
  · change (fun x => K 1 (J 1 x)) '' G.image = _
    rw [←image_image (K 1) (J 1),←G.postcompose_image]
    exact hG

end ExtendibilityPaper.SectionNine.RoundShellStraightening
