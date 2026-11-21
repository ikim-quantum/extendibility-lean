import ExtendibilityPaper.SectionNine.MergingCutEndPasting
import ExtendibilityPaper.SectionNine.MergingCompactLevelFamily

/-! The rounded indentation of each original inner filling is still a
smoothly embedded disk. The continuation starts at the exact physical
filling with its original cap face. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open Set Filter Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
variable {b c ρ : ℝ} (H : TubeData F i ν s b c) (j : Bool) (hρ : 0<ρ)
local notation "U" => seamTop F outN outTube b
local notation "V" => seamWall F outN outTube (F.boundaryMap '' rim i j) b
local notation "W" => cutEndWindow F i ν hs tube j b
local notation "Φ" => endFillingLevel F i ν hs tube H j hρ
local notation "faceF" => faceFunction F i j (b/2) ρ (half_pos H.hb) hρ
local notation "I₀" => faceBody F i j (b/2) ρ (half_pos H.hb) hρ

include H in
theorem endFilling_zero {χ : Ambient d → ℝ} (mask : EndSelector F i ν hs tube (b:=b) j χ)
    (small : ρ≤b/2/16384) : {x | Φ χ 0 x≤0}=I₀ := by
  ext x
  change faceF x-b/2+χ x*((cutEndShear (c*b) (b/16) 0 (cutWallCoordinates F i ν hs tube j b x)).1-(faceF x-b/2))≤0 ↔ faceF x≤b/2
  rw [cutEndShear_zero]
  change faceF x-b/2+χ x*(U x-(faceF x-b/2))≤0 ↔ faceF x≤b/2
  by_cases hit : x∈W
  · have wd := endWindow_data F i ν hs tube H j hρ hit small
    let a := faceF x-b/2
    let k := χ x
    have mix : a+k*(U x-a)=(1-k)*a+k*U x := by ring
    have hb := H.hb
    by_cases narrow : |U x|≤b/32
    · rw [wd.2.2.2 narrow,sub_self,mul_zero,add_zero,←wd.2.2.2 narrow]; exact sub_nonpos
    obtain ⟨err₁,err₂⟩ := abs_le.mp wd.2.2.1
    obtain ⟨k₀,k₁⟩ := mask.bound x
    have kpos : 0≤k := k₀
    have kup : 0≤1-k := by dsimp [k]; linarith
    change a+k*(U x-a)≤0 ↔ _
    rw [mix]
    rcases lt_or_gt_of_ne (show U x≠0 from fun h => narrow (by rw [h,abs_zero]; positivity)) with neg|pos
    · have lo : U x< -(b/32) := by rw [abs_of_neg neg] at narrow; linarith
      have a0 : a≤0 := by dsimp [a]; linarith
      exact iff_of_true (add_nonpos (mul_nonpos_of_nonneg_of_nonpos kup a0)
        (mul_nonpos_of_nonneg_of_nonpos kpos neg.le)) (by dsimp [a] at a0; linarith)
    · have up : b/32<U x := by rw [abs_of_pos pos] at narrow; linarith
      have a0 : 0<a := by dsimp [a]; linarith
      have strict : 0<(1-k)*a+k*U x := by
        by_cases hk : k=0
        · simpa [hk] using a0
        · exact add_pos_of_nonneg_of_pos (mul_nonneg kup a0.le) (mul_pos (lt_of_le_of_ne kpos (Ne.symm hk)) pos)
      exact iff_of_false (not_le.mpr strict) (by dsimp [a] at a0; linarith)
  · rw [(mask.outside x hit).self_of_nhds]; simp

include H in
theorem endFilling_subset {χ : Ambient d → ℝ} (mask : EndSelector F i ν hs tube (b:=b) j χ)
    (small : ρ≤b/2/16384) (hc : c≤1/128) {t : ℝ} (ht : 0≤t) :
    {x | Φ χ t x≤0} ⊆ I₀ := by
  rw [←endFilling_zero F i ν hs tube H j hρ mask small]
  intro x hit
  have hb := H.hb
  have bs := mul_le_mul_of_nonneg_right hc hb.le
  have disp := (cutEndIndent_mem (mul_pos H.hc0 hb) (by linarith : 2*(c*b)≤b/16) (U x+V x)).1
  let a := faceF x-b/2
  let h := cutEndIndent (c*b) (b/16) (U x+V x)
  change a+χ x*(U x+t*h-a)≤0 at hit
  change a+χ x*(U x+0*h-a)≤0
  linarith [mul_nonneg (mask.bound x).1 (mul_nonneg ht disp)]

include H in
theorem endFilling_diffeomorph {χ : Ambient d → ℝ} (mask : EndSelector F i ν hs tube (b:=b) j χ)
    (small : ρ≤b/2/16384) (hc : c≤1/128) (initial : IsCompact I₀) :
    ∃ D : Ambient d ≃ₘ[ℝ] Ambient d, D '' I₀={x | Φ χ 1 x≤0} := by
  have zero := endFilling_zero F i ν hs tube H j hρ mask small
  have sf := endFillingLevel_smooth F i ν hs tube H j hρ mask small hc
  rw [←zero]
  exact sublevel_family_diffeomorph (f:=Φ χ) sf (zero.symm ▸ initial)
    (fun t ht => zero.symm ▸ endFilling_subset F i ν hs tube H j hρ mask small hc ht.1)
    (fun t ht x => endFillingLevel_regular F i ν hs tube H j hρ mask small hc ht (x:=x))

include H in
/-- Starting with the inner disk of the physical construction, there is
a smaller smooth disk whose inner-facing boundary follows the end shear. -/
theorem exists_rounded_end_filling (small : ρ≤b/2/16384) (hc : c≤1/128)
    (I : SmoothDiskEmbedding d) (init : I.image=I₀) :
    ∃ χ, EndSelector F i ν hs tube (b:=b) j χ ∧ ∃ D : SmoothDiskEmbedding d,
      D.image={x | Φ χ 1 x≤0} ∧ D.image⊆I.image ∧
      interior D.image={x | Φ χ 1 x<0} := by
  obtain ⟨_,χ,mask⟩ := exists_endSelector F i ν hs tube H j
  have ci : IsCompact I₀ := init ▸ I.isCompact_image
  obtain ⟨Ψ,img⟩ := endFilling_diffeomorph F i ν hs tube H j hρ mask small hc ci
  have image : (I.postcompose Ψ).image={x | Φ χ 1 x≤0} :=
    (I.postcompose_image Ψ).trans ((congrArg (fun S : Set (Ambient d) => Ψ '' S) init).trans img)
  have sub : {x | Φ χ 1 x≤0}⊆I₀ := endFilling_subset F i ν hs tube H j hρ mask small hc (t:=1) (by norm_num)
  have sf := endFillingLevel_smooth F i ν hs tube H j hρ mask small hc
  have cont : Continuous (Φ χ 1) := Continuous.comp (g:=Function.uncurry (Φ χ)) (f:=fun x : Ambient d => ((1:ℝ),x)) sf.continuous (continuous_const.prodMk continuous_id)
  have inside := SmoothLevel.interior_closedSublevel cont (fun x => endFillingLevel_regular F i ν hs tube H j hρ mask
    small hc (t:=1) ⟨by norm_num,le_rfl⟩ (x:=x))
  exact ⟨χ,mask,I.postcompose Ψ,image,image.symm ▸ init.symm ▸ sub,(congrArg interior image).trans inside⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_rounded_end_filling
