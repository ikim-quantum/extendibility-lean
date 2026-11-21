import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import ExtendibilityPaper.Geometry.SmoothDiskSimilarity
import ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse

/-! A jointly smooth confined regular isotopy of the entire material
annulus. Its slices are restrictions of actual ambient diffeomorphisms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter Function
open scoped Manifold ContDiff unitInterval
namespace ExtendibilityPaper.SectionNine.RoundShellStraightening
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem affine_ball (c : Ambient d) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    (fun x : Ambient d => c + r • x) '' closedBall 0 a = closedBall c (r*a) := by
  rw [← Set.image_image (fun x : Ambient d => c + x) (fun x : Ambient d => r • x),
    Metric.smul_image_closedBall hr.ne',smul_zero,Real.norm_of_nonneg hr.le]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa [mem_closedBall,dist_eq_norm] using hx
  · intro hy
    exact ⟨y-c,by simpa [mem_closedBall,dist_eq_norm] using hy,by abel_nf⟩

omit [NeZero d] in
/-- Confinement of a simultaneous normalization. The first stage shrinks the
disk in its terminal round coordinates. The second stage fixes the preimage
of the round center by a translation, so the whole shrunken disk stays
inside the original disk uniformly in time. -/
theorem confine_nested_motion {S T : Set (Ambient d)} (J : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
    (hJ : ContDiff ℝ ∞ (fun p : ℝ × Ambient d => J p.1 p.2)) (h₀ : ∀ x, J 0 x=x)
    (h₁ : J 1 '' S=closedBall 0 1) (h₂ : J 1 '' T=closedBall 0 (1/2)) :
    ∃ (H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d) (c : Ambient d) (r : ℝ), 0 < r ∧
      ContDiff ℝ ∞ (fun p : ℝ × Ambient d => H p.1 p.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ t, H t '' S ⊆ S) ∧
      H 1 '' S=closedBall c r ∧ H 1 '' T=closedBall c (r/2) := by
  let D := J 1
  let c : Ambient d := D.symm 0
  have hc : D c=0 := D.apply_symm_apply _
  have hmem (x : Ambient d) : x ∈ S ↔ D x ∈ closedBall 0 1 := by
    rw [←h₁]; exact D.injective.mem_set_image.symm
  have hcint : c ∈ interior S := by
    have him : D '' interior S = ball 0 1 := by
      change D.toHomeomorph '' interior S = _
      rw [D.toHomeomorph.image_interior S]
      change interior (J 1 '' S) = _
      rw [h₁,interior_closedBall _ one_ne_zero]
    apply D.injective.mem_set_image.mp
    change D c ∈ D '' interior S
    rw [him,hc]; exact mem_ball_self zero_lt_one
  let B (t : ℝ) (z : Ambient d) := c - J t c + J t (D.symm z)
  have hB : ContDiff ℝ ∞ (Function.uncurry B) :=
    (contDiff_const.sub (hJ.comp (contDiff_fst.prodMk contDiff_const))).add
      (hJ.comp (contDiff_fst.prodMk (D.symm.contDiff.comp contDiff_snd)))
  have hB₀ (t : ℝ) : B t 0 = c := sub_add_cancel _ _
  have hBi : Continuous (fun z : I × Ambient d => B z.1 z.2) :=
    hB.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hbase : (univ : Set I) ×ˢ ({0} : Set (Ambient d)) ⊆
      (fun z : I × Ambient d => B z.1 z.2) ⁻¹' interior S := by
    rintro ⟨t,z⟩ ⟨_,hz⟩
    obtain rfl : z=0 := hz
    change B t 0 ∈ interior S
    rwa [hB₀]
  obtain ⟨U,V,_,hV,hU,hV₀,hUV⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (isOpen_interior.preimage hBi) hbase
  obtain ⟨a,ha,hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hV₀ (mem_singleton _)))
  let r := min (a/2) 1
  have hr : 0 < r := lt_min (half_pos ha) zero_lt_one
  have hr1 : r ≤ 1 := min_le_right _ _
  have hra : r < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  let k (t : ℝ) := 1 - Real.smoothTransition (2*t)*(1-r)
  let τ (t : ℝ) := Real.smoothTransition (2*t-1)
  have hk (t : ℝ) : 0 < k t := hr.trans_le (by
    have hh := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one (2*t)) (sub_nonneg.mpr hr1)
    dsimp [k]; linarith)
  have hk1 (t : ℝ) : k t ≤ 1 := sub_le_self _ (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr hr1))
  have hkS : ContDiff ℝ ∞ k := contDiff_const.sub
    ((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
  have hτS : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  let L (t : ℝ) := ambientSimilarity (0 : Ambient d) (k t) (hk t) (LinearIsometryEquiv.refl ℝ _)
  let A (t : ℝ) := ambientSimilarity (c-J (τ t) c) 1 zero_lt_one (LinearIsometryEquiv.refl ℝ _)
  let H (t : ℝ) := (((D.trans (L t)).trans D.symm).trans (J (τ t))).trans (A t)
  have he (t : ℝ) (x : Ambient d) : H t x = B (τ t) (k t • D x) := by
    change c-J (τ t) c + (1:ℝ) • J (τ t) (D.symm (0+k t • D x)) = _
    rw [one_smul,zero_add]
  have hτ₀ : τ 0=0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hτ₁ : τ 1=1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hk₀ : k 0=1 := by simp [k]
  have hk₁ : k 1=r := by
    dsimp [k]; rw [Real.smoothTransition.one_of_one_le (by norm_num),one_mul]; ring
  have he₁ (x : Ambient d) : H 1 x = c+r • D x := by
    rw [he,hτ₁,hk₁]
    change c-D c+D (D.symm _) = _
    rw [hc,sub_zero,D.apply_symm_apply]
  refine ⟨H,c,r,hr,?_,?_,?_,?_,?_⟩
  · simp only [he]
    exact hB.comp (f := fun z : ℝ × Ambient d => (τ z.1,k z.1 • D z.2))
      ((hτS.comp contDiff_fst).prodMk ((hkS.comp contDiff_fst).smul (D.contDiff.comp contDiff_snd)))
  · intro x
    rw [he,hτ₀,hk₀,one_smul]
    simp [B,h₀,D.symm_apply_apply]
  · rintro t _ ⟨x,hx,rfl⟩
    rw [he]
    have hxD := mem_closedBall_zero_iff.mp ((hmem x).mp hx)
    by_cases ht : 2*t ≤ 1
    · have hτ : τ t=0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)
      rw [hτ]
      change c-J 0 c+J 0 (D.symm _) ∈ S
      simp only [h₀,sub_self,zero_add]
      apply (hmem _).mpr
      rw [D.apply_symm_apply,mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (hk t).le]
      exact (mul_le_of_le_one_right (hk t).le hxD).trans (hk1 _)
    · have hkt : k t=r := by
        dsimp [k]; rw [Real.smoothTransition.one_of_one_le (le_of_not_ge ht),one_mul]; ring
      rw [hkt]
      let s : I := ⟨τ t,Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
      apply interior_subset (hUV (a := (s,r • D x)) ⟨hU (mem_univ s),hball ?_⟩)
      rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hr.le]
      exact (mul_le_of_le_one_right hr.le hxD).trans_lt hra
  · rw [show (H 1 : Ambient d → Ambient d) = (fun z => c+r • D z) from funext he₁,
      ←image_image (fun z : Ambient d => c + r • z) D,show D '' S = closedBall 0 1 from h₁,affine_ball _ hr,mul_one]
  · rw [show (H 1 : Ambient d → Ambient d) = (fun z => c+r • D z) from funext he₁,
      ←image_image (fun z : Ambient d => c + r • z) D,show D '' T = closedBall 0 (1/2) from h₂,affine_ball _ hr]
    congr 1; ring

end ExtendibilityPaper.SectionNine.RoundShellStraightening
