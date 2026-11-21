import ExtendibilityPaper.Geometry.DiskVerticalCompression
import ExtendibilityPaper.Geometry.SmoothDiskAmbientDiffeomorph
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Transport a smooth filling across a two-sided product collar. Compact
support in the actual product chart permits a global smooth ambient motion.
Only the image of the incoming disk boundary is prescribed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter Function
open scoped ContDiff Manifold NNReal
namespace ExtendibilityPaper.SectionNine.RoundShellStraightening
open Geometry

private theorem interval_shift {V : Set ℝ} (hV : IsOpen V) (hI : Icc (0:ℝ) 1 ⊆ V) :
    ∃ (h : ℝ ≃ₘ[ℝ] ℝ) (K : Set ℝ), IsCompact K ∧ K ⊆ V ∧ h 0 = 1 ∧
      ∀ x ∉ K, h x = x := by
  have hball : closedBall (1/2 : ℝ) (1/2) = Icc 0 1 := by rw [Real.closedBall_eq_Icc]; norm_num
  obtain ⟨δ,hδ,hδV⟩ := (isCompact_closedBall (1/2:ℝ) (1/2)).exists_cthickening_subset_open hV
    (hball ▸ hI)
  rw [cthickening_closedBall hδ.le (by norm_num)] at hδV
  let K := closedBall (1/2:ℝ) (δ+1/2)
  let χ : ContDiffBump (1/2:ℝ) := ⟨1/2,δ+1/2,by norm_num,by linarith⟩
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport χ.hasCompactSupport
    (χ.contDiff : ContDiff ℝ ∞ χ) (by simp)
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(L:ℝ)+1)
  have hn₀ : 0 < (n:ℝ) := by linarith [L.coe_nonneg]
  let s := (n:ℝ)⁻¹
  have hs : 0 < s := inv_pos.mpr hn₀
  let g (x : ℝ) := x+s*χ x
  have hg : ContDiff ℝ ∞ g := contDiff_id.add (contDiff_const.mul χ.contDiff)
  have hLip : LipschitzWith (1/2) (fun x => g x-x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [g,add_sub_cancel_left,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hs]
    change s*|χ x-χ y| ≤ (1/2:ℝ)*|x-y|
    have hcoeff : s*(L:ℝ) ≤ 1/2 := (inv_mul_le_iff₀ hn₀).mpr (by linarith)
    calc
      s*|χ x-χ y| ≤ s*((L:ℝ)*|x-y|) := mul_le_mul_of_nonneg_left (hL.dist_le_mul x y) hs.le
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
  let D := perturbationDiffeomorph g (by norm_num : (1/2:ℝ≥0)<1) hLip hg
  have step (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : D x = x+s := by
    change x+s*χ x=x+s
    rw [χ.one_of_mem_closedBall (hball.symm ▸ hx),mul_one]
  have steps (j : ℕ) (hj : j ≤ n) : (D^[j]) 0 = j*s := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih (Nat.le_of_succ_le hj),step,Nat.cast_succ]
      · ring
      · constructor
        · positivity
        · change (j:ℝ)*(n:ℝ)⁻¹ ≤ 1
          rw [← div_eq_mul_inv,div_le_one hn₀]
          exact_mod_cast Nat.le_of_succ_le hj
  refine ⟨DiskVerticalCompression.repeatFamily (fun _ => D) n 0,K,isCompact_closedBall _ _,
    hδV,?_,?_⟩
  · rw [DiskVerticalCompression.repeatFamily_apply,steps n le_rfl]
    exact mul_inv_cancel₀ hn₀.ne'
  · intro x hx
    rw [DiskVerticalCompression.repeatFamily_apply]
    apply Function.iterate_fixed
    change x+s*χ x=x
    rw [χ.zero_of_le_dist (le_of_not_ge (fun hxK => hx hxK)),mul_zero,add_zero]

variable {d : ℕ} [NeZero d]
private abbrev Cylinder (d : ℕ) := RoundBall.Boundary d × ℝ
private abbrev cylinderModel (d : ℕ) := (𝓡 (d-1)).prod 𝓘(ℝ,ℝ)

private def liftMotion (e : OpenPartialHomeomorph (Cylinder d) (Ambient d))
    (h : Cylinder d → Cylinder d) (y : Ambient d) : Ambient d := by
  classical
  exact if y ∈ e.target then e (h (e.symm y)) else y

omit [NeZero d] in
private theorem lift_mem (e : OpenPartialHomeomorph (Cylinder d) (Ambient d)) (h : Cylinder d → Cylinder d)
    {y : Ambient d} (hy : y ∈ e.target) : liftMotion e h y = e (h (e.symm y)) := ite_eq_left hy

omit [NeZero d] in
private theorem lift_fixed (e : OpenPartialHomeomorph (Cylinder d) (Ambient d))
    (h : Cylinder d → Cylinder d) {K : Set (Cylinder d)}
    (hfix : ∀ x ∉ K, h x = x) {y : Ambient d} (hy : y ∉ e '' K) :
    liftMotion e h y = y := by
  by_cases hyt : y ∈ e.target
  · rw [lift_mem e h hyt,hfix _ (fun hz => hy ⟨_,hz,e.right_inv hyt⟩),e.right_inv hyt]
  · exact ite_eq_right hyt

private theorem smooth_lift (e : OpenPartialHomeomorph (Cylinder d) (Ambient d))
    (he : ContMDiffOn (cylinderModel d) (𝓡 d) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 d) (cylinderModel d) ∞ e.symm e.target)
    (h : Cylinder d → Cylinder d) (hs : ContMDiff (cylinderModel d) (cylinderModel d) ∞ h)
    {K : Set (Cylinder d)} (hK : IsCompact K) (hKU : K ⊆ e.source)
    (hm : MapsTo h e.source e.source) (hfix : ∀ x ∉ K, h x=x) :
    ContMDiff (𝓡 d) (𝓡 d) ∞ (liftMotion e h) := by
  intro y
  by_cases hy : y ∈ e.target
  · have hx := hm (e.map_target hy)
    have h₁ := (he _ hx).contMDiffAt (e.open_source.mem_nhds hx)
    have h₂ := (hei _ hy).contMDiffAt (e.open_target.mem_nhds hy)
    apply (h₁.comp y (hs.contMDiffAt.comp y h₂)).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact lift_mem e h hz
  · have hyK : y ∉ e '' K := fun ⟨x,hx,heq⟩ => hy (heq ▸ e.map_source (hKU hx))
    have hclosed := (hK.image_of_continuousOn (e.continuousOn.mono hKU)).isClosed
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [hclosed.isOpen_compl.mem_nhds hyK] with z hz
    exact lift_fixed e h hfix hz

omit [NeZero d] in
private theorem lift_inverse (e : OpenPartialHomeomorph (Cylinder d) (Ambient d))
    (f g : Cylinder d → Cylinder d) (h : LeftInverse g f) (hf : MapsTo f e.source e.source) :
    LeftInverse (liftMotion e g) (liftMotion e f) := by
  intro y
  by_cases hy : y ∈ e.target
  · have hx := hf (e.map_target hy)
    rw [lift_mem e f hy,lift_mem e g (e.map_source hx),e.left_inv hx,h,e.right_inv hy]
  · have h₁ : liftMotion e f y = y := ite_eq_right hy
    rw [h₁]; exact ite_eq_right hy

/-- A compactly supported ambient diffeomorphism carries each marked point
of the incoming slice to the corresponding point of the outgoing slice. -/
theorem exists_product_collar_transfer (e : OpenPartialHomeomorph (RoundBall.Boundary d × ℝ) (Ambient d))
    (he : ContMDiffOn ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡 d) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 d) ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) ∞ e.symm e.target)
    (hI : univ ×ˢ Icc (0:ℝ) 1 ⊆ e.source) :
    ∃ (D : Ambient d ≃ₘ[ℝ] Ambient d) (K : Set (Ambient d)), IsCompact K ∧ K ⊆ e.target ∧
      (∀ y ∉ K, D y = y) ∧ ∀ n, D (e (n,0)) = e (n,1) := by
  obtain ⟨B,V,_,hV,hB,hIV,hprod⟩ := generalized_tube_lemma isCompact_univ isCompact_Icc
    e.open_source hI
  obtain ⟨s,L,hL,hLV,hs,hfix⟩ := interval_shift hV hIV
  let h := (Diffeomorph.refl (𝓡 (d-1)) (RoundBall.Boundary d) ∞).prodCongr s
  let K := (univ : Set (RoundBall.Boundary d)) ×ˢ L
  have hK : IsCompact K := isCompact_univ.prod hL
  have hKU : K ⊆ e.source := fun x hx => hprod ⟨hB hx.1,hLV hx.2⟩
  have fixed (x : Cylinder d) (hx : x ∉ K) : h x=x :=
    Prod.ext rfl (hfix _ (fun hz => hx ⟨mem_univ _,hz⟩))
  have fixedi (x : Cylinder d) (hx : x ∉ K) : h.symm x=x := by
    apply h.injective
    exact (h.apply_symm_apply x).trans (fixed x hx).symm
  have preserve (f : Cylinder d → Cylinder d) (hi : Injective f)
      (hf : ∀ x ∉ K, f x=x) : MapsTo f e.source e.source := by
    intro x hx
    by_contra hn
    exact hn ((hi (hf (f x) (fun hz => hn (hKU hz)))).symm ▸ hx)
  have hm := preserve h h.injective fixed
  have hmi := preserve h.symm h.symm.injective fixedi
  let D : Ambient d ≃ₘ[ℝ] Ambient d := {
    toFun := liftMotion e h
    invFun := liftMotion e h.symm
    left_inv := lift_inverse e h h.symm h.symm_apply_apply hm
    right_inv := lift_inverse e h.symm h h.apply_symm_apply hmi
    contMDiff_toFun := smooth_lift e he hei h h.contMDiff hK hKU hm fixed
    contMDiff_invFun := smooth_lift e he hei h.symm h.symm.contMDiff hK hKU hmi fixedi }
  refine ⟨D,e '' K,hK.image_of_continuousOn (e.continuousOn.mono hKU),
    fun _ ⟨x,hx,heq⟩ => heq ▸ e.map_source (hKU hx),fun _ hy => lift_fixed e h fixed hy,?_⟩
  intro n
  have hx : (n,0) ∈ e.source := hI ⟨mem_univ _,by simp⟩
  change liftMotion e h (e (n,0)) = _
  rw [lift_mem e h (e.map_source hx),e.left_inv hx]
  change e (n,s 0) = _
  rw [hs]

/-- Transport a filled disk across an adjoining smooth two-sided annulus.
The disk and the inner face need only have the same boundary image. -/
theorem exists_filling_across_product_collar
    (e : OpenPartialHomeomorph (RoundBall.Boundary d × ℝ) (Ambient d))
    (he : ContMDiffOn ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡 d) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 d) ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) ∞ e.symm e.target)
    (hI : univ ×ˢ Icc (0:ℝ) 1 ⊆ e.source) (F : SmoothDiskEmbedding d)
    (hinner : range F.boundaryMap = range (fun n => e (n,0))) :
    ∃ G : SmoothDiskEmbedding d, range G.boundaryMap = range (fun n => e (n,1)) := by
  obtain ⟨D,_,_,_,_,hD⟩ := exists_product_collar_transfer e he hei hI
  refine ⟨F.postcompose D,?_⟩
  change range (D ∘ F.boundaryMap) = _
  rw [Set.range_comp,hinner,← Set.range_comp]
  exact congrArg Set.range (funext hD)

end ExtendibilityPaper.SectionNine.RoundShellStraightening

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.RoundShellStraightening.exists_product_collar_transfer,
      ``ExtendibilityPaper.SectionNine.RoundShellStraightening.exists_filling_across_product_collar] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
