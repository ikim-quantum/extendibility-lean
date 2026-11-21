import ExtendibilityPaper.SectionNine.ReverseArmHeightWall
import ExtendibilityPaper.SectionNine.MergingSmoothRimDistanceLevel

/-! # The tilted equator is a regular level of the lens function and the height wall

Near a point of the marked equator the defining function of the rounded
lens is the side function of the base, so its derivative in the vertical
direction vanishes there, while the derivative of the height wall in that
direction is one. The equator is therefore the common zero set of two `C∞`
functions on the whole ambient space with jointly surjective differentials.
With the reach of the equator this makes the squared distance to the
equator `C∞` on the open tube of that radius. Inside the slab this squared
distance minus `c^2` is the wall function of the metric hole. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option quotPrecheck false
open Set Function Metric Topology Filter
open scoped Manifold ContDiff InnerProductSpace NNReal
namespace ExtendibilityPaper.SectionNine.ReverseArmHeightWall
open ExtendibilityPaper.Geometry SmoothedRoundedLens ReverseCompletedArm
  ReverseUniformCompletedArm

variable (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (η b : ℝ)
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)
variable (hη : 0 < η) (hηsmall : η ≤ 1/8) (hb : 4*η ≤ b)

local notation "W" => WithLp 2 (Ambient d × ℝ)
local notation "F₀" => diskEmbedding d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
local notation "Φ" => euclideanFunction d ρ hρ f g hf hg η b
local notation "Ψ" => smoothedRoundedLensFunction d ρ hρ f g hf hg η b
local notation "side" => smoothedLensSide d ρ hρ f hf
local notation "lo" => smoothedSheetHeight d ρ f hf
local notation "up" => smoothedSheetHeight d ρ g hg
local notation "mid" => smoothedEquatorHeight d ρ f g hf hg
local notation "hw" => heightWall d ρ f g hf hg
local notation "A" => ((ambientEquiv d).symm.toContinuousLinearEquiv : Ambient (d+1) →L[ℝ] W)
local notation "j" => Fin.last d

include hfg horder hη hb in
/-- Near a point of the graph of `mid` over the base boundary the lens
function is the side function of the base. -/
theorem lensFunction_eventuallyEq_side {P : W} (hside : side P.fst = 0)
    (hmid : P.snd = mid P.fst) : Ψ =ᶠ[𝓝 P] fun Q : W => side (baseL d Q) := by
  have hlo := (smoothedSheetHeight_spec d hρ f hf).1.continuous
  have hup := (smoothedSheetHeight_spec d hρ g hg).1.continuous
  have hsm := (smoothMaximum_contDiff η).continuous
  have hsd := (smoothedLensSide_contDiff d ρ hρ f hf).continuous
  have hB := (baseL d).continuous
  have hH := (heightL d).continuous
  have hc : Continuous fun Q : W => side (baseL d Q) -
      smoothMaximum η (lo (baseL d Q) - b - heightL d Q) (heightL d Q - up (baseL d Q) - b) :=
    (hsd.comp hB).sub (hsm.comp ((((hlo.comp hB).sub continuous_const).sub hH).prodMk
      ((hH.sub (hup.comp hB)).sub continuous_const)))
  have hle := smoothedSheetHeight_le ρ hf hg hfg horder P.fst
  have hmid' : P.snd = (lo P.fst + up P.fst)/2 := by
    rw [hmid]
    unfold smoothedEquatorHeight
    rw [smul_eq_mul]
    ring
  have hP : η < side (baseL d P) -
      smoothMaximum η (lo (baseL d P) - b - heightL d P) (heightL d P - up (baseL d P) - b) := by
    change η < side P.fst - smoothMaximum η (lo P.fst - b - P.snd) (P.snd - up P.fst - b)
    have h1 := smoothMaximum_le_max_add hη (lo P.fst - b - P.snd) (P.snd - up P.fst - b)
    have h2 : max (lo P.fst - b - P.snd) (P.snd - up P.fst - b) ≤ -b :=
      max_le (by rw [hmid']; linarith) (by rw [hmid']; linarith)
    rw [hside]
    linarith
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hP] with Q hQ
  have hQ' : η < side Q.fst - smoothMaximum η (lo Q.fst - b - Q.snd) (Q.snd - up Q.fst - b) := hQ
  change smoothMaximum η (side Q.fst)
    (smoothMaximum η (lo Q.fst - b - Q.snd) (Q.snd - up Q.fst - b)) = side Q.fst
  exact smoothMaximum_eq_left hη hQ'.le

include hfg horder hη hηsmall hb in
/-- At a point of the equator the derivative of the lens function in the
vertical direction vanishes. -/
theorem euclideanFunction_fderiv_vertical {y : Ambient (d+1)} (hy : y ∈ (F₀).equator j) :
    fderiv ℝ Φ y (vertical d) = 0 := by
  rw [diskEmbedding_equator] at hy
  obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := hy
  set z := smoothedSheetBase d ρ f x with hz
  set P : W := WithLp.toLp 2 (z,mid z) with hP
  have hside : side P.fst = 0 := (smoothedLensSide_zero_iff d ρ hρ f hf z).mpr ⟨x,hx,rfl⟩
  have hev := lensFunction_eventuallyEq_side d ρ hρ f g hf hg η b hfg horder hη hb (P := P)
    hside rfl
  have hAy : (ambientEquiv d).symm (ambientEquiv d P) = P :=
    LinearIsometryEquiv.symm_apply_apply _ _
  have hten : Tendsto (fun v : Ambient (d+1) => (ambientEquiv d).symm v) (𝓝 (ambientEquiv d P))
      (𝓝 P) := by
    have h := ((ambientEquiv d).symm.continuous.continuousAt (x := ambientEquiv d P)).tendsto
    rwa [hAy] at h
  have hΦ : Φ =ᶠ[𝓝 (ambientEquiv d P)]
      fun v : Ambient (d+1) => side (((baseL d).comp A) v) := hev.comp_tendsto hten
  change fderiv ℝ Φ (ambientEquiv d P) (vertical d) = 0
  rw [hΦ.fderiv_eq]
  have hd := ((smoothedLensSide_contDiff d ρ hρ f hf).differentiable (by simp)
    (((baseL d).comp A) (ambientEquiv d P))).hasFDerivAt
  have hcomp : HasFDerivAt (fun v : Ambient (d+1) => side (((baseL d).comp A) v))
      ((fderiv ℝ side (((baseL d).comp A) (ambientEquiv d P))).comp ((baseL d).comp A))
      (ambientEquiv d P) := hd.comp (ambientEquiv d P) ((baseL d).comp A).hasFDerivAt
  rw [hcomp.fderiv]
  change fderiv ℝ side _ (baseL d ((ambientEquiv d).symm
    (ambientEquiv d (WithLp.toLp 2 ((0:Ambient d),(1:ℝ)))))) = 0
  rw [LinearIsometryEquiv.symm_apply_apply]
  change fderiv ℝ side _ (0:Ambient d) = 0
  rw [map_zero]

include hfg horder hη hηsmall hb in
/-- At every point of the equator the differentials of the lens function
and of the height wall are jointly surjective. -/
theorem equator_defining_surjective {y : Ambient (d+1)} (hy : y ∈ (F₀).equator j) :
    Surjective fun w : Ambient (d+1) => (fderiv ℝ Φ y w,fderiv ℝ hw y w) := by
  have hyb : y ∈ range (F₀).boundaryMap := ((F₀).equator_subset_upperPatch j hy).elim
    fun x hx => ⟨x,hx.2⟩
  rw [diskEmbedding_boundary_range] at hyb
  have hpos := euclideanFunction_level_positive d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
    ⟨y,hyb⟩
  obtain ⟨w₀,hw₀⟩ : ∃ w₀, fderiv ℝ Φ y w₀ ≠ 0 := by
    by_contra hcon
    have hall : ∀ w, fderiv ℝ Φ y w = 0 := fun w => by
      by_contra h
      exact hcon ⟨w,h⟩
    have hzero : fderiv ℝ Φ y = 0 := ContinuousLinearMap.ext hall
    change 0 < ‖fderiv ℝ Φ y‖ at hpos
    rw [hzero, norm_zero] at hpos
    exact lt_irrefl _ hpos
  have hv1 := euclideanFunction_fderiv_vertical d ρ hρ f g hf hg η b hfg horder hη hηsmall hb hy
  have hv2 := heightWall_fderiv_vertical d hρ f g hf hg y
  rintro ⟨α,β⟩
  refine ⟨(α / fderiv ℝ Φ y w₀) • w₀ +
    (β - α / fderiv ℝ Φ y w₀ * fderiv ℝ hw y w₀) • vertical d,?_⟩
  refine Prod.ext ?_ ?_
  · change fderiv ℝ Φ y ((α / fderiv ℝ Φ y w₀) • w₀ +
      (β - α / fderiv ℝ Φ y w₀ * fderiv ℝ hw y w₀) • vertical d) = α
    rw [map_add, map_smul, map_smul, hv1, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      div_mul_cancel₀ α hw₀]
  · change fderiv ℝ hw y ((α / fderiv ℝ Φ y w₀) • w₀ +
      (β - α / fderiv ℝ Φ y w₀ * fderiv ℝ hw y w₀) • vertical d) = β
    rw [map_add, map_smul, map_smul, hv2, smul_eq_mul, smul_eq_mul, mul_one]
    ring

include hfg horder hη hηsmall hb in
/-- The squared distance to the marked equator of the replacement disk is
`C∞` on the open tube of the reach radius, including on the equator. -/
theorem contDiffOn_equator_infDist_sq (hρ1 : ρ ≤ 1) :
    ContDiffOn ℝ ∞ (fun z : Ambient (d+1) => infDist z ((F₀).equator j) ^ 2)
      (thickening (ρ/(36*(mollifierSecondDerivativeConstant d:ℝ)+32)) ((F₀).equator j)) := by
  have hR : 0 < ρ/(36*(mollifierSecondDerivativeConstant d:ℝ)+32) := by
    have hM := (mollifierSecondDerivativeConstant d).coe_nonneg
    positivity
  apply StandardMerging.RegularPair.contDiffOn_infDist_sq ((F₀).isCompact_equator j) hR
    (diskEmbedding_equator_hasReach d ρ hρ f g hf hg η b hfg horder hη hηsmall hb hρ1)
    isOpen_univ (euclideanFunction_contDiff d ρ hρ f g hf hg η b).contDiffOn
    (heightWall_contDiff d hρ f g hf hg).contDiffOn (subset_univ _)
  · intro y hy
    have hyb : y ∈ range (F₀).boundaryMap := ((F₀).equator_subset_upperPatch j hy).elim
      fun x hx => ⟨x,hx.2⟩
    constructor
    · rw [diskEmbedding_boundary_range] at hyb
      exact hyb
    · rw [equator_eq_heightWall] at hy
      exact hy.2
  · intro y _ h1 h2
    rw [equator_eq_heightWall, diskEmbedding_boundary_range]
    exact ⟨h1,h2⟩
  · intro y hy
    exact equator_defining_surjective d ρ hρ f g hf hg η b hfg horder hη hηsmall hb hy

section Similarity
variable {k : ℕ} (c : Ambient k) (s : ℝ) (hs : 0 < s) (L : Ambient k ≃ₗᵢ[ℝ] Ambient k)

include hs in
theorem similarity_dist (x y : Ambient k) :
    dist (c + s • L x) (c + s • L y) = s * dist x y := by
  rw [dist_add_left, dist_smul₀, L.dist_map, Real.norm_of_nonneg hs.le]

include hs in
theorem similarity_infDist (K : Set (Ambient k)) (x : Ambient k) :
    infDist (c + s • L x) ((fun y => c + s • L y) '' K) = s * infDist x K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  apply le_antisymm
  · rw [← div_le_iff₀' hs]
    apply (Metric.le_infDist hne).mpr
    intro y hy
    rw [div_le_iff₀' hs, ← similarity_dist c s hs L]
    exact infDist_le_dist_of_mem (mem_image_of_mem _ hy)
  · apply (Metric.le_infDist (hne.image _)).mpr
    rintro _ ⟨y,hy,rfl⟩
    rw [similarity_dist c s hs L]
    exact mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem hy) hs.le

include hs in
/-- Smoothness of the squared distance to a set on its open tube is
transported by a similarity, with the radius scaled. -/
theorem contDiffOn_infDist_sq_similarity {K : Set (Ambient k)} {R : ℝ}
    (h : ContDiffOn ℝ ∞ (fun z : Ambient k => infDist z K ^ 2) (thickening R K)) :
    ContDiffOn ℝ ∞ (fun z : Ambient k => infDist z ((fun y => c + s • L y) '' K) ^ 2)
      (thickening (s*R) ((fun y => c + s • L y) '' K)) := by
  set τ : Ambient k → Ambient k := fun z => L.symm (s⁻¹ • (z - c)) with hτ
  have hστ (z : Ambient k) : c + s • L (τ z) = z := by
    change c + s • L (L.symm (s⁻¹ • (z - c))) = z
    rw [LinearIsometryEquiv.apply_symm_apply, smul_inv_smul₀ hs.ne', add_sub_cancel]
  have hτc : ContDiff ℝ ∞ τ :=
    L.symm.toContinuousLinearEquiv.contDiff.comp
      ((contDiff_id.sub contDiff_const).const_smul s⁻¹)
  have hfun : (fun z : Ambient k => infDist z ((fun y => c + s • L y) '' K) ^ 2) =
      fun z => s^2 * infDist (τ z) K ^ 2 := by
    funext z
    rw [← mul_pow, ← similarity_infDist c s hs L K (τ z), hστ]
  have hmaps : MapsTo τ (thickening (s*R) ((fun y => c + s • L y) '' K)) (thickening R K) := by
    intro z hz
    obtain ⟨_,⟨y,hy,rfl⟩,hd⟩ := mem_thickening_iff.mp hz
    rw [← hστ z, similarity_dist c s hs L] at hd
    exact mem_thickening_iff.mpr ⟨y,hy,lt_of_mul_lt_mul_left hd hs.le⟩
  rw [hfun]
  exact contDiffOn_const.mul (h.comp hτc.contDiffOn hmaps)

end Similarity

include hfg horder hη hηsmall hb in
/-- The squared distance to the marked equator of every similarity image of
the replacement disk is `C∞` on the open tube of the scaled reach radius. -/
theorem contDiffOn_similarity_equator_infDist_sq (hρ1 : ρ ≤ 1) (c : Ambient (d+1)) (s : ℝ)
    (hs : 0 < s) (L : Ambient (d+1) ≃ₗᵢ[ℝ] Ambient (d+1)) :
    ContDiffOn ℝ ∞
      (fun z : Ambient (d+1) => infDist z (((F₀).similarity c s hs L).equator j) ^ 2)
      (thickening (s*(ρ/(36*(mollifierSecondDerivativeConstant d:ℝ)+32)))
        (((F₀).similarity c s hs L).equator j)) := by
  rw [(F₀).similarity_equator c s hs L j]
  exact contDiffOn_infDist_sq_similarity c s hs L
    (contDiffOn_equator_infDist_sq d ρ hρ f g hf hg η b hfg horder hη hηsmall hb hρ1)

end ExtendibilityPaper.SectionNine.ReverseArmHeightWall

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.lensFunction_eventuallyEq_side,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.euclideanFunction_fderiv_vertical,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.equator_defining_surjective,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.contDiffOn_equator_infDist_sq,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.contDiffOn_infDist_sq_similarity,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.contDiffOn_similarity_equator_infDist_sq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmHeightWall.contDiffOn_equator_infDist_sq
#print axioms ExtendibilityPaper.SectionNine.ReverseArmHeightWall.contDiffOn_similarity_equator_infDist_sq
