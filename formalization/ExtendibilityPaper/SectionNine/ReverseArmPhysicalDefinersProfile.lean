import ExtendibilityPaper.SectionNine.ReverseArmPhysicalDefinersSlab

/-! # The slab profile of the completed arm holes

The height function of the standard rounded cylinder of model height `b₀`,
read at normal scale `ℓ`, is the smooth maximum of `-b₀ - t/ℓ` and
`t/ℓ - b₀`. Capping it smoothly at the value `2*η` gives an even smooth
profile that agrees with the height function wherever that is at most `η`,
is positive wherever it exceeds `η`, and is constant beyond `ℓ*(b₀+3*η)`.
The profile is `1/ℓ`-Lipschitz and its derivative is Lipschitz with constant
`4*C/(ℓ^2*η)`. For `b₀ = κ*η` and `ℓ = a/(κ*η)` these are `κ*η/a` and
`4*C*κ^2*η/a^2`, the rates of an isotropic fillet at scale `a`.

Composed with the distance to the boundary sphere of a disk of tame radius
`R ≥ 2*ℓ*(b₀+3*η)`, the profile gives the global slab definer of the holes
with globally Lipschitz derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Metric Topology Filter
open scoped ContDiff InnerProductSpace NNReal
namespace ExtendibilityPaper.SectionNine.ReverseArmPhysicalDefiners
open ExtendibilityPaper.Geometry RoundBall ReverseCompletedArmTameness

section General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {η : ℝ} {U V : E → ℝ} {L : ℝ≥0}

/-- The smooth maximum of two `L`-Lipschitz functions is `L`-Lipschitz. -/
theorem roundedMax_lipschitz (hη : 0 < η) (hU : Differentiable ℝ U) (hV : Differentiable ℝ V)
    (LU : LipschitzWith L U) (LV : LipschitzWith L V) : LipschitzWith L (roundedMax η U V) := by
  apply lipschitzWith_of_nnnorm_fderiv_le
    (fun x => (roundedMax_hasFDerivAt hU hV x).differentiableAt)
  intro x
  rw [← NNReal.coe_le_coe, coe_nnnorm, roundedMax_fderiv hU hV]
  obtain ⟨hw0,_,hv0,_,hsum⟩ := smoothMaximum_weights hη (U x) (V x)
  have hA : ‖fderiv ℝ U x‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ LU
  have hB : ‖fderiv ℝ V x‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ LV
  have h1 := norm_add_le (smoothMaximumLeftWeight η (U x) (V x) • fderiv ℝ U x)
    (smoothMaximumRightWeight η (U x) (V x) • fderiv ℝ V x)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw0,
    abs_of_nonneg hv0] at h1
  have h2 := mul_le_mul_of_nonneg_left hA hw0
  have h3 := mul_le_mul_of_nonneg_left hB hv0
  have h4 : smoothMaximumLeftWeight η (U x) (V x) * (L:ℝ) +
      smoothMaximumRightWeight η (U x) (V x) * (L:ℝ) = L := by rw [← add_mul, hsum, one_mul]
  linarith

end General

section Real

theorem lipschitzWith_deriv_of_fderiv {f : ℝ → ℝ} {K : ℝ≥0}
    (h : LipschitzWith K (fderiv ℝ f)) : LipschitzWith K (deriv f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h1 := h.dist_le_mul x y
  rw [dist_eq_norm] at h1
  have h2 := (fderiv ℝ f x - fderiv ℝ f y).le_opNorm 1
  rw [norm_one, mul_one] at h2
  rw [Real.dist_eq]
  change |fderiv ℝ f x 1 - fderiv ℝ f y 1| ≤ _
  exact h2.trans h1

theorem affine_hasFDerivAt (c m x : ℝ) :
    HasFDerivAt (fun t : ℝ => c + m*t) (ContinuousLinearMap.toSpanSingleton ℝ m) x := by
  have h := (((hasDerivAt_id x).const_mul m).const_add c).hasFDerivAt
  simpa using h

theorem affine_lipschitz (c m : ℝ) : LipschitzWith (Real.toNNReal |m|) (fun t : ℝ => c + m*t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.coe_toNNReal _ (abs_nonneg m), Real.dist_eq, Real.dist_eq,
    show c + m*x - (c + m*y) = m*(x - y) by ring, abs_mul]

theorem affine_fderiv_lipschitz (c m : ℝ) (K : ℝ≥0) :
    LipschitzWith K (fderiv ℝ (fun t : ℝ => c + m*t)) := by
  have h : fderiv ℝ (fun t : ℝ => c + m*t) =
      fun _ => ContinuousLinearMap.toSpanSingleton ℝ m :=
    funext fun x => (affine_hasFDerivAt c m x).fderiv
  rw [h]
  exact (LipschitzWith.const _).weaken bot_le

/-- The height function of the rounded cylinder at normal scale `ℓ`. -/
def slabBase (η b₀ ℓ t : ℝ) : ℝ := smoothMaximum η (-b₀ + (-ℓ⁻¹)*t) (-b₀ + ℓ⁻¹*t)

/-- The height function capped smoothly at `2*η`. -/
def slabProfile (η b₀ ℓ t : ℝ) : ℝ := -smoothMaximum η (-slabBase η b₀ ℓ t) (-(2*η))

variable {η b₀ ℓ : ℝ}

theorem slabBase_eq_roundedMax :
    slabBase η b₀ ℓ = roundedMax η (fun t : ℝ => -b₀ + (-ℓ⁻¹)*t) (fun t : ℝ => -b₀ + ℓ⁻¹*t) := rfl

theorem abs_le_slabBase (hη : 0 < η) (hℓ : 0 < ℓ) (t : ℝ) : |t|/ℓ - b₀ ≤ slabBase η b₀ ℓ t := by
  have h := max_le_smoothMaximum hη (-b₀ + (-ℓ⁻¹)*t) (-b₀ + ℓ⁻¹*t)
  have h1 := (le_max_left _ _).trans h
  have h2 := (le_max_right _ _).trans h
  have e : |t|/ℓ = ℓ⁻¹*|t| := by rw [div_eq_inv_mul]
  rw [e]
  unfold slabBase
  rcases abs_cases t with ⟨ht,_⟩ | ⟨ht,_⟩ <;> rw [ht] <;> linarith

theorem slabBase_even (hη : 0 < η) (t : ℝ) : slabBase η b₀ ℓ (-t) = slabBase η b₀ ℓ t := by
  unfold slabBase
  rw [smoothMaximum_symm hη]
  congr 1 <;> ring

/-- Where the height function is at most `η` the profile agrees with it. -/
theorem slabProfile_eq (hη : 0 < η) {t : ℝ} (h : slabBase η b₀ ℓ t ≤ η) :
    slabProfile η b₀ ℓ t = slabBase η b₀ ℓ t := by
  unfold slabProfile
  rw [smoothMaximum_eq_left hη (by linarith), neg_neg]

/-- Where the height function exceeds `η` the profile is positive. -/
theorem slabProfile_pos (hη : 0 < η) {t : ℝ} (h : η < slabBase η b₀ ℓ t) :
    0 < slabProfile η b₀ ℓ t := by
  unfold slabProfile
  have h1 := smoothMaximum_le_max_add hη (-slabBase η b₀ ℓ t) (-(2*η))
  have h2 : max (-slabBase η b₀ ℓ t) (-(2*η)) < -η := max_lt (by linarith) (by linarith)
  linarith

theorem slabProfile_const (hη : 0 < η) (hℓ : 0 < ℓ) {t : ℝ} (h : ℓ*(b₀+3*η) ≤ |t|) :
    slabProfile η b₀ ℓ t = 2*η := by
  have h1 := abs_le_slabBase (b₀ := b₀) hη hℓ t
  have h2 : b₀ + 3*η ≤ |t|/ℓ := by
    rw [le_div_iff₀ hℓ]
    linarith
  unfold slabProfile
  rw [smoothMaximum_eq_right hη (by linarith), neg_neg]

/-- The Lipschitz constant of the derivative of the profile. -/
def slabProfileConstant (η ℓ : ℝ) : ℝ≥0 :=
  roundingConstant η (Real.toNNReal ℓ⁻¹) (roundingConstant η (Real.toNNReal ℓ⁻¹) 0)

theorem slabProfileConstant_coe (hη : 0 < η) (hℓ : 0 < ℓ) :
    (slabProfileConstant η ℓ : ℝ) = 4*(smoothMaximumDerivativeConstant : ℝ)/(ℓ^2*η) := by
  unfold slabProfileConstant
  rw [roundingConstant_coe hη, roundingConstant_coe hη, Real.coe_toNNReal _ (inv_nonneg.mpr hℓ.le)]
  simp only [NNReal.coe_zero]
  field_simp
  ring

/-- The capped height function is an admissible slab profile. -/
theorem slabProfile_isSlabProfile (hη : 0 < η) (hℓ : 0 < ℓ) :
    SlabProfile (slabProfile η b₀ ℓ) (ℓ*(b₀+3*η)) (2*η) (Real.toNNReal ℓ⁻¹)
      (slabProfileConstant η ℓ) := by
  have habs : |ℓ⁻¹| = ℓ⁻¹ := abs_of_pos (inv_pos.mpr hℓ)
  have LU : LipschitzWith (Real.toNNReal ℓ⁻¹) (fun t : ℝ => -b₀ + (-ℓ⁻¹)*t) := by
    have h := affine_lipschitz (-b₀) (-ℓ⁻¹)
    rwa [abs_neg, habs] at h
  have LV : LipschitzWith (Real.toNNReal ℓ⁻¹) (fun t : ℝ => -b₀ + ℓ⁻¹*t) := by
    have h := affine_lipschitz (-b₀) ℓ⁻¹
    rwa [habs] at h
  have dU : Differentiable ℝ (fun t : ℝ => -b₀ + (-ℓ⁻¹)*t) :=
    fun x => (affine_hasFDerivAt _ _ x).differentiableAt
  have dV : Differentiable ℝ (fun t : ℝ => -b₀ + ℓ⁻¹*t) :=
    fun x => (affine_hasFDerivAt _ _ x).differentiableAt
  have baseL : LipschitzWith (Real.toNNReal ℓ⁻¹) (slabBase η b₀ ℓ) :=
    roundedMax_lipschitz hη dU dV LU LV
  have baseM : LipschitzWith (roundingConstant η (Real.toNNReal ℓ⁻¹) 0)
      (fderiv ℝ (slabBase η b₀ ℓ)) :=
    roundedMax_fderiv_lipschitz hη dU dV LU LV (affine_fderiv_lipschitz _ _ 0)
      (affine_fderiv_lipschitz _ _ 0)
  have baseS : ContDiff ℝ ∞ (slabBase η b₀ ℓ) :=
    (smoothMaximum_contDiff η).comp
      ((contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk
        (contDiff_const.add (contDiff_const.mul contDiff_id)))
  have baseD : Differentiable ℝ (slabBase η b₀ ℓ) := baseS.differentiable (by simp)
  have negD : Differentiable ℝ (fun t => -slabBase η b₀ ℓ t) := baseD.neg
  have constD : Differentiable ℝ (fun _ : ℝ => -(2*η)) := differentiable_const _
  have negL : LipschitzWith (Real.toNNReal ℓ⁻¹) (fun t => -slabBase η b₀ ℓ t) := baseL.neg
  have constL : LipschitzWith (Real.toNNReal ℓ⁻¹) (fun _ : ℝ => -(2*η)) :=
    (LipschitzWith.const _).weaken bot_le
  have negM : LipschitzWith (roundingConstant η (Real.toNNReal ℓ⁻¹) 0)
      (fderiv ℝ (fun t => -slabBase η b₀ ℓ t)) := by
    have h : fderiv ℝ (fun t => -slabBase η b₀ ℓ t) = fun t => -fderiv ℝ (slabBase η b₀ ℓ) t :=
      funext fun t => fderiv_neg
    rw [h]
    exact baseM.neg
  have constM : LipschitzWith (roundingConstant η (Real.toNNReal ℓ⁻¹) 0)
      (fderiv ℝ (fun _ : ℝ => -(2*η))) := by
    have h : fderiv ℝ (fun _ : ℝ => -(2*η)) = fun _ => 0 := funext fun t => by simp
    rw [h]
    exact (LipschitzWith.const _).weaken bot_le
  have capL := roundedMax_lipschitz hη negD constD negL constL
  have capM := roundedMax_fderiv_lipschitz hη negD constD negL constL negM constM
  have capD : Differentiable ℝ
      (roundedMax η (fun t => -slabBase η b₀ ℓ t) (fun _ : ℝ => -(2*η))) :=
    fun x => (roundedMax_hasFDerivAt negD constD x).differentiableAt
  have hθ : slabProfile η b₀ ℓ =
      fun t => -roundedMax η (fun t => -slabBase η b₀ ℓ t) (fun _ : ℝ => -(2*η)) t := rfl
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact ((smoothMaximum_contDiff η).comp (baseS.neg.prodMk contDiff_const)).neg
  · intro t
    unfold slabProfile
    rw [slabBase_even hη]
  · intro t ht
    exact slabProfile_const hη hℓ ht
  · rw [hθ]
    exact capL.neg
  · apply lipschitzWith_deriv_of_fderiv
    have h : fderiv ℝ (slabProfile η b₀ ℓ) = fun t => -fderiv ℝ
        (roundedMax η (fun t => -slabBase η b₀ ℓ t) (fun _ : ℝ => -(2*η))) t := by
      rw [hθ]
      exact funext fun t => fderiv_neg
    rw [h]
    exact capM.neg

end Real

section Disk
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) {R : ℝ}
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable {η b₀ ℓ : ℝ}

include hTube hc in
/-- The slab definer of the completed arm holes. It is smooth on the whole
space, `1/ℓ`-Lipschitz, and has a globally Lipschitz derivative. In the tube
it is the height function of the rounded cylinder at the signed normal
height wherever that function is at most `η`, and it is positive wherever
that function exceeds `η`. -/
theorem holeSlabDefiner (hR : 0 < R) (hη : 0 < η) (hℓ : 0 < ℓ) (hT : ℓ*(b₀+3*η) ≤ R/2) :
    ContDiff ℝ ∞ (slabDefiner F (slabProfile η b₀ ℓ)) ∧
    LipschitzWith (Real.toNNReal ℓ⁻¹) (slabDefiner F (slabProfile η b₀ ℓ)) ∧
    LipschitzWith (slabConstant R (Real.toNNReal ℓ⁻¹) (slabProfileConstant η ℓ))
      (fderiv ℝ (slabDefiner F (slabProfile η b₀ ℓ))) ∧
    (∀ z ∈ thickening R (range F.boundaryMap),
      slabBase η b₀ ℓ (F.signedNormalHeight normal hTube z) ≤ η →
        slabDefiner F (slabProfile η b₀ ℓ) z =
          slabBase η b₀ ℓ (F.signedNormalHeight normal hTube z)) ∧
    (∀ z ∈ thickening R (range F.boundaryMap),
      η < slabBase η b₀ ℓ (F.signedNormalHeight normal hTube z) →
        0 < slabDefiner F (slabProfile η b₀ ℓ) z) ∧
    ∀ z, z ∉ thickening R (range F.boundaryMap) →
      slabDefiner F (slabProfile η b₀ ℓ) z = 2*η := by
  have P := slabProfile_isSlabProfile (b₀ := b₀) hη hℓ
  refine ⟨contDiff_slabDefiner F normal hTube hc P hR hT,lipschitzWith_slabDefiner F P,
    lipschitzWith_fderiv_slabDefiner F normal hTube hc P hR hT,?_,?_,?_⟩
  · intro z hz hle
    rw [slabDefiner_eq_height F normal hTube P hz, slabProfile_eq hη hle]
  · intro z hz hlt
    rw [slabDefiner_eq_height F normal hTube P hz]
    exact slabProfile_pos hη hlt
  · intro z hz
    rw [mem_thickening_iff_infDist_lt (boundary_nonempty F)] at hz
    exact slabProfile_const hη hℓ (by rw [abs_of_nonneg infDist_nonneg]; linarith [not_lt.mp hz])

end Disk

end ExtendibilityPaper.SectionNine.ReverseArmPhysicalDefiners

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseArmPhysicalDefiners.slabProfile_isSlabProfile,
      ``ExtendibilityPaper.SectionNine.ReverseArmPhysicalDefiners.slabProfileConstant_coe,
      ``ExtendibilityPaper.SectionNine.ReverseArmPhysicalDefiners.holeSlabDefiner] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmPhysicalDefiners.holeSlabDefiner
