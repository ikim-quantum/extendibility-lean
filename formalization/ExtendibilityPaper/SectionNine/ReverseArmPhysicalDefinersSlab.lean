import ExtendibilityPaper.SectionNine.ReverseCompletedArmTamenessRecipe
import ExtendibilityPaper.Geometry.SmoothDiskSignedDistanceCurvature

/-! # The signed-distance slab definer of a tame smooth disk

The slab of normal heights of a completed arm hole is cut by a function of
the signed distance to the boundary sphere of the replacement disk. The
signed distance is smooth only in the normal tube. An even profile that is
constant beyond a cutoff inside the half-radius band is therefore composed
with the unsigned distance. The result is a globally smooth function. It
agrees with the profile of the signed height in the tube and is constant
outside the band. Its derivative is the profile derivative times the normal
at the foot point, and is globally Lipschitz with constant `C₂ + 2*C₁/R`,
where `C₁` and `C₂` are the Lipschitz constants of the profile and of its
derivative and `R` is the tame radius. Only the bound `1/(R-|height|)` on
the second derivative of the signed height is used. No derivative of the
nearest-point projection of order two enters. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Metric Topology Filter
open scoped ContDiff InnerProductSpace NNReal
namespace ExtendibilityPaper.SectionNine.ReverseArmPhysicalDefiners
open ExtendibilityPaper.Geometry RoundBall

/-- An even smooth profile of the normal height, constant beyond `T₀`. -/
structure SlabProfile (θ : ℝ → ℝ) (T₀ c : ℝ) (C₁ C₂ : ℝ≥0) : Prop where
  smooth : ContDiff ℝ ∞ θ
  even : ∀ t, θ (-t) = θ t
  const : ∀ t, T₀ ≤ |t| → θ t = c
  lipschitz : LipschitzWith C₁ θ
  deriv_lipschitz : LipschitzWith C₂ (deriv θ)

theorem SlabProfile.abs {θ : ℝ → ℝ} {T₀ c : ℝ} {C₁ C₂ : ℝ≥0} (P : SlabProfile θ T₀ c C₁ C₂)
    (t : ℝ) : θ |t| = θ t := by
  rcases abs_cases t with ⟨h,_⟩ | ⟨h,_⟩
  · rw [h]
  · rw [h, P.even]

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- The slab definer: the profile of the distance to the boundary sphere. -/
def slabDefiner (θ : ℝ → ℝ) (z : Ambient d) : ℝ := θ (infDist z (range F.boundaryMap))

theorem boundary_nonempty : (range F.boundaryMap).Nonempty :=
  (ReverseCompletedArm.nearPatch_nonempty F _ (ReverseCompletedArm.norm_pole (0 : Fin d))).mono
    (ReverseCompletedArm.nearPatch_subset F _)

variable (normal : F.toImmersedRegion.UnitNormal) {R : ℝ}
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable {θ : ℝ → ℝ} {T₀ c : ℝ} {C₁ C₂ : ℝ≥0} (P : SlabProfile θ T₀ c C₁ C₂)

local notation "ht" => F.signedNormalHeight normal hTube

include P in
/-- In the normal tube the slab definer is the profile of the signed height. -/
theorem slabDefiner_eq_height {z : Ambient d} (hz : z ∈ thickening R (range F.boundaryMap)) :
    slabDefiner F θ z = θ (ht z) := by
  unfold slabDefiner
  rw [← F.abs_signedNormalHeight normal hTube hz, P.abs]

include P in
theorem slabDefiner_eventuallyEq_height {z : Ambient d}
    (hz : z ∈ thickening R (range F.boundaryMap)) :
    slabDefiner F θ =ᶠ[𝓝 z] fun w => θ (ht w) :=
  eventuallyEq_of_mem (isOpen_thickening.mem_nhds hz)
    (fun _ hw => slabDefiner_eq_height F normal hTube P hw)

include P in
/-- Beyond the cutoff the slab definer is constant. -/
theorem slabDefiner_eventuallyEq_const {z : Ambient d}
    (hz : T₀ < infDist z (range F.boundaryMap)) :
    slabDefiner F θ =ᶠ[𝓝 z] fun _ => c := by
  have hopen : IsOpen {w : Ambient d | T₀ < infDist w (range F.boundaryMap)} :=
    isOpen_lt continuous_const (continuous_infDist_pt _)
  refine eventuallyEq_of_mem (hopen.mem_nhds hz) (fun w hw => ?_)
  have hw' : T₀ < infDist w (range F.boundaryMap) := hw
  exact P.const _ (by rw [abs_of_nonneg infDist_nonneg]; exact hw'.le)

include P hc hTube in
/-- The slab definer is smooth on the whole space. -/
theorem contDiff_slabDefiner (hR : 0 < R) (hT : T₀ ≤ R/2) :
    ContDiff ℝ ∞ (slabDefiner F θ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ thickening R (range F.boundaryMap)
  · exact ((P.smooth.contDiffAt).comp z
      (F.contDiffAt_signedNormalHeight normal hTube hc hz)).congr_of_eventuallyEq
        (slabDefiner_eventuallyEq_height F normal hTube P hz)
  · have hfar : T₀ < infDist z (range F.boundaryMap) := by
      rw [mem_thickening_iff_infDist_lt (boundary_nonempty F)] at hz
      linarith [not_lt.mp hz]
    exact contDiffAt_const.congr_of_eventuallyEq (slabDefiner_eventuallyEq_const F P hfar)

include P in
/-- The slab definer is Lipschitz with the constant of the profile. -/
theorem lipschitzWith_slabDefiner : LipschitzWith C₁ (slabDefiner F θ) := by
  have h := P.lipschitz.comp (lipschitz_infDist_pt (range F.boundaryMap))
  rw [mul_one] at h
  exact h

include P hc in
/-- In the tube the derivative of the slab definer is the profile
derivative times the derivative of the signed height, the inner product with
the unit normal at the foot point. -/
theorem hasFDerivAt_slabDefiner {z : Ambient d} (hz : z ∈ thickening R (range F.boundaryMap)) :
    HasFDerivAt (slabDefiner F θ) (deriv θ (ht z) • fderiv ℝ (ht) z) z := by
  have hθ := (P.smooth.differentiable (by simp) (ht z)).hasDerivAt
  have hh := F.hasFDerivAt_signedNormalHeight normal hTube hc hz
  rw [hh.fderiv]
  exact (hθ.comp_hasFDerivAt z hh).congr_of_eventuallyEq
    (slabDefiner_eventuallyEq_height F normal hTube P hz)

include P hc in
theorem fderiv_slabDefiner_apply {z : Ambient d} (hz : z ∈ thickening R (range F.boundaryMap))
    (u : Ambient d) :
    fderiv ℝ (slabDefiner F θ) z u = deriv θ (ht z) * ⟪normal.map
      (F.toImmersedRegion.normalTubeCoordinates normal hTube ⟨z,hz⟩).val.1,u⟫_ℝ := by
  rw [(hasFDerivAt_slabDefiner F normal hTube hc P hz).fderiv,
    (F.hasFDerivAt_signedNormalHeight normal hTube hc hz).fderiv]
  rfl

include P hc hTube in
/-- The second derivative of the slab definer is bounded on the whole
space. -/
theorem norm_fderiv_fderiv_slabDefiner_le (hR : 0 < R) (hT : T₀ ≤ R/2) (z : Ambient d) :
    ‖fderiv ℝ (fderiv ℝ (slabDefiner F θ)) z‖ ≤ C₂ + 2*C₁/R := by
  have hbound : (0:ℝ) ≤ C₂ + 2*C₁/R := by positivity
  by_cases hfar : T₀ < infDist z (range F.boundaryMap)
  · have hopen : IsOpen {w : Ambient d | T₀ < infDist w (range F.boundaryMap)} :=
      isOpen_lt continuous_const (continuous_infDist_pt _)
    have he : fderiv ℝ (slabDefiner F θ) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hfar] with w hw
      rw [(slabDefiner_eventuallyEq_const F P hw).fderiv_eq]
      simp
    have hzero : fderiv ℝ (fun _ : Ambient d => (0 : Ambient d →L[ℝ] ℝ)) z = 0 := by simp
    rw [he.fderiv_eq, hzero]
    exact (le_of_eq ContinuousLinearMap.opNorm_zero).trans hbound
  · have hle : infDist z (range F.boundaryMap) ≤ T₀ := not_lt.mp hfar
    have hz : z ∈ thickening R (range F.boundaryMap) :=
      (mem_thickening_iff_infDist_lt (boundary_nonempty F)).mpr (by linarith)
    have hhz : |ht z| ≤ R/2 := by
      rw [F.abs_signedNormalHeight normal hTube hz]
      linarith
    have he : fderiv ℝ (slabDefiner F θ) =ᶠ[𝓝 z]
        fun w => deriv θ (ht w) • fderiv ℝ (ht) w := by
      filter_upwards [isOpen_thickening.mem_nhds hz] with w hw
      exact (hasFDerivAt_slabDefiner F normal hTube hc P hw).fderiv
    have hdθ : ContDiff ℝ ∞ (deriv θ) := (contDiff_infty_iff_deriv.mp P.smooth).2
    have hd := (hdθ.differentiable (by simp) (ht z)).hasDerivAt
    have hh := F.hasFDerivAt_signedNormalHeight normal hTube hc hz
    have hg : HasFDerivAt (fun w => deriv θ (ht w))
        (deriv (deriv θ) (ht z) • fderiv ℝ (ht) z) z := by
      rw [hh.fderiv]
      exact hd.comp_hasFDerivAt z hh
    have hA : HasFDerivAt (fderiv ℝ (ht)) (fderiv ℝ (fderiv ℝ (ht)) z) z :=
      ((F.contDiffAt_fderiv_signedNormalHeight normal hTube hc hz).differentiableAt
        (by simp)).hasFDerivAt
    have e2 : fderiv ℝ (fun w => deriv θ (ht w) • fderiv ℝ (ht) w) z =
        deriv θ (ht z) • fderiv ℝ (fderiv ℝ (ht)) z +
          (deriv (deriv θ) (ht z) • fderiv ℝ (ht) z).smulRight (fderiv ℝ (ht) z) :=
      (hg.smul hA).fderiv
    rw [he.fderiv_eq, e2]
    have h1 : ‖deriv θ (ht z)‖ ≤ C₁ := norm_deriv_le_of_lipschitz P.lipschitz
    have h2 : ‖deriv (deriv θ) (ht z)‖ ≤ C₂ := norm_deriv_le_of_lipschitz P.deriv_lipschitz
    have h3 := F.norm_fderiv_fderiv_signedNormalHeight_le_two_div normal hTube hc hR hz hhz
    have h4 := F.norm_fderiv_signedNormalHeight normal hTube hc hz
    have ha : ‖deriv θ (ht z) • fderiv ℝ (fderiv ℝ (ht)) z‖ ≤ C₁*(2/R) := by
      exact (ContinuousLinearMap.opNorm_smul_le _ _).trans
        (mul_le_mul h1 h3 (ContinuousLinearMap.opNorm_nonneg _) C₁.coe_nonneg)
    have hb : ‖(deriv (deriv θ) (ht z) • fderiv ℝ (ht) z).smulRight (fderiv ℝ (ht) z)‖ ≤ C₂ := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, h4, mul_one, mul_one]
      exact h2
    have htri := ContinuousLinearMap.opNorm_add_le
      (deriv θ (ht z) • fderiv ℝ (fderiv ℝ (ht)) z)
      ((deriv (deriv θ) (ht z) • fderiv ℝ (ht) z).smulRight (fderiv ℝ (ht) z))
    have e : (C₁:ℝ)*(2/R) = 2*C₁/R := by ring
    linarith

/-- The Lipschitz constant of the derivative of the slab definer. -/
def slabConstant (R : ℝ) (C₁ C₂ : ℝ≥0) : ℝ≥0 := C₂ + 2*C₁/Real.toNNReal R

include P hc hTube in
/-- The derivative of the slab definer is Lipschitz on the whole space. -/
theorem lipschitzWith_fderiv_slabDefiner (hR : 0 < R) (hT : T₀ ≤ R/2) :
    LipschitzWith (slabConstant R C₁ C₂) (fderiv ℝ (slabDefiner F θ)) := by
  have hV := contDiff_slabDefiner F normal hTube hc P hR hT
  have hdiff : Differentiable ℝ (fderiv ℝ (slabDefiner F θ)) :=
    (hV.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  apply lipschitzWith_of_nnnorm_fderiv_le hdiff
  intro z
  rw [← NNReal.coe_le_coe]
  have h := norm_fderiv_fderiv_slabDefiner_le F normal hTube hc P hR hT z
  simpa [slabConstant, Real.coe_toNNReal R hR.le] using h

end ExtendibilityPaper.SectionNine.ReverseArmPhysicalDefiners

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseArmPhysicalDefiners.contDiff_slabDefiner,
      ``ExtendibilityPaper.SectionNine.ReverseArmPhysicalDefiners.lipschitzWith_slabDefiner,
      ``ExtendibilityPaper.SectionNine.ReverseArmPhysicalDefiners.hasFDerivAt_slabDefiner,
      ``ExtendibilityPaper.SectionNine.ReverseArmPhysicalDefiners.lipschitzWith_fderiv_slabDefiner] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
