import ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse

/-!
# Regular levels transported by an actual smooth ambient family

The defining function is composed with the actual inverse diffeomorphism.
Its joint smoothness and regularity are derived, and its level and sublevel
sets are exactly the moved sets. Compactness of the total moving level is
also proved. No uniform normal strip, reach, or tameness is asserted here.
-/

noncomputable section
open Set
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel

variable {P E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The literal defining function of the moving set. -/
def function (H : P → E ≃ₘ[ℝ] E) (g : E → ℝ) (t : P) (z : E) : ℝ :=
  g ((H t).symm z)

variable (H : P → E ≃ₘ[ℝ] E) (g : E → ℝ)

@[simp] theorem function_apply (t : P) (x : E) :
    function H g t (H t x) = g x := by
  simp only [function, Diffeomorph.symm_apply_apply]

theorem sublevel_eq_image (t : P) (a : ℝ) :
    {z | function H g t z ≤ a} = H t '' {x | g x ≤ a} := by
  ext z
  constructor
  · intro hz
    exact ⟨(H t).symm z, hz, (H t).apply_symm_apply z⟩
  · rintro ⟨x, hx, rfl⟩
    simpa only [Set.mem_ofPred_eq, function_apply] using hx

theorem strictSublevel_eq_image (t : P) (a : ℝ) :
    {z | function H g t z < a} = H t '' {x | g x < a} := by
  ext z
  constructor
  · intro hz
    exact ⟨(H t).symm z, hz, (H t).apply_symm_apply z⟩
  · rintro ⟨x, hx, rfl⟩
    simpa only [Set.mem_ofPred_eq, function_apply] using hx

theorem level_eq_image (t : P) (a : ℝ) :
    {z | function H g t z = a} = H t '' {x | g x = a} := by
  ext z
  constructor
  · intro hz
    exact ⟨(H t).symm z, hz, (H t).apply_symm_apply z⟩
  · rintro ⟨x, hx, rfl⟩
    simpa only [Set.mem_ofPred_eq, function_apply] using hx


/-- Smoothness of the inverse family is proved from joint forward smoothness. -/
theorem contDiff_joint
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [FiniteDimensional ℝ E]
    (hH : ContDiff ℝ ∞ (fun p : P × E => H p.1 p.2)) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : P × E => function H g p.1 p.2) :=
  hg.comp (SmoothDiffeomorphFamilyInverse.contDiff_inverse_family H hH)

theorem contDiff_function (hg : ContDiff ℝ ∞ g) (t : P) : ContDiff ℝ ∞ (function H g t) :=
  hg.comp (H t).symm.contDiff

/-- The actual derivative, with no transported-regularity premise. -/
theorem fderiv_function (hg : ContDiff ℝ ∞ g) (t : P) (z : E) :
    fderiv ℝ (function H g t) z =
      (fderiv ℝ g ((H t).symm z)).comp (fderiv ℝ (H t).symm z) := by
  exact (((hg.differentiable (by simp)) ((H t).symm z)).hasFDerivAt.comp z
    (((H t).symm.contDiff.differentiable (by simp)) z).hasFDerivAt).fderiv

variable [FiniteDimensional ℝ E]

/-- An invertible inverse derivative preserves nonzero scalar derivatives. -/
theorem fderiv_ne_zero_iff (hg : ContDiff ℝ ∞ g) (t : P) (z : E) :
    fderiv ℝ (function H g t) z ≠ 0 ↔ fderiv ℝ g ((H t).symm z) ≠ 0 := by
  rw [fderiv_function H g hg]
  constructor
  · intro h hz
    exact h (by rw [hz, ContinuousLinearMap.zero_comp])
  · intro h hz
    apply h
    ext v
    obtain ⟨u, hu⟩ :=
      (SmoothDiffeomorphFamilyInverse.diffeomorph_fderiv_bijective (H t).symm z).surjective v
    have he := congrArg (fun A : E →L[ℝ] ℝ => A u) hz
    simpa only [ContinuousLinearMap.comp_apply, hu, zero_apply] using he

theorem norm_fderiv_pos_iff (hg : ContDiff ℝ ∞ g) (t : P) (z : E) :
    0 < ‖fderiv ℝ (function H g t) z‖ ↔ 0 < ‖fderiv ℝ g ((H t).symm z)‖ := by
  simpa only [norm_pos_iff] using fderiv_ne_zero_iff H g hg t z

theorem norm_fderiv_pos_apply (hg : ContDiff ℝ ∞ g) (t : P) (x : E)
    (hx : 0 < ‖fderiv ℝ g x‖) :
    0 < ‖fderiv ℝ (function H g t) (H t x)‖ := by
  apply (norm_fderiv_pos_iff H g hg t (H t x)).mpr
  simpa only [Diffeomorph.symm_apply_apply] using hx

/-- Regularity of an entire original level gives regularity of every moved level. -/
theorem regular_level (hg : ContDiff ℝ ∞ g) {a : ℝ}
    (hreg : ∀ x, g x = a → 0 < ‖fderiv ℝ g x‖) (t : P) :
    ∀ z, function H g t z = a → 0 < ‖fderiv ℝ (function H g t) z‖ := by
  intro z hz
  exact (norm_fderiv_pos_iff H g hg t z).mpr (hreg _ hz)

omit [FiniteDimensional ℝ E] in
/-- The total moving level retains its parameter as well as its physical point. -/
theorem locus_eq_image (K : Set P) (a : ℝ) :
    {p : P × E | p.1 ∈ K ∧ function H g p.1 p.2 = a} =
      (fun p : P × E => (p.1, H p.1 p.2)) '' (K ×ˢ {x | g x = a}) := by
  ext p
  constructor
  · rintro ⟨ht, hz⟩
    exact ⟨(p.1, (H p.1).symm p.2), ⟨ht, hz⟩,
      Prod.ext rfl ((H p.1).apply_symm_apply p.2)⟩
  · rintro ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    exact ⟨ht, (function_apply H g t x).trans hx⟩

omit [FiniteDimensional ℝ E] in
theorem isCompact_locus
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hH : ContDiff ℝ ∞ (fun p : P × E => H p.1 p.2)) {K : Set P} (hK : IsCompact K) {a : ℝ}
    (hlevel : IsCompact {x | g x = a}) :
    IsCompact {p : P × E | p.1 ∈ K ∧ function H g p.1 p.2 = a} := by
  rw [locus_eq_image]
  exact (hK.prod hlevel).image (continuous_fst.prodMk hH.continuous)

end ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.function,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.function_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.sublevel_eq_image,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.strictSublevel_eq_image,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.level_eq_image,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.contDiff_joint,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.contDiff_function,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.fderiv_function,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.fderiv_ne_zero_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.norm_fderiv_pos_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.norm_fderiv_pos_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.regular_level,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.locus_eq_image,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.isCompact_locus] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
