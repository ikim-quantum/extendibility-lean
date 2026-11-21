import ExtendibilityPaper.Geometry.RawFamilyLocalNormalLift

/-!
# Actual local half-space coverage at a fixed boundary

Every nearby target half-space point is a ray from a nearby boundary point.
The proved inverse-cone construction therefore yields full relative local
coverage when the boundary is fixed, with no openness assumption.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace ExtendibilityPaper.Geometry.HalfSpaceLocalInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

/-- The same actual ambient inverse covers a relative neighborhood of the
entire target half-space, and can be confined to any source neighborhood. -/
theorem exists_inverse_near_fixed_boundary
    {f : E → E} (ℓ : E →L[ℝ] ℝ) (x : E)
    (hf : ContDiffWithinAt ℝ 1 f (halfSpace ℓ x) x)
    (A : E ≃L[ℝ] E)
    (hA : HasFDerivWithinAt f (A : E →L[ℝ] E) (halfSpace ℓ x) x)
    (hboundary : ∀ᶠ y in 𝓝 x, ℓ (y - x) = 0 → f y = y)
    (v : E) (hv : 0 < ℓ v) (hvin : 0 < ℓ (A.symm v))
    (V : Set E) (hV : V ∈ 𝓝[halfSpace ℓ x] x) :
    ∃ H : E ≃ₜ E, H.symm x = x ∧
      ∀ᶠ y in 𝓝[halfSpace ℓ x] x,
        H.symm y ∈ V ∩ halfSpace ℓ x ∧ f (H.symm y) = y := by
  let τ : E → ℝ := fun y => ℓ (y - x) / ℓ v
  let β : E → E := fun y => y - τ y • v
  have hτ : Continuous τ := (ℓ.continuous.comp (continuous_id.sub continuous_const)).div_const _
  have hβ : Continuous β := continuous_id.sub (hτ.smul continuous_const)
  have hτx : τ x = 0 := by simp [τ]
  have hβx : β x = x := by simp [β, hτx]
  have hdepth (y : E) : ℓ (β y - x) = 0 := by
    have he : β y - x = (y - x) - τ y • v := by dsimp only [β]; abel
    rw [he, map_sub, map_smul, smul_eq_mul]
    simp only [τ, div_mul_cancel₀ _ hv.ne', sub_self]
  have hphys : ∀ᶠ y in 𝓝 x, f (β y) = β y := by
    have hbt : Tendsto β (𝓝 x) (𝓝 x) := by
      simpa only [hβx] using (hβ.continuousAt (x := x)).tendsto
    have he := hbt.eventually hboundary
    filter_upwards [he] with y hy
    exact hy (hdepth y)
  obtain ⟨H, U, ε, hU, hxU, hε, _, hzero, hlift⟩ :=
    exists_continuous_inward_ray_family ℓ x hf A hA x β β (fun _ => v)
      hβ.continuousAt hβx (Filter.Eventually.of_forall hdepth)
      hβ continuous_const hphys hvin V hV
  refine ⟨H, ?_, ?_⟩
  · simpa only [hβx] using hzero x hxU
  · have ht : {y | τ y < ε} ∈ 𝓝 x :=
      (isOpen_lt hτ continuous_const).mem_nhds (by change τ x < ε; rw [hτx]; exact hε)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU),
      mem_nhdsWithin_of_mem_nhds ht, self_mem_nhdsWithin] with y hy hty hys
    have hty0 : 0 ≤ τ y := div_nonneg hys hv.le
    have he : β y + τ y • v = y := sub_add_cancel _ _
    obtain ⟨hs, hp, _⟩ := hlift y hy (τ y) ⟨hty0, hty⟩
    rw [he] at hs hp
    exact ⟨hs, hp⟩

/-- The image of every actual source neighborhood contains a relative
target neighborhood. This is a conclusion of the inverse construction. -/
theorem image_mem_nhdsWithin_of_fixed_boundary
    {f : E → E} (ℓ : E →L[ℝ] ℝ) (x : E)
    (hf : ContDiffWithinAt ℝ 1 f (halfSpace ℓ x) x)
    (A : E ≃L[ℝ] E)
    (hA : HasFDerivWithinAt f (A : E →L[ℝ] E) (halfSpace ℓ x) x)
    (hboundary : ∀ᶠ y in 𝓝 x, ℓ (y - x) = 0 → f y = y)
    (v : E) (hv : 0 < ℓ v) (hvin : 0 < ℓ (A.symm v))
    (V : Set E) (hV : V ∈ 𝓝[halfSpace ℓ x] x) :
    f '' (V ∩ halfSpace ℓ x) ∈ 𝓝[halfSpace ℓ x] x := by
  obtain ⟨H, _, hh⟩ := exists_inverse_near_fixed_boundary ℓ x hf A hA hboundary v hv hvin V hV
  filter_upwards [hh] with y hy
  exact ⟨H.symm y, hy.1, hy.2⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem halfSpace_eq_of_zero_depth (ℓ : E →L[ℝ] ℝ) (b x : E)
    (hx : ℓ (x - b) = 0) : halfSpace ℓ x = halfSpace ℓ b := by
  ext y
  simp only [halfSpace, mem_ofPred_eq, map_sub] at hx ⊢
  rw [sub_eq_zero.mp hx]

/-- A source neighborhood has image containing a target neighborhood.
At the boundary this is the proved ray coverage; at interior points it is
the usual inverse function theorem. -/
theorem image_mem_nhdsWithin_of_boundary_fixed_derivative
    {f : E → E} (ℓ : E →L[ℝ] ℝ) (b : E) {S : Set E}
    (hS : S ⊆ halfSpace ℓ b) {x : E} (hx : x ∈ S)
    (hSn : S ∈ 𝓝[halfSpace ℓ b] x)
    (hf : ContDiffWithinAt ℝ 1 f (halfSpace ℓ b) x)
    (A : E ≃L[ℝ] E)
    (hA : HasFDerivWithinAt f (A : E →L[ℝ] E) (halfSpace ℓ b) x)
    (hboundary : ℓ (x - b) = 0 → ∀ᶠ y in 𝓝 x, ℓ (y - b) = 0 → f y = y)
    (hdir : ℓ (x - b) = 0 → ∃ v : E, 0 < ℓ v ∧ 0 < ℓ (A.symm v)) :
    f '' S ∈ 𝓝[halfSpace ℓ b] (f x) := by
  by_cases hzero : ℓ (x - b) = 0
  · have he := halfSpace_eq_of_zero_depth ℓ b x hzero
    have hbound := hboundary hzero
    have hfx : f x = x := Filter.Eventually.self_of_nhds hbound hzero
    obtain ⟨v, hv, hvin⟩ := hdir hzero
    have hb' : ∀ᶠ y in 𝓝 x, ℓ (y - x) = 0 → f y = y := by
      filter_upwards [hbound] with y hy
      intro hyx
      apply hy
      simp only [map_sub] at hzero hyx ⊢
      linarith
    have hout := image_mem_nhdsWithin_of_fixed_boundary ℓ x
      (by simpa only [he] using hf) A (by simpa only [he] using hA)
      hb' v hv hvin S (by simpa only [he] using hSn)
    simpa only [he, inter_eq_left.mpr hS, hfx] using hout
  · have hpos : 0 < ℓ (x - b) := lt_of_le_of_ne (hS hx) (Ne.symm hzero)
    have hhalf : halfSpace ℓ b ∈ 𝓝 x :=
      Filter.mem_of_superset
        ((isOpen_lt continuous_const (ℓ.continuous.comp (continuous_id.sub continuous_const))).mem_nhds hpos)
        (fun y hy => show 0 ≤ ℓ (y - b) from le_of_lt (show 0 < ℓ (y - b) from hy))
    have hstrict := (hf.contDiffAt hhalf).hasStrictFDerivAt' (hA.hasFDerivAt hhalf) one_ne_zero
    have hSn' : S ∈ 𝓝 x := by simpa only [nhdsWithin_eq_nhds.mpr hhalf] using hSn
    have himage := Filter.image_mem_map (m := f) hSn'
    rw [hstrict.map_nhds_eq_of_equiv] at himage
    exact mem_nhdsWithin_of_mem_nhds himage

/-- Actual relative openness of the image of a relative open set, with
openness derived from invertible differentials and the fixed boundary. -/
theorem isOpen_relative_image_of_boundary_fixed_derivative
    {f : E → E} (ℓ : E →L[ℝ] ℝ) (b : E) {S : Set E}
    (hS : S ⊆ halfSpace ℓ b)
    (hSo : IsOpen ((↑) ⁻¹' S : Set (halfSpace ℓ b)))
    (hf : ∀ x ∈ S, ContDiffWithinAt ℝ 1 f (halfSpace ℓ b) x)
    (hboundary : ∀ x ∈ S, ℓ (x - b) = 0 →
      ∀ᶠ y in 𝓝 x, ℓ (y - b) = 0 → f y = y)
    (hinv : ∀ x ∈ S, ∃ A : E ≃L[ℝ] E,
      HasFDerivWithinAt f (A : E →L[ℝ] E) (halfSpace ℓ b) x ∧
      (ℓ (x - b) = 0 → ∃ v : E, 0 < ℓ v ∧ 0 < ℓ (A.symm v))) :
    IsOpen ((↑) ⁻¹' (f '' S) : Set (halfSpace ℓ b)) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨x, hx, hxy⟩ := hy
  have hSn : S ∈ 𝓝[halfSpace ℓ b] x :=
    preimage_coe_mem_nhds_subtype.mp
      (hSo.mem_nhds (show (⟨x, hS hx⟩ : halfSpace ℓ b) ∈ (↑) ⁻¹' S from hx))
  obtain ⟨A, hA, hdir⟩ := hinv x hx
  apply preimage_coe_mem_nhds_subtype.mpr
  rw [← hxy]
  exact image_mem_nhdsWithin_of_boundary_fixed_derivative ℓ b hS hx hSn
    (hf x hx) A hA (hboundary x hx) hdir

end ExtendibilityPaper.Geometry.HalfSpaceLocalInverse

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_inverse_near_fixed_boundary,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.image_mem_nhdsWithin_of_fixed_boundary,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.halfSpace_eq_of_zero_depth,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.image_mem_nhdsWithin_of_boundary_fixed_derivative,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.isOpen_relative_image_of_boundary_fixed_derivative] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
