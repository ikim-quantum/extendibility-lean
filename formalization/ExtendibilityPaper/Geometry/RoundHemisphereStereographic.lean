import ExtendibilityPaper.Geometry.RoundHemisphereBall

/-!
# Smooth rational disk parametrizations of closed round hemispheres

The inverse stereographic formula is smooth on the whole horizontal plane,
including the boundary of its closed unit disk. Its actual derivative is
injective because the explicit stereographic map is a smooth left inverse.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff InnerProductSpace Manifold

namespace ExtendibilityPaper.Geometry.RoundBall

section General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rational inverse extends smoothly over the entire horizontal plane. -/
def inverseStereo (n : E) (v : normalHyperplane n) : E :=
  (1+‖v‖^2)⁻¹ • ((2:ℝ) • (v:E) + (1-‖v‖^2) • n)

/-- Stereographic projection from the opposite pole, normalized to the unit disk. -/
def hemisphereStereo (n : E) (hn : ‖n‖ = 1) (x : E) : normalHyperplane n :=
  (1+⟪n,x⟫_ℝ)⁻¹ • projectionToHyperplane n hn x

theorem contDiff_inverseStereo (n : E) : ContDiff ℝ ∞ (inverseStereo n) := by
  have hd : ContDiff ℝ ∞ (fun v : normalHyperplane n => 1+‖v‖^2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  exact (hd.inv (fun v => ne_of_gt (by positivity))).smul
    (((normalHyperplane n).subtypeL.contDiff.const_smul (2:ℝ)).add
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).smul contDiff_const))

theorem contDiffOn_hemisphereStereo (n : E) (hn : ‖n‖ = 1) :
    ContDiffOn ℝ ∞ (hemisphereStereo n hn) {x | 1+⟪n,x⟫_ℝ ≠ 0} := by
  exact ((contDiff_const.add (innerSL ℝ n).contDiff).contDiffOn.inv (fun _ hx => hx)).smul
    (projectionToHyperplane n hn).contDiff.contDiffOn

theorem inverseStereo_inner (n : E) (hn : ‖n‖ = 1) (v : normalHyperplane n) :
    ⟪n,inverseStereo n v⟫_ℝ = (1-‖v‖^2)/(1+‖v‖^2) := by
  have hv : ⟪n,(v:E)⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  simp only [inverseStereo,inner_smul_right,inner_add_right,hv,mul_zero,
    real_inner_self_eq_norm_sq,hn,one_pow,mul_one,zero_add]
  ring

theorem inverseStereo_denom (n : E) (hn : ‖n‖ = 1) (v : normalHyperplane n) :
    1+⟪n,inverseStereo n v⟫_ℝ = 2/(1+‖v‖^2) := by
  rw [inverseStereo_inner n hn]
  have hd : 1+‖v‖^2 ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

theorem inverseStereo_norm (n : E) (hn : ‖n‖ = 1) (v : normalHyperplane n) :
    ‖inverseStereo n v‖ = 1 := by
  have hv : ⟪(v:E),n⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property
  have hd : 1+‖v‖^2 ≠ 0 := ne_of_gt (by positivity)
  have hsq : ‖inverseStereo n v‖^2 = 1 := by
    simp only [inverseStereo,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      norm_add_sq_real,real_inner_smul_left,inner_smul_right,hv,mul_zero,
      add_zero,hn,mul_one,Submodule.norm_coe]
    field_simp
    ring
  nlinarith [norm_nonneg (inverseStereo n v)]

private theorem projection_normal (n : E) (hn : ‖n‖ = 1) :
    projectionToHyperplane n hn n = 0 := by
  apply Subtype.ext
  simp [coe_projectionToHyperplane,horizontalProjection_apply,hn]

private theorem projection_horizontal (n : E) (hn : ‖n‖ = 1) (v : normalHyperplane n) :
    projectionToHyperplane n hn (v:E) = v := by
  simpa only [normalFrame_apply,zero_smul,add_zero] using
    projectionToHyperplane_normalFrame n hn (v,0)

theorem projection_inverseStereo (n : E) (hn : ‖n‖ = 1) (v : normalHyperplane n) :
    projectionToHyperplane n hn (inverseStereo n v) = (2/(1+‖v‖^2)) • v := by
  simp only [inverseStereo,map_smul,map_add,projection_horizontal,projection_normal,
    smul_zero,add_zero,smul_smul]
  congr 1
  ring

/-- The actual smooth inverse has a globally defined rational left inverse. -/
theorem hemisphereStereo_inverseStereo (n : E) (hn : ‖n‖ = 1) (v : normalHyperplane n) :
    hemisphereStereo n hn (inverseStereo n v) = v := by
  have hd : 2/(1+‖v‖^2) ≠ 0 := div_ne_zero (by norm_num) (ne_of_gt (by positivity))
  rw [hemisphereStereo,inverseStereo_denom n hn,projection_inverseStereo n hn,
    smul_smul,inv_mul_cancel₀ hd,one_smul]

/-- Every differential of the explicit rational inverse is injective. -/
theorem fderiv_inverseStereo_injective (n : E) (hn : ‖n‖ = 1)
    (v : normalHyperplane n) : Function.Injective (fderiv ℝ (inverseStereo n) v) := by
  have hd : 1+⟪n,inverseStereo n v⟫_ℝ ≠ 0 := by
    rw [inverseStereo_denom n hn]
    exact div_ne_zero (by norm_num) (ne_of_gt (by positivity))
  have hopen : IsOpen {x : E | 1+⟪n,x⟫_ℝ ≠ 0} :=
    isClosed_eq (continuous_const.add (innerSL ℝ n).continuous) continuous_const |>.isOpen_compl
  have hs := ((contDiffOn_hemisphereStereo n hn _ hd).contDiffAt
    (hopen.mem_nhds hd)).differentiableAt (by simp)
  have hi := (contDiff_inverseStereo n).differentiable (by simp) v
  have he : hemisphereStereo n hn ∘ inverseStereo n = id :=
    funext (hemisphereStereo_inverseStereo n hn)
  have hcomp := (hs.hasFDerivAt.comp v hi.hasFDerivAt).fderiv
  rw [he,fderiv_id] at hcomp
  intro u w huw
  have h := congrArg (fderiv ℝ (hemisphereStereo n hn) (inverseStereo n v)) huw
  simpa only [← ContinuousLinearMap.comp_apply,← hcomp,ContinuousLinearMap.id_apply] using h

/-- Every unit-sphere point in the closed northern hemisphere is reconstructed
by the explicit rational inverse. -/
theorem inverseStereo_hemisphereStereo (n : E) (hn : ‖n‖ = 1) {x : E}
    (hx : ‖x‖ = 1) (hxpos : 0 ≤ ⟪n,x⟫_ℝ) :
    inverseStereo n (hemisphereStereo n hn x) = x := by
  let v := projectionToHyperplane n hn x
  let h := ⟪n,x⟫_ℝ
  have hd : 0 < 1+h := by dsimp [h]; linarith
  have horth : ⟪(v:E),n⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property
  have hdecomp : (v:E) + h • n = x := (normalFrame n hn).apply_symm_apply x
  have hnorm := congrArg (fun z => ‖z‖^2) hdecomp
  simp only [norm_add_sq_real,inner_smul_right,horth,mul_zero,add_zero,
    norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs,Submodule.norm_coe,hx] at hnorm
  have hq : ‖hemisphereStereo n hn x‖^2 = (1-h)/(1+h) := by
    simp only [hemisphereStereo,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    change ((1+h)⁻¹)^2 * ‖v‖^2 = (1-h)/(1+h)
    field_simp
    nlinarith
  have hc₁ : (1+‖hemisphereStereo n hn x‖^2)⁻¹ * 2 * (1+h)⁻¹ = 1 := by
    rw [hq]
    field_simp
    ring
  have hc₂ : (1+‖hemisphereStereo n hn x‖^2)⁻¹ *
      (1-‖hemisphereStereo n hn x‖^2) = h := by
    rw [hq]
    field_simp
    ring
  rw [inverseStereo]
  change (1+‖hemisphereStereo n hn x‖^2)⁻¹ •
    ((2:ℝ) • ((1+h)⁻¹ • (v:E)) + (1-‖hemisphereStereo n hn x‖^2) • n) = x
  simp only [smul_add,smul_smul,← mul_assoc,hc₁,hc₂,one_smul]
  exact hdecomp

theorem norm_hemisphereStereo_le_one (n : E) (hn : ‖n‖ = 1) {x : E}
    (hx : ‖x‖ = 1) (hxpos : 0 ≤ ⟪n,x⟫_ℝ) : ‖hemisphereStereo n hn x‖ ≤ 1 := by
  have hd : 0 < 1+⟪n,x⟫_ℝ := by linarith
  have hi : (1+⟪n,x⟫_ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hd).mpr (by linarith)
  calc
    ‖hemisphereStereo n hn x‖ = (1+⟪n,x⟫_ℝ)⁻¹ * ‖projectionToHyperplane n hn x‖ := by
      rw [hemisphereStereo,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    _ ≤ 1 * ‖projectionToHyperplane n hn x‖ :=
      mul_le_mul_of_nonneg_right hi (norm_nonneg _)
    _ ≤ 1 := by simpa only [one_mul,hx] using projectionToHyperplane_norm_le n hn x

theorem inverseStereo_inner_nonneg (n : E) (hn : ‖n‖ = 1) {v : normalHyperplane n}
    (hv : ‖v‖ ≤ 1) : 0 ≤ ⟪n,inverseStereo n v⟫_ℝ := by
  rw [inverseStereo_inner n hn]
  apply div_nonneg _ (by positivity)
  nlinarith [norm_nonneg v]

end General

variable {d : ℕ}

/-- Rational projection from the actual closed hemisphere to its closed disk. -/
def rationalHemisphereProjection (n : Ambient d) (hn : ‖n‖ = 1)
    (x : ClosedHemisphere n) : closedBall (0 : normalHyperplane n) 1 :=
  ⟨hemisphereStereo n hn x.val.val,mem_closedBall_zero_iff.mpr
    (norm_hemisphereStereo_le_one n hn (mem_sphere_zero_iff_norm.mp x.val.property) x.property)⟩

/-- The rational inverse restricted to the disk, as a point of the actual hemisphere. -/
def rationalHemisphereLift (n : Ambient d) (hn : ‖n‖ = 1)
    (v : closedBall (0 : normalHyperplane n) 1) : ClosedHemisphere n :=
  ⟨⟨inverseStereo n v.val,mem_sphere_zero_iff_norm.mpr (inverseStereo_norm n hn v.val)⟩,
    inverseStereo_inner_nonneg n hn (mem_closedBall_zero_iff.mp v.property)⟩

/-- A concrete hemisphere homeomorphism whose inverse has a globally smooth
ambient extension, even at the disk boundary. -/
def rationalHemisphereHomeomorph (n : Ambient d) (hn : ‖n‖ = 1) :
    ClosedHemisphere n ≃ₜ closedBall (0 : normalHyperplane n) 1 where
  toFun := rationalHemisphereProjection n hn
  invFun := rationalHemisphereLift n hn
  left_inv x := Subtype.ext (Subtype.ext (inverseStereo_hemisphereStereo n hn
    (mem_sphere_zero_iff_norm.mp x.val.property) x.property))
  right_inv v := Subtype.ext (hemisphereStereo_inverseStereo n hn v.val)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((contDiffOn_hemisphereStereo n hn).continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (by
        intro x
        exact ne_of_gt (by have := x.property; change 0 ≤ ⟪n,x.val.val⟫_ℝ at this; linarith)))
  continuous_invFun := (((contDiff_inverseStereo n).continuous.comp
    continuous_subtype_val).subtype_mk _).subtype_mk _

@[simp] theorem rationalHemisphereHomeomorph_apply (n : Ambient d) (hn : ‖n‖ = 1)
    (x : ClosedHemisphere n) :
    (rationalHemisphereHomeomorph n hn x).val.val =
      (1+⟪n,x.val.val⟫_ℝ)⁻¹ • (x.val.val-⟪n,x.val.val⟫_ℝ • n) := rfl

@[simp] theorem rationalHemisphereHomeomorph_symm_apply (n : Ambient d) (hn : ‖n‖ = 1)
    (v : closedBall (0 : normalHyperplane n) 1) :
    ((rationalHemisphereHomeomorph n hn).symm v).val.val = inverseStereo n v.val := rfl

private theorem rational_upper_eq (i : Fin d) :
    upperHemisphere i = {x : Boundary d | 0 ≤ ⟪EuclideanSpace.single i 1,x.val⟫_ℝ} := by
  ext x
  simp [upperHemisphere,EuclideanSpace.inner_single_left]

private theorem rational_lower_eq (i : Fin d) :
    lowerHemisphere i = {x : Boundary d | 0 ≤ ⟪-EuclideanSpace.single i 1,x.val⟫_ℝ} := by
  ext x
  simp [lowerHemisphere,EuclideanSpace.inner_single_left]

def upperHemisphereRationalHomeomorph (i : Fin d) :
    upperHemisphere i ≃ₜ closedBall (0 : coordinateHyperplane i) 1 :=
  (Homeomorph.setCongr (rational_upper_eq i)).trans
    (rationalHemisphereHomeomorph (EuclideanSpace.single i 1) (by simp))

def lowerHemisphereRationalHomeomorph (i : Fin d) :
    lowerHemisphere i ≃ₜ closedBall (0 : coordinateHyperplane i) 1 :=
  ((Homeomorph.setCongr (rational_lower_eq i)).trans
    (rationalHemisphereHomeomorph (-EuclideanSpace.single i 1) (by simp))).trans
      (normalHyperplaneNegBallHomeomorph (EuclideanSpace.single i 1))

@[simp] theorem upperHemisphereRationalHomeomorph_apply (i : Fin d) (x : upperHemisphere i) :
    (upperHemisphereRationalHomeomorph i x).val.val =
      (1+x.val.val i)⁻¹ • (x.val.val-x.val.val i • EuclideanSpace.single i 1) := by
  change (1+⟪EuclideanSpace.single i 1,x.val.val⟫_ℝ)⁻¹ •
    (x.val.val-⟪EuclideanSpace.single i 1,x.val.val⟫_ℝ • EuclideanSpace.single i 1) = _
  simp [EuclideanSpace.inner_single_left]

@[simp] theorem lowerHemisphereRationalHomeomorph_apply (i : Fin d) (x : lowerHemisphere i) :
    (lowerHemisphereRationalHomeomorph i x).val.val =
      (1-x.val.val i)⁻¹ • (x.val.val-x.val.val i • EuclideanSpace.single i 1) := by
  change (1+⟪-EuclideanSpace.single i 1,x.val.val⟫_ℝ)⁻¹ •
    (x.val.val-⟪-EuclideanSpace.single i 1,x.val.val⟫_ℝ • (-EuclideanSpace.single i 1)) = _
  simp [EuclideanSpace.inner_single_left,sub_eq_add_neg]

@[simp] theorem upperHemisphereRationalHomeomorph_symm_apply (i : Fin d)
    (v : closedBall (0 : coordinateHyperplane i) 1) :
    ((upperHemisphereRationalHomeomorph i).symm v).val.val =
      (1+‖v.val‖^2)⁻¹ • ((2:ℝ) • (v.val:Ambient d) +
        (1-‖v.val‖^2) • EuclideanSpace.single i 1) := rfl

@[simp] theorem lowerHemisphereRationalHomeomorph_symm_apply (i : Fin d)
    (v : closedBall (0 : coordinateHyperplane i) 1) :
    ((lowerHemisphereRationalHomeomorph i).symm v).val.val =
      (1+‖v.val‖^2)⁻¹ • ((2:ℝ) • (v.val:Ambient d) -
        (1-‖v.val‖^2) • EuclideanSpace.single i 1) := by
  change (1+‖v.val‖^2)⁻¹ • ((2:ℝ) • (v.val:Ambient d) +
    (1-‖v.val‖^2) • (-EuclideanSpace.single i 1)) = _
  simp only [smul_neg,sub_eq_add_neg]

/-- The globally smooth rational formula, with its actual sphere codomain. -/
def inverseStereoSphere (n : Ambient d) (hn : ‖n‖ = 1)
    (v : normalHyperplane n) : Boundary d :=
  ⟨inverseStereo n v,mem_sphere_zero_iff_norm.mpr (inverseStereo_norm n hn v)⟩

variable [NeZero d]

theorem contMDiff_inverseStereoSphere (n : Ambient d) (hn : ‖n‖ = 1) :
    ContMDiff 𝓘(ℝ,normalHyperplane n) (𝓡 (d-1)) ∞ (inverseStereoSphere n hn) :=
  (contDiff_inverseStereo n).contMDiff.codRestrict_sphere
    (fun v => mem_sphere_zero_iff_norm.mpr (inverseStereo_norm n hn v))

/-- The sphere-valued parametrization also has injective actual differential. -/
theorem mfderiv_inverseStereoSphere_injective (n : Ambient d) (hn : ‖n‖ = 1)
    (v : normalHyperplane n) :
    Function.Injective (mfderiv 𝓘(ℝ,normalHyperplane n) (𝓡 (d-1))
      (inverseStereoSphere n hn) v) := by
  have hp := (contMDiff_inverseStereoSphere n hn).mdifferentiableAt (x := v) (by simp)
  have hc := mfderiv_comp v
    ((contMDiff_boundary_coe d).mdifferentiableAt (x := inverseStereoSphere n hn v) (by simp)) hp
  change mfderiv 𝓘(ℝ,normalHyperplane n) (𝓡 d) (inverseStereo n) v = _ at hc
  have hbase : Function.Injective
      (mfderiv 𝓘(ℝ,normalHyperplane n) (𝓡 d) (inverseStereo n) v) := by
    rw [mfderiv_eq_fderiv]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (inverseStereo n v)).symm.injective.comp
      ((fderiv_inverseStereo_injective n hn v).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) v).injective)
  rw [hc] at hbase
  intro u w huw
  apply hbase
  exact congrArg (mfderiv (𝓡 (d-1)) (𝓡 d)
    (fun x : Boundary d => x.val) (inverseStereoSphere n hn v)) huw

end ExtendibilityPaper.Geometry.RoundBall

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- A genuine smooth ambient parametrization through the actual embedded boundary. -/
def stereographicBoundaryParam (n : Ambient d) (hn : ‖n‖ = 1) : normalHyperplane n → Ambient d :=
  fun v => F.boundaryMap (inverseStereoSphere n hn v)

theorem contDiff_stereographicBoundaryParam (n : Ambient d) (hn : ‖n‖ = 1) :
    ContDiff ℝ ∞ (F.stereographicBoundaryParam n hn) :=
  contMDiff_iff_contDiff.mp
    (F.boundaryMap.contMDiff.comp (contMDiff_inverseStereoSphere n hn))

theorem fderiv_stereographicBoundaryParam_injective (n : Ambient d) (hn : ‖n‖ = 1)
    (v : normalHyperplane n) :
    Function.Injective (fderiv ℝ (F.stereographicBoundaryParam n hn) v) := by
  have hc := mfderiv_comp v
    (F.boundaryMap.contMDiff.mdifferentiableAt (x := inverseStereoSphere n hn v) (by simp))
    ((contMDiff_inverseStereoSphere n hn).mdifferentiableAt (x := v) (by simp))
  change mfderiv 𝓘(ℝ,normalHyperplane n) (𝓡 d) (F.stereographicBoundaryParam n hn) v = _ at hc
  have hbase : Function.Injective
      (mfderiv 𝓘(ℝ,normalHyperplane n) (𝓡 d) (F.stereographicBoundaryParam n hn) v) := by
    rw [hc]
    exact (F.toImmersedRegion.boundaryDerivative_injective (inverseStereoSphere n hn v)).comp
      (mfderiv_inverseStereoSphere_injective n hn v)
  rw [mfderiv_eq_fderiv] at hbase
  let A := NormedSpace.fromTangentSpace (𝕜 := ℝ) v
  let B := NormedSpace.fromTangentSpace (𝕜 := ℝ) (F.stereographicBoundaryParam n hn v)
  intro u w huw
  apply A.symm.injective
  apply hbase
  change B.symm (fderiv ℝ (F.stereographicBoundaryParam n hn) v (A (A.symm u))) =
    B.symm (fderiv ℝ (F.stereographicBoundaryParam n hn) v (A (A.symm w)))
  rw [A.apply_symm_apply,A.apply_symm_apply,huw]
/-- The actual embedded boundary parametrization is globally injective. -/
theorem stereographicBoundaryParam_injective (n : Ambient d) (hn : ‖n‖ = 1) :
    Function.Injective (F.stereographicBoundaryParam n hn) := by
  intro v w hvw
  have hs := F.boundaryMap_injective hvw
  have h := congrArg (fun x : Boundary d => hemisphereStereo n hn x.val) hs
  simpa only [inverseStereoSphere,hemisphereStereo_inverseStereo] using h

/-- The closed disk has exactly the intended physical hemisphere image. -/
theorem image_stereographicBoundaryParam_closedBall (n : Ambient d) (hn : ‖n‖ = 1) :
    F.stereographicBoundaryParam n hn '' closedBall (0 : normalHyperplane n) 1 =
      F.boundaryMap '' {x : Boundary d | 0 ≤ ⟪n,x.val⟫_ℝ} := by
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨inverseStereoSphere n hn v,
      inverseStereo_inner_nonneg n hn (mem_closedBall_zero_iff.mp hv),rfl⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨hemisphereStereo n hn x.val,mem_closedBall_zero_iff.mpr
      (norm_hemisphereStereo_le_one n hn (mem_sphere_zero_iff_norm.mp x.property) hx),?_⟩
    apply congrArg F.boundaryMap
    apply Subtype.ext
    exact inverseStereo_hemisphereStereo n hn (mem_sphere_zero_iff_norm.mp x.property) hx

/-- The restriction is an actual closed embedding of the compact disk. -/
theorem stereographicBoundaryParam_closedBall_isClosedEmbedding
    (n : Ambient d) (hn : ‖n‖ = 1) :
    IsClosedEmbedding (fun v : closedBall (0 : normalHyperplane n) 1 =>
      F.stereographicBoundaryParam n hn v.val) := by
  let : CompactSpace (closedBall (0 : normalHyperplane n) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact ((F.contDiff_stereographicBoundaryParam n hn).continuous.comp
    continuous_subtype_val).isClosedEmbedding
      ((F.stereographicBoundaryParam_injective n hn).comp Subtype.val_injective)

def upperPatchRationalHomeomorph (i : Fin d) :
    F.upperPatch i ≃ₜ closedBall (0 : coordinateHyperplane i) 1 :=
  (F.upperHemispherePatchHomeomorph i).symm.trans (upperHemisphereRationalHomeomorph i)

def lowerPatchRationalHomeomorph (i : Fin d) :
    F.lowerPatch i ≃ₜ closedBall (0 : coordinateHyperplane i) 1 :=
  (F.lowerHemispherePatchHomeomorph i).symm.trans (lowerHemisphereRationalHomeomorph i)

@[simp] theorem upperPatchRationalHomeomorph_symm_apply (i : Fin d)
    (v : closedBall (0 : coordinateHyperplane i) 1) :
    ((F.upperPatchRationalHomeomorph i).symm v).val =
      F.stereographicBoundaryParam (EuclideanSpace.single i 1) (by simp) v.val := rfl

@[simp] theorem lowerPatchRationalHomeomorph_symm_apply (i : Fin d)
    (v : closedBall (0 : coordinateHyperplane i) 1) :
    ((F.lowerPatchRationalHomeomorph i).symm v).val =
      F.stereographicBoundaryParam (-EuclideanSpace.single i 1) (by simp)
        ((normalHyperplaneNegBallHomeomorph (EuclideanSpace.single i 1)).symm v).val := rfl

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundBall.inverseStereo,
      ``ExtendibilityPaper.Geometry.RoundBall.hemisphereStereo,
      ``ExtendibilityPaper.Geometry.RoundBall.contDiff_inverseStereo,
      ``ExtendibilityPaper.Geometry.RoundBall.contDiffOn_hemisphereStereo,
      ``ExtendibilityPaper.Geometry.RoundBall.inverseStereo_inner,
      ``ExtendibilityPaper.Geometry.RoundBall.inverseStereo_denom,
      ``ExtendibilityPaper.Geometry.RoundBall.inverseStereo_norm,
      ``ExtendibilityPaper.Geometry.RoundBall.projection_inverseStereo,
      ``ExtendibilityPaper.Geometry.RoundBall.hemisphereStereo_inverseStereo,
      ``ExtendibilityPaper.Geometry.RoundBall.fderiv_inverseStereo_injective,
      ``ExtendibilityPaper.Geometry.RoundBall.inverseStereo_hemisphereStereo,
      ``ExtendibilityPaper.Geometry.RoundBall.norm_hemisphereStereo_le_one,
      ``ExtendibilityPaper.Geometry.RoundBall.inverseStereo_inner_nonneg,
      ``ExtendibilityPaper.Geometry.RoundBall.rationalHemisphereProjection,
      ``ExtendibilityPaper.Geometry.RoundBall.rationalHemisphereLift,
      ``ExtendibilityPaper.Geometry.RoundBall.rationalHemisphereHomeomorph,
      ``ExtendibilityPaper.Geometry.RoundBall.rationalHemisphereHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.RoundBall.rationalHemisphereHomeomorph_symm_apply,
      ``ExtendibilityPaper.Geometry.RoundBall.upperHemisphereRationalHomeomorph,
      ``ExtendibilityPaper.Geometry.RoundBall.lowerHemisphereRationalHomeomorph,
      ``ExtendibilityPaper.Geometry.RoundBall.upperHemisphereRationalHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.RoundBall.lowerHemisphereRationalHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.RoundBall.upperHemisphereRationalHomeomorph_symm_apply,
      ``ExtendibilityPaper.Geometry.RoundBall.lowerHemisphereRationalHomeomorph_symm_apply,
      ``ExtendibilityPaper.Geometry.RoundBall.inverseStereoSphere,
      ``ExtendibilityPaper.Geometry.RoundBall.contMDiff_inverseStereoSphere,
      ``ExtendibilityPaper.Geometry.RoundBall.mfderiv_inverseStereoSphere_injective,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicBoundaryParam,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_stereographicBoundaryParam,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_stereographicBoundaryParam_injective,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicBoundaryParam_injective,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.image_stereographicBoundaryParam_closedBall,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicBoundaryParam_closedBall_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperPatchRationalHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerPatchRationalHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperPatchRationalHomeomorph_symm_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerPatchRationalHomeomorph_symm_apply] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
