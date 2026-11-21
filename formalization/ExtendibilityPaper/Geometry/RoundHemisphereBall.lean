import ExtendibilityPaper.Geometry.RoundBallHemispheres
import ExtendibilityPaper.Geometry.RoundBallGraphEstimates
import ExtendibilityPaper.Geometry.TameGrowthNormalFrame
import ExtendibilityPaper.Geometry.TameGrowthHorizontalCoordinates
import ExtendibilityPaper.Geometry.SmoothDiskRecipe

/-!
# Explicit ball coordinates for the actual closed hemispheres

Orthogonal projection identifies a closed unit hemisphere with the closed
unit ball of its coordinate hyperplane. The inverse is the genuine square-root
graph, including its equator. The construction also applies in dimension one,
where the hyperplane ball and each hemisphere are singletons.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace

namespace ExtendibilityPaper.Geometry.RoundBall

variable {d : ℕ}

abbrev ClosedHemisphere (n : Ambient d) :=
  {x : Boundary d | 0 ≤ ⟪n,x.val⟫_ℝ}

/-- The square-root graph as an actual point of the closed hemisphere. -/
def hemisphereBallLift (n : Ambient d) (hn : ‖n‖ = 1)
    (v : closedBall (0 : normalHyperplane n) 1) : ClosedHemisphere n := by
  let x := normalFrame n hn (v.val,RoundBallGraph.capRoot 1 v.val)
  have hx : ‖x‖ = 1 := RoundBallGraph.spherePoint_norm (by norm_num)
    (normalHyperplane n).subtypeₗᵢ hn
    (fun w => Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property)
    (mem_closedBall_zero_iff.mp v.property)
  exact ⟨⟨x,mem_sphere_zero_iff_norm.mpr hx⟩, by
    change 0 ≤ ⟪n,normalFrame n hn (v.val,RoundBallGraph.capRoot 1 v.val)⟫_ℝ
    rw [inner_normalFrame]
    exact RoundBallGraph.capRoot_nonneg _ _⟩

@[simp] theorem hemisphereBallLift_coe (n : Ambient d) (hn : ‖n‖ = 1)
    (v : closedBall (0 : normalHyperplane n) 1) :
    (hemisphereBallLift n hn v).val.val =
      (v.val : Ambient d) + Real.sqrt (1-‖v.val‖^2) • n := by
  change (v.val : Ambient d) + RoundBallGraph.capRoot 1 v.val • n = _
  simp only [RoundBallGraph.capRoot,one_pow]

/-- Projection drops the normal coordinate and lands in the actual closed ball. -/
def hemisphereBallProjection (n : Ambient d) (hn : ‖n‖ = 1)
    (x : ClosedHemisphere n) : closedBall (0 : normalHyperplane n) 1 :=
  ⟨projectionToHyperplane n hn x.val.val, mem_closedBall_zero_iff.mpr
    ((projectionToHyperplane_norm_le n hn x.val.val).trans_eq
      (mem_sphere_zero_iff_norm.mp x.val.property))⟩

theorem hemisphereBallProjection_lift (n : Ambient d) (hn : ‖n‖ = 1)
    (v : closedBall (0 : normalHyperplane n) 1) :
    hemisphereBallProjection n hn (hemisphereBallLift n hn v) = v := by
  apply Subtype.ext
  exact projectionToHyperplane_normalFrame n hn _

theorem hemisphereBallLift_projection (n : Ambient d) (hn : ‖n‖ = 1)
    (x : ClosedHemisphere n) :
    hemisphereBallLift n hn (hemisphereBallProjection n hn x) = x := by
  let v := projectionToHyperplane n hn x.val.val
  have hv : ‖v‖ ≤ 1 := (projectionToHyperplane_norm_le n hn x.val.val).trans_eq
    (mem_sphere_zero_iff_norm.mp x.val.property)
  have hsq := RoundBallGraph.capRoot_sq (by norm_num : (0:ℝ) ≤ 1) hv
  have horth : ⟪(v : Ambient d),n⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property
  have hdecomp : (v : Ambient d) + ⟪n,x.val.val⟫_ℝ • n = x.val.val :=
    (normalFrame n hn).apply_symm_apply x.val.val
  have hnorm := congrArg (fun z => ‖z‖^2) hdecomp
  simp only [norm_add_sq_real,inner_smul_right,horth,mul_zero,add_zero,
    norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs,Submodule.norm_coe,
    mem_sphere_zero_iff_norm.mp x.val.property] at hnorm
  have hxpos : 0 ≤ ⟪n,x.val.val⟫_ℝ := x.property
  have hroot : RoundBallGraph.capRoot 1 v = ⟪n,x.val.val⟫_ℝ := by
    nlinarith [RoundBallGraph.capRoot_nonneg 1 v]
  apply Subtype.ext
  apply Subtype.ext
  change normalFrame n hn (v,RoundBallGraph.capRoot 1 v) = x.val.val
  rw [hroot]
  exact hdecomp

/-- A genuine hemisphere-to-ball homeomorphism, with no topology certificate
assumed. Both directions are given by explicit continuous formulas. -/
def closedHemisphereBallHomeomorph (n : Ambient d) (hn : ‖n‖ = 1) :
    ClosedHemisphere n ≃ₜ closedBall (0 : normalHyperplane n) 1 where
  toFun := hemisphereBallProjection n hn
  invFun := hemisphereBallLift n hn
  left_inv := hemisphereBallLift_projection n hn
  right_inv := hemisphereBallProjection_lift n hn
  continuous_toFun := ((projectionToHyperplane n hn).continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    change Continuous (fun v : closedBall (0 : normalHyperplane n) 1 =>
      (v.val : Ambient d) + RoundBallGraph.capRoot 1 v.val • n)
    exact (continuous_subtype_val.comp continuous_subtype_val).add
      ((Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_subtype_val.norm.pow 2))).smul continuous_const)

/-- This orthogonal hyperplane is literally the vanishing-coordinate plane. -/
abbrev coordinateHyperplane (i : Fin d) : Submodule ℝ (Ambient d) :=
  normalHyperplane (EuclideanSpace.single i 1)

@[simp] theorem mem_coordinateHyperplane (i : Fin d) (v : Ambient d) :
    v ∈ coordinateHyperplane i ↔ v i = 0 := by
  change v ∈ (ℝ ∙ EuclideanSpace.single i 1)ᗮ ↔ v i = 0
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [EuclideanSpace.inner_single_left]

private theorem normalHyperplane_neg_eq (n : Ambient d) :
    normalHyperplane (-n) = normalHyperplane n := by
  ext v
  simp only [normalHyperplane,Submodule.mem_orthogonal_singleton_iff_inner_right,
    inner_neg_left,neg_eq_zero]

/-- Changing the normal's sign leaves the closed horizontal ball unchanged. -/
def normalHyperplaneNegBallHomeomorph (n : Ambient d) :
    closedBall (0 : normalHyperplane (-n)) 1 ≃ₜ closedBall (0 : normalHyperplane n) 1 where
  toFun v := ⟨⟨v.val.val,(normalHyperplane_neg_eq n) ▸ v.val.property⟩,v.property⟩
  invFun v := ⟨⟨v.val.val,(normalHyperplane_neg_eq n).symm ▸ v.val.property⟩,v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

private theorem upperHemisphere_eq_inner (i : Fin d) :
    upperHemisphere i = {x : Boundary d | 0 ≤ ⟪EuclideanSpace.single i 1,x.val⟫_ℝ} := by
  ext x
  simp [upperHemisphere,EuclideanSpace.inner_single_left]

private theorem lowerHemisphere_eq_inner (i : Fin d) :
    lowerHemisphere i = {x : Boundary d | 0 ≤ ⟪-EuclideanSpace.single i 1,x.val⟫_ℝ} := by
  ext x
  simp [lowerHemisphere,EuclideanSpace.inner_single_left]

/-- The upper closed coordinate hemisphere is the actual closed horizontal ball. -/
def upperHemisphereBallHomeomorph (i : Fin d) :
    upperHemisphere i ≃ₜ closedBall (0 : coordinateHyperplane i) 1 :=
  (Homeomorph.setCongr (upperHemisphere_eq_inner i)).trans
    (closedHemisphereBallHomeomorph (EuclideanSpace.single i 1) (by simp))

/-- The lower hemisphere uses the same horizontal ball and the negative root. -/
def lowerHemisphereBallHomeomorph (i : Fin d) :
    lowerHemisphere i ≃ₜ closedBall (0 : coordinateHyperplane i) 1 :=
  ((Homeomorph.setCongr (lowerHemisphere_eq_inner i)).trans
    (closedHemisphereBallHomeomorph (-EuclideanSpace.single i 1) (by simp))).trans
      (normalHyperplaneNegBallHomeomorph (EuclideanSpace.single i 1))

@[simp] theorem upperHemisphereBallHomeomorph_apply (i : Fin d) (x : upperHemisphere i) :
    (upperHemisphereBallHomeomorph i x).val.val =
      x.val.val - x.val.val i • EuclideanSpace.single i 1 := by
  change (projectionToHyperplane (EuclideanSpace.single i 1) _ x.val.val : Ambient d) = _
  simp [coe_projectionToHyperplane,horizontalProjection_apply,EuclideanSpace.inner_single_left]

@[simp] theorem lowerHemisphereBallHomeomorph_apply (i : Fin d) (x : lowerHemisphere i) :
    (lowerHemisphereBallHomeomorph i x).val.val =
      x.val.val - x.val.val i • EuclideanSpace.single i 1 := by
  change (projectionToHyperplane (-EuclideanSpace.single i 1) (by simp) x.val.val : Ambient d) = _
  simp [coe_projectionToHyperplane,horizontalProjection_apply,EuclideanSpace.inner_single_left]

@[simp] theorem upperHemisphereBallHomeomorph_symm_apply (i : Fin d)
    (v : closedBall (0 : coordinateHyperplane i) 1) :
    ((upperHemisphereBallHomeomorph i).symm v).val.val =
      (v.val : Ambient d) + Real.sqrt (1-‖v.val‖^2) • EuclideanSpace.single i 1 := by
  exact hemisphereBallLift_coe _ _ v

@[simp] theorem lowerHemisphereBallHomeomorph_symm_apply (i : Fin d)
    (v : closedBall (0 : coordinateHyperplane i) 1) :
    ((lowerHemisphereBallHomeomorph i).symm v).val.val =
      (v.val : Ambient d) - Real.sqrt (1-‖v.val‖^2) • EuclideanSpace.single i 1 := by
  change (hemisphereBallLift (-EuclideanSpace.single i 1) (by simp)
    ((normalHyperplaneNegBallHomeomorph (EuclideanSpace.single i 1)).symm v)).val.val = _
  rw [hemisphereBallLift_coe]
  change (v.val : Ambient d) + Real.sqrt (1-‖v.val‖^2) • (-EuclideanSpace.single i 1) = _
  simp only [smul_neg,sub_eq_add_neg]

/-- The coordinate hyperplane ball has the actual fixed `(d-1)`-dimensional
Euclidean ball model, via a linear isometry. -/
def coordinateBallEuclideanHomeomorph (i : Fin d) :
    closedBall (0 : coordinateHyperplane i) 1 ≃ₜ closedBall (0 : Ambient (d-1)) 1 :=
  (normalHyperplaneCoordinates (EuclideanSpace.single i 1) (by simp)).toHomeomorph.subtype (by
    intro v
    simp only [mem_closedBall_zero_iff]
    change ‖v‖ ≤ 1 ↔ ‖normalHyperplaneCoordinates (EuclideanSpace.single i 1) (by simp) v‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map])

def upperHemisphereEuclideanBallHomeomorph (i : Fin d) :
    upperHemisphere i ≃ₜ closedBall (0 : Ambient (d-1)) 1 :=
  (upperHemisphereBallHomeomorph i).trans (coordinateBallEuclideanHomeomorph i)

def lowerHemisphereEuclideanBallHomeomorph (i : Fin d) :
    lowerHemisphere i ≃ₜ closedBall (0 : Ambient (d-1)) 1 :=
  (lowerHemisphereBallHomeomorph i).trans (coordinateBallEuclideanHomeomorph i)

end ExtendibilityPaper.Geometry.RoundBall

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- Restrict the actual embedding to the actual upper hemisphere. -/
def upperHemispherePatchHomeomorph : upperHemisphere i ≃ₜ F.upperPatch i := by
  let h : IsEmbedding (fun x : upperHemisphere i => F.boundaryMap x.val) :=
    F.isClosedEmbedding_boundaryMap.isEmbedding.comp IsEmbedding.subtypeVal
  exact h.toHomeomorph.trans (Homeomorph.setCongr (by
    change range (F.boundaryMap ∘ Subtype.val) = F.boundaryMap '' upperHemisphere i
    rw [Set.range_comp,Subtype.range_coe_subtype]
    rfl))

/-- Restrict the actual embedding to the actual lower hemisphere. -/
def lowerHemispherePatchHomeomorph : lowerHemisphere i ≃ₜ F.lowerPatch i := by
  let h : IsEmbedding (fun x : lowerHemisphere i => F.boundaryMap x.val) :=
    F.isClosedEmbedding_boundaryMap.isEmbedding.comp IsEmbedding.subtypeVal
  exact h.toHomeomorph.trans (Homeomorph.setCongr (by
    change range (F.boundaryMap ∘ Subtype.val) = F.boundaryMap '' lowerHemisphere i
    rw [Set.range_comp,Subtype.range_coe_subtype]
    rfl))

@[simp] theorem upperHemispherePatchHomeomorph_apply (x : upperHemisphere i) :
    (F.upperHemispherePatchHomeomorph i x).val = F.boundaryMap x.val := rfl

@[simp] theorem lowerHemispherePatchHomeomorph_apply (x : lowerHemisphere i) :
    (F.lowerHemispherePatchHomeomorph i x).val = F.boundaryMap x.val := rfl

/-- The physical upper patch has a proved closed-ball homeomorphism. -/
def upperPatchBallHomeomorph : F.upperPatch i ≃ₜ closedBall (0 : coordinateHyperplane i) 1 :=
  (F.upperHemispherePatchHomeomorph i).symm.trans (upperHemisphereBallHomeomorph i)

/-- The physical lower patch has a proved closed-ball homeomorphism. -/
def lowerPatchBallHomeomorph : F.lowerPatch i ≃ₜ closedBall (0 : coordinateHyperplane i) 1 :=
  (F.lowerHemispherePatchHomeomorph i).symm.trans (lowerHemisphereBallHomeomorph i)

@[simp] theorem upperPatchBallHomeomorph_symm_apply
    (v : closedBall (0 : coordinateHyperplane i) 1) :
    ((F.upperPatchBallHomeomorph i).symm v).val =
      F.boundaryMap ((upperHemisphereBallHomeomorph i).symm v).val := rfl

@[simp] theorem lowerPatchBallHomeomorph_symm_apply
    (v : closedBall (0 : coordinateHyperplane i) 1) :
    ((F.lowerPatchBallHomeomorph i).symm v).val =
      F.boundaryMap ((lowerHemisphereBallHomeomorph i).symm v).val := rfl

/-- Actual Euclidean closed-ball topology of the embedded upper patch. -/
def upperPatchEuclideanBallHomeomorph :
    F.upperPatch i ≃ₜ closedBall (0 : Ambient (d-1)) 1 :=
  (F.upperPatchBallHomeomorph i).trans (coordinateBallEuclideanHomeomorph i)

/-- Actual Euclidean closed-ball topology of the embedded lower patch. -/
def lowerPatchEuclideanBallHomeomorph :
    F.lowerPatch i ≃ₜ closedBall (0 : Ambient (d-1)) 1 :=
  (F.lowerPatchBallHomeomorph i).trans (coordinateBallEuclideanHomeomorph i)

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundBall.ClosedHemisphere,
      ``ExtendibilityPaper.Geometry.RoundBall.hemisphereBallLift,
      ``ExtendibilityPaper.Geometry.RoundBall.hemisphereBallLift_coe,
      ``ExtendibilityPaper.Geometry.RoundBall.hemisphereBallProjection,
      ``ExtendibilityPaper.Geometry.RoundBall.hemisphereBallProjection_lift,
      ``ExtendibilityPaper.Geometry.RoundBall.hemisphereBallLift_projection,
      ``ExtendibilityPaper.Geometry.RoundBall.closedHemisphereBallHomeomorph,
      ``ExtendibilityPaper.Geometry.RoundBall.coordinateHyperplane,
      ``ExtendibilityPaper.Geometry.RoundBall.mem_coordinateHyperplane,
      ``ExtendibilityPaper.Geometry.RoundBall.normalHyperplaneNegBallHomeomorph,
      ``ExtendibilityPaper.Geometry.RoundBall.upperHemisphereBallHomeomorph,
      ``ExtendibilityPaper.Geometry.RoundBall.lowerHemisphereBallHomeomorph,
      ``ExtendibilityPaper.Geometry.RoundBall.upperHemisphereBallHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.RoundBall.lowerHemisphereBallHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.RoundBall.upperHemisphereBallHomeomorph_symm_apply,
      ``ExtendibilityPaper.Geometry.RoundBall.lowerHemisphereBallHomeomorph_symm_apply,
      ``ExtendibilityPaper.Geometry.RoundBall.coordinateBallEuclideanHomeomorph,
      ``ExtendibilityPaper.Geometry.RoundBall.upperHemisphereEuclideanBallHomeomorph,
      ``ExtendibilityPaper.Geometry.RoundBall.lowerHemisphereEuclideanBallHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperHemispherePatchHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerHemispherePatchHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperHemispherePatchHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerHemispherePatchHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperPatchBallHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerPatchBallHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperPatchBallHomeomorph_symm_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerPatchBallHomeomorph_symm_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperPatchEuclideanBallHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerPatchEuclideanBallHomeomorph] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
