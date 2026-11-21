import ExtendibilityPaper.Geometry.RoundBallTameSphere
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! # A change of chart model by linear ambient coordinates

The product half-space model is converted by an actual homeomorphism of
chart models, with a continuous linear change of ambient coordinates.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ProductHalfSpaceModel

section ChangeModel
variable {E E' H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M]
  [ChartedSpace H M]

/-- Postcompose every chart with a genuine change of model homeomorphism. -/
@[instance_reducible] def changeCharts (h : H ≃ₜ H') : ChartedSpace H' M where
  atlas := (fun c : OpenPartialHomeomorph M H => c.trans h.toOpenPartialHomeomorph) '' atlas H M
  chartAt x := (chartAt H x).trans h.toOpenPartialHomeomorph
  mem_chart_source x := by simp [mem_chart_source]
  chart_mem_atlas x := ⟨chartAt H x, chart_mem_atlas H x, rfl⟩

variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  (h : H ≃ₜ H') (e : E ≃L[ℝ] E')
  (hforward : ∀ x, J (h x) = e (I x))
  (hinverse : ∀ y, h.symm (J.symm y) = I.symm (e.symm y))

include hforward hinverse in
/-- Smooth compatibility is preserved by the explicit ambient linear change. -/
theorem changeCharts_isManifold [IsManifold I ∞ M] :
    @IsManifold ℝ _ E' _ _ H' _ J ∞ M _ (changeCharts (M := M) h) := by
  let := changeCharts (M := M) h
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  have hab := ((contDiffGroupoid ∞ I).compatible ha hb).1
  let s := J.symm ⁻¹' ((a.trans h.toOpenPartialHomeomorph).symm ≫ₕ
      (b.trans h.toOpenPartialHomeomorph)).source ∩ range J
  have hmap : MapsTo e.symm s (I.symm ⁻¹' (a.symm ≫ₕ b).source ∩ range I) := by
    rintro y ⟨hy, ⟨z, rfl⟩⟩
    have hz : e.symm (J z) = I (h.symm z) := by
      apply e.injective
      simpa only [e.apply_symm_apply, h.apply_symm_apply] using
        (hforward (h.symm z))
    constructor
    · change (True ∧ h.symm (J.symm (J z)) ∈ a.target) ∧
          a.symm (h.symm (J.symm (J z))) ∈ b.source ∧ True at hy
      change I.symm (e.symm (J z)) ∈ a.target ∧
          a.symm (I.symm (e.symm (J z))) ∈ b.source
      rw [hinverse] at hy
      exact ⟨hy.1.2, hy.2.1⟩
    · exact ⟨h.symm z, hz.symm⟩
  have hh := e.contDiff.comp_contDiffOn (hab.comp e.symm.contDiff.contDiffOn hmap)
  apply hh.congr
  intro y hy
  change J (h (b (a.symm (h.symm (J.symm y))))) =
    e (I (b (a.symm (I.symm (e.symm y)))))
  rw [hinverse, hforward]

include hforward in
/-- The identity is smooth from the original atlas to its changed atlas. -/
theorem changeCharts_contMDiff [IsManifold I ∞ M] :
    letI := changeCharts (M := M) h
    ContMDiff I J ∞ (id : M → M) := by
  let := changeCharts (M := M) h
  change ContMDiff I J ∞ (id : M → M)
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨continuousAt_id, ?_⟩
  have heq : (extChartAt J x) ∘ (id : M → M) = e ∘ extChartAt I x := by
    funext z
    exact hforward (chartAt H x z)
  change ContMDiffAt _ _ ∞ ((extChartAt J x) ∘ (id : M → M)) x
  rw [heq]
  exact (e.contDiff (n := ∞)).contDiffAt.contMDiffAt.comp x (contMDiffAt_extChartAt (I := I) (x := x))

include hforward hinverse in
/-- The inverse identity is smooth as well; this changes no smooth structure. -/
theorem changeCharts_contMDiff_symm [IsManifold I ∞ M] :
    letI := changeCharts (M := M) h
    ContMDiff J I ∞ (id : M → M) := by
  let := changeCharts (M := M) h
  have : IsManifold J ∞ M := changeCharts_isManifold I J h e hforward hinverse
  change ContMDiff J I ∞ (id : M → M)
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨continuousAt_id, ?_⟩
  have heq : (extChartAt I x) ∘ (id : M → M) = e.symm ∘ extChartAt J x := by
    funext z
    change I (chartAt H x z) = e.symm (J (h (chartAt H x z)))
    rw [hforward, e.symm_apply_apply]
  change ContMDiffAt _ _ ∞ ((extChartAt I x) ∘ (id : M → M)) x
  rw [heq]
  exact (e.symm.contDiff (n := ∞)).contDiffAt.contMDiffAt.comp x (contMDiffAt_extChartAt (I := J) (x := x))

end ChangeModel
/-- Put the one-dimensional normal coordinate first, followed by tangent coordinates. -/
def ambientEquivSucc (n : ℕ) : (Ambient n × Ambient 1) ≃L[ℝ] Ambient (n+1) :=
  ({ toFun := fun x => WithLp.toLp 2 (Fin.cons (x.2 0) (WithLp.ofLp x.1))
     invFun := fun y => (WithLp.toLp 2 (fun i => y i.succ),
       WithLp.toLp 2 (fun _ => y 0))
     left_inv := by
       intro x
       refine Prod.ext ?_ ?_
       · ext i; rfl
       · ext i; simp [Fin.eq_zero i]
     right_inv := by intro y; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
     map_add' := by intro x y; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
     map_smul' := by intro c x; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    } : (Ambient n × Ambient 1) ≃ₗ[ℝ] Ambient (n+1)).toContinuousLinearEquiv

@[simp] theorem ambientEquivSucc_zero (n : ℕ) (x : Ambient n × Ambient 1) :
    ambientEquivSucc n x 0 = x.2 0 := rfl

@[simp] theorem ambientEquivSucc_symm_zero (n : ℕ) (y : Ambient (n+1)) :
    ((ambientEquivSucc n).symm y).2 0 = y 0 := rfl

/-- Actual homeomorphism from the product model to the standard half-space model. -/
def modelHomeomorphSucc (n : ℕ) :
    (ModelProd (Ambient n) (EuclideanHalfSpace 1)) ≃ₜ EuclideanHalfSpace (n+1) where
  toFun x := ⟨ambientEquivSucc n (x.1,x.2.val), x.2.property⟩
  invFun y := (((ambientEquivSucc n).symm y.val).1,
    ⟨((ambientEquivSucc n).symm y.val).2, y.property⟩)
  left_inv x := by
    refine Prod.ext ?_ ?_
    · change ((ambientEquivSucc n).symm ((ambientEquivSucc n) (x.1,x.2.val))).1 = x.1
      exact congrArg Prod.fst ((ambientEquivSucc n).symm_apply_apply (x.1,x.2.val))
    · apply Subtype.ext
      exact congrArg Prod.snd ((ambientEquivSucc n).symm_apply_apply (x.1,x.2.val))
  right_inv y := by
    apply Subtype.ext
    exact (ambientEquivSucc n).apply_symm_apply y.val
  continuous_toFun := ((ambientEquivSucc n).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  continuous_invFun := (((ambientEquivSucc n).symm.continuous.comp continuous_subtype_val).fst).prodMk
    ((((ambientEquivSucc n).symm.continuous.comp continuous_subtype_val).snd).subtype_mk _)

@[simp] theorem modelHomeomorphSucc_forward (n : ℕ) (x : Ambient n × EuclideanHalfSpace 1) :
    (𝓡∂ (n+1)) (modelHomeomorphSucc n x) =
      ambientEquivSucc n (((𝓡 n).prod (𝓡∂ 1)) x) := rfl

theorem modelHomeomorphSucc_inverse (n : ℕ) (y : Ambient (n+1)) :
    (modelHomeomorphSucc n).symm ((𝓡∂ (n+1)).symm y) =
      ((𝓡 n).prod (𝓡∂ 1)).symm ((ambientEquivSucc n).symm y) := by
  refine Prod.ext ?_ ?_
  · ext i
    simp [modelHomeomorphSucc, ambientEquivSucc, modelWithCornersEuclideanHalfSpace_symm_apply]
  · apply Subtype.ext
    ext i
    simp [modelHomeomorphSucc, ambientEquivSucc, modelWithCornersEuclideanHalfSpace_symm_apply,
      Fin.eq_zero i]

/-- Dimension-indexed ambient coordinate equivalence, including dimension one. -/
def ambientEquiv (d : ℕ) [NeZero d] : (Ambient (d-1) × Ambient 1) ≃L[ℝ] Ambient d := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact ambientEquivSucc n

/-- Dimension-indexed product-half-space homeomorphism. -/
def modelHomeomorph (d : ℕ) [NeZero d] :
    (ModelProd (Ambient (d-1)) (EuclideanHalfSpace 1)) ≃ₜ EuclideanHalfSpace d := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact modelHomeomorphSucc n

theorem modelHomeomorph_forward (d : ℕ) [NeZero d]
    (x : Ambient (d-1) × EuclideanHalfSpace 1) :
    (𝓡∂ d) (modelHomeomorph d x) =
      ambientEquiv d (((𝓡 (d-1)).prod (𝓡∂ 1)) x) := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact modelHomeomorphSucc_forward n x

theorem modelHomeomorph_inverse (d : ℕ) [NeZero d] (y : Ambient d) :
    (modelHomeomorph d).symm ((𝓡∂ d).symm y) =
      ((𝓡 (d-1)).prod (𝓡∂ 1)).symm ((ambientEquiv d).symm y) := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact modelHomeomorphSucc_inverse n y

section ProductAtlas
variable (d : ℕ) [NeZero d] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (ModelProd (Ambient (d-1)) (EuclideanHalfSpace 1)) M]

/-- The original product atlas, expressed in standard half-space coordinates. -/
@[instance_reducible] def halfSpaceCharts : ChartedSpace (EuclideanHalfSpace d) M :=
  changeCharts (modelHomeomorph d)

instance halfSpaceManifold [IsManifold ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞ M] :
    letI := halfSpaceCharts d M
    IsManifold (𝓡∂ d) ∞ M :=
  changeCharts_isManifold _ _ _ _ (modelHomeomorph_forward d) (modelHomeomorph_inverse d)

theorem contMDiff_toHalfSpace [IsManifold ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞ M] :
    letI := halfSpaceCharts d M
    ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ d) ∞ (id : M → M) :=
  changeCharts_contMDiff _ _ _ _ (modelHomeomorph_forward d)

theorem contMDiff_fromHalfSpace [IsManifold ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞ M] :
    letI := halfSpaceCharts d M
    ContMDiff (𝓡∂ d) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞ (id : M → M) :=
  changeCharts_contMDiff_symm _ _ _ _ (modelHomeomorph_forward d) (modelHomeomorph_inverse d)

/-- The half-space presentation is diffeomorphic to the native product presentation
by the literal identity on source points. -/
def toHalfSpace [IsManifold ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞ M] :
    letI := halfSpaceCharts d M
    Diffeomorph ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ d) M M ∞ := by
  letI := halfSpaceCharts d M
  exact { toEquiv := Equiv.refl M
          contMDiff_toFun := contMDiff_toHalfSpace d M
          contMDiff_invFun := contMDiff_fromHalfSpace d M }

/-- No boundary points are introduced or removed by changing chart coordinates. -/
theorem boundary_eq [IsManifold ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞ M] :
    letI := halfSpaceCharts d M
    (𝓡∂ d).boundary M = ((𝓡 (d-1)).prod (𝓡∂ 1)).boundary M := by
  let := halfSpaceCharts d M
  have := halfSpaceManifold d M
  have hh := (toHalfSpace d M).preimage_boundary (by simp)
  have he : (toHalfSpace d M : M → M) = id := rfl
  rw [he, Set.preimage_id] at hh
  exact hh

/-- The identity map to half-space charts has injective tangent map. -/
theorem mfderiv_toHalfSpace_injective [IsManifold ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞ M] (x : M) :
    letI := halfSpaceCharts d M
    Function.Injective (mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ d) (id : M → M) x) := by
  let := halfSpaceCharts d M
  have := halfSpaceManifold d M
  exact ((toHalfSpace d M).mfderivToContinuousLinearEquiv (by simp) x).injective

/-- The inverse identity has injective tangent map as well. -/
theorem mfderiv_fromHalfSpace_injective [IsManifold ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞ M] (x : M) :
    letI := halfSpaceCharts d M
    Function.Injective (mfderiv (𝓡∂ d) ((𝓡 (d-1)).prod (𝓡∂ 1)) (id : M → M) x) := by
  let := halfSpaceCharts d M
  have := halfSpaceManifold d M
  exact ((toHalfSpace d M).symm.mfderivToContinuousLinearEquiv (by simp) x).injective

end ProductAtlas
end ExtendibilityPaper.Geometry.ProductHalfSpaceModel


open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ProductHalfSpaceModel.halfSpaceManifold,
      ``ExtendibilityPaper.Geometry.ProductHalfSpaceModel.toHalfSpace,
      ``ExtendibilityPaper.Geometry.ProductHalfSpaceModel.boundary_eq,
      ``ExtendibilityPaper.Geometry.ProductHalfSpaceModel.mfderiv_toHalfSpace_injective,
      ``ExtendibilityPaper.Geometry.ProductHalfSpaceModel.mfderiv_fromHalfSpace_injective] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
