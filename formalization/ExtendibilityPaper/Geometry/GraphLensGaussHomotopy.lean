import ExtendibilityPaper.Geometry.GraphLensBall
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Homotopy.Contractible

/-! The genuine normalized Gauss map of a filled sphere is nullhomotopic
at every point avoided by its entire filling. The homotopy explicitly
contracts the parameter ball before applying the filling and normalization.
This proves no assertion about integer degree or linking number. -/

noncomputable section
open Set Topology unitInterval

namespace ExtendibilityPaper.Geometry.MicroRecipe

variable {X : Type*} [TopologicalSpace X]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The normalized displacement from a point outside the map's image. -/
def gaussMap (f : C(X, F)) (x : F) (havoid : ∀ p, f p ≠ x) :
    C(X, {v : F // ‖v‖ = 1}) where
  toFun p := ⟨NormedSpace.normalize (f p - x),
    NormedSpace.norm_normalize (sub_ne_zero.mpr (havoid p))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((f.continuous.sub continuous_const).norm.inv₀
      (fun p => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (havoid p)))).smul
        (f.continuous.sub continuous_const)

@[simp] theorem gaussMap_apply (f : C(X, F)) (x : F) (havoid : ∀ p, f p ≠ x) (p : X) :
    (gaussMap f x havoid p).val = ‖f p - x‖⁻¹ • (f p - x) := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The existing literal sphere-to-ball inclusion, as a continuous map. -/
def sphereToBallContinuous : C(UnitSphere E, UnitBall E) :=
  ⟨sphereToBall, continuous_subtype_val.subtype_mk _⟩

/-- The center of the parameter ball. -/
def zeroBall : UnitBall E := ⟨0, by simp⟩

/-- Explicit radial contraction of the sphere inclusion inside its closed ball. -/
def sphereBallContraction : ContinuousMap.Homotopy
    (sphereToBallContinuous (E := E)) (ContinuousMap.const _ (zeroBall (E := E))) where
  toFun p := ⟨(1 - p.1.val) • p.2.val, by
    rw [norm_smul, p.2.property, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr p.1.property.2)]
    exact sub_le_self _ p.1.property.1⟩
  continuous_toFun := by fun_prop
  map_zero_left p := by
    apply Subtype.ext
    change (1 - (0 : ℝ)) • p.val = p.val
    simp
  map_one_left p := by apply Subtype.ext; simp [zeroBall]

/-- Any continuous sphere map admitting a ball filling that avoids `x` has
a nullhomotopic Gauss map at `x`. No injectivity or dimension assumption is needed. -/
theorem gaussMap_nullhomotopic_of_ball_extension
    (f : C(UnitSphere E, F)) (B : C(UnitBall E, F))
    (hboundary : ∀ p, B (sphereToBall p) = f p)
    (x : F) (havoid : ∀ p, f p ≠ x) (hball : ∀ p, B p ≠ x) :
    (gaussMap f x havoid).Nullhomotopic := by
  let G := gaussMap B x hball
  have he : G.comp sphereToBallContinuous = gaussMap f x havoid := by
    ext p
    exact congrArg NormedSpace.normalize (congrArg (fun z => z - x) (hboundary p))
  refine ⟨G zeroBall, ?_⟩
  rw [← he]
  exact ⟨(ContinuousMap.Homotopy.refl G).comp sphereBallContraction⟩

namespace GraphLens

/-- The Euclidean-sum-valued graph sphere, with its actual continuous parametrization. -/
def euclideanSphereMap (g : GraphLens E) : C(UnitSphere E, WithLp 2 (E × ℝ)) :=
  ⟨fun p => WithLp.toLp 2 (graphSphereMap g.lower g.upper p),
    (WithLp.prod_continuous_toLp 2 E ℝ).comp
      (continuous_graphSphereMap g.lower_lipschitz.continuous
        g.upper_lipschitz.continuous g.boundary_eq)⟩

omit [NormedSpace ℝ E] in
theorem euclideanSphereMap_ne (g : GraphLens E) (x : E × ℝ)
    (hx : x ∉ g.closedLens) (p : UnitSphere E) :
    g.euclideanSphereMap p ≠ WithLp.toLp 2 x := by
  intro he
  have hb := g.ballMap_mem (sphereToBall p)
  rw [g.ballMap_sphere] at hb
  exact hx ((WithLp.toLp_injective 2 he) ▸ hb)

/-- Outside the closed lens the genuine Gauss map is nullhomotopic,
including when the horizontal space has dimension zero. -/
theorem gaussMap_nullhomotopic (g : GraphLens E) (x : E × ℝ)
    (hx : x ∉ g.closedLens) :
    (gaussMap g.euclideanSphereMap (WithLp.toLp 2 x)
      (g.euclideanSphereMap_ne x hx)).Nullhomotopic := by
  let B : C(UnitBall E, WithLp 2 (E × ℝ)) :=
    ⟨fun p => WithLp.toLp 2 (g.ballMap p),
      (WithLp.prod_continuous_toLp 2 E ℝ).comp g.continuous_ballMap⟩
  apply gaussMap_nullhomotopic_of_ball_extension g.euclideanSphereMap B
    (fun p => congrArg (WithLp.toLp 2) (g.ballMap_sphere p))
  intro p he
  exact hx ((WithLp.toLp_injective 2 he) ▸ g.ballMap_mem p)

end GraphLens

namespace StandardNearIdentityRecipe

variable {a R : ℝ}

/-- The physical sphere, continuously parametrized through its explicit filling. -/
def sphereContinuousMap (q : StandardNearIdentityRecipe E F a R) : C(UnitSphere E, F) :=
  ⟨q.sphereMap, by
    have h := q.continuous_ballMap.comp sphereToBallContinuous.continuous
    exact h.congr q.ballMap_sphere⟩

theorem sphereMap_ne_of_outside_filling (q : StandardNearIdentityRecipe E F a R)
    (x : F) (hx : x ∉ q.chart '' q.lens.closedLens) (p : UnitSphere E) :
    q.sphereContinuousMap p ≠ x := by
  intro he
  apply hx
  rw [← q.range_ballMap]
  exact ⟨sphereToBall p, (q.ballMap_sphere p).trans he⟩

/-- The actual physical Gauss map is nullhomotopic outside the charted closed lens. -/
theorem gaussMap_nullhomotopic (q : StandardNearIdentityRecipe E F a R)
    (x : F) (hx : x ∉ q.chart '' q.lens.closedLens) :
    (gaussMap q.sphereContinuousMap x
      (q.sphereMap_ne_of_outside_filling x hx)).Nullhomotopic := by
  apply gaussMap_nullhomotopic_of_ball_extension q.sphereContinuousMap
    ⟨q.ballMap, q.continuous_ballMap⟩ q.ballMap_sphere
  intro p he
  apply hx
  rw [← q.range_ballMap]
  exact ⟨p, he⟩

end StandardNearIdentityRecipe
end ExtendibilityPaper.Geometry.MicroRecipe

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.gaussMap,
      ``ExtendibilityPaper.Geometry.MicroRecipe.sphereBallContraction,
      ``ExtendibilityPaper.Geometry.MicroRecipe.gaussMap_nullhomotopic_of_ball_extension,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.gaussMap_nullhomotopic,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.gaussMap_nullhomotopic] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
