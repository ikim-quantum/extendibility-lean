import ExtendibilityPaper.Geometry.ConfinedDilationGeometry
import ExtendibilityPaper.Geometry.ImmersedLocalDilationCollar
import ExtendibilityPaper.Geometry.OutwardNormalFamilyLift
import Mathlib.Topology.Path

/-! # Confined dilation paths of actual tame immersed regions

The physical inward collars of the moving components lie in the affine core;
the remaining collars lie beyond the fixed support. These literal metric
conditions discharge both the curvature and straight normal-collar formulas.
Every intermediate region keeps the original tame radius. This constructs
the endpoint corrections needed for relative scaling, not yet amplification
of a smaller-radius middle family with deeper fixed-component collars.
-/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable (p : Point b R) (K : Set N) (c : Ambient d) (A s : ℝ)

/-- The full physical closed inward R-strips are separated from the
transition annulus. No transformed collar or tameness is part of this input. -/
def ConfinedCollarPlacement : Prop :=
  ∀ n t, 0≤t → t≤R →
    (n∈K → dist (p.f.boundaryMap n-t • p.normal.map n) c < A) ∧
    (n∉K → 2*(s*A) < dist (p.f.boundaryMap n-t • p.normal.map n) c)

def confinedCenter (u : ℝ) (n : N) : Ambient d :=
  if n∈K then c-ConfinedDilation.expansion s u • c else 0

variable {A s} (hA : 0<A) (hs : 1≤s)
variable (hplace : p.ConfinedCollarPlacement K c A s)

include hplace in
theorem confined_localFormula (u : ℝ) (n : N) :
    (ConfinedDilation.isotopy c hA hs u : Ambient d→Ambient d) =ᶠ[𝓝 (p.f.boundaryMap n)]
      (fun z => confinedCenter K c s u n+
        (if n∈K then ConfinedDilation.expansion s u else 1) • z) := by
  have hzero := hplace n 0 le_rfl p.positive.le
  simp only [zero_smul,sub_zero] at hzero
  by_cases hn : n∈K
  · simpa only [confinedCenter,ite_eq_left hn] using
      ConfinedDilation.eventuallyEq_core c hA hs u (hzero.1 hn)
  · simpa only [confinedCenter,ite_eq_right hn,one_smul,zero_add,Function.id_def] using
      ConfinedDilation.eventuallyEq_exterior c hA hs u (hzero.2 hn)

include hplace in
theorem confined_collarFormula (u : ℝ) (n : N) (t : ℝ) (ht : 0≤t) (htR : t<R) :
    ConfinedDilation.isotopy c hA hs u (p.f.boundaryMap n-t • p.normal.map n) =
      ConfinedDilation.isotopy c hA hs u (p.f.boundaryMap n)-
        ((if n∈K then ConfinedDilation.expansion s u else 1)*t) • p.normal.map n := by
  have hseg := hplace n t ht htR.le
  have hzero := hplace n 0 le_rfl p.positive.le
  simp only [zero_smul,sub_zero] at hzero
  by_cases hn : n∈K
  · rw [ite_eq_left hn,ConfinedDilation.isotopy_core c hA hs u (hseg.1 hn).le,
      ConfinedDilation.isotopy_core c hA hs u (hzero.1 hn).le]
    simp only [smul_sub,smul_smul]
    abel
  · rw [ite_eq_right hn,one_mul,
      ConfinedDilation.isotopy_exterior c hA hs u (hseg.2 hn).le,
      ConfinedDilation.isotopy_exterior c hA hs u (hzero.2 hn).le]

variable (hK : IsClopen K)

/-- The actual postcomposed immersion with its constructed normal collar. -/
def confinedDilationAt (u : ℝ) : Point b R where
  f := p.f.postcompose (ConfinedDilation.isotopy c hA hs u)
  boundary_eq := p.boundary_eq
  normal := p.f.postcomposeNormal (ConfinedDilation.isotopy c hA hs u) p.normal
    (confinedCenter K c s u) (fun n => if n∈K then ConfinedDilation.expansion s u else 1)
    (p.confined_localFormula K c hA hs hplace u)
  positive := p.positive
  curvature := p.f.postcompose_curvatureBound_of_one_le
    (ConfinedDilation.isotopy c hA hs u) p.normal (confinedCenter K c s u)
    (fun n => if n∈K then ConfinedDilation.expansion s u else 1)
    (p.confined_localFormula K c hA hs hplace u)
    (fun n => by split_ifs; exact ConfinedDilation.one_le_expansion hs u; rfl)
    p.positive.le p.curvature
  collar_exists := ⟨p.collar.localExpansion K hK (ConfinedDilation.expansion s u)
    (zero_lt_one.trans_le (ConfinedDilation.one_le_expansion hs u))
    (ConfinedDilation.isotopy c hA hs u) (confinedCenter K c s u)
    (p.confined_localFormula K c hA hs hplace u)
    (ConfinedDilation.one_le_expansion hs u) p.positive.le
    (p.confined_collarFormula K c hA hs hplace u)⟩

@[simp] theorem confinedDilationAt_map (u : ℝ) (x : M) :
    (p.confinedDilationAt K c hA hs hplace hK u).f.map x =
      ConfinedDilation.isotopy c hA hs u (p.f.map x) := rfl

@[simp] theorem confinedDilationAt_normal (u : ℝ) (n : N) :
    (p.confinedDilationAt K c hA hs hplace hK u).normal.map n = p.normal.map n := rfl

/-- The original source is pointwise stationary over the complete fixed
physical exterior, including every closed collar that lies there. -/
theorem confinedDilationAt_fixed (u : ℝ) {x : M}
    (hx : 2*(s*A) ≤ dist (p.f.map x) c) :
    (p.confinedDilationAt K c hA hs hplace hK u).f.map x = p.f.map x :=
  ConfinedDilation.isotopy_exterior c hA hs u hx

theorem confinedDilationAt_zero : p.confinedDilationAt K c hA hs hplace hK 0 = p := by
  apply eq_of_immersion_eq
  have hm : (p.confinedDilationAt K c hA hs hplace hK 0).f.map = p.f.map := by
    apply ContMDiffMap.ext
    intro x
    exact ConfinedDilation.isotopy_zero c hA hs (p.f.map x)
  have hb : (p.confinedDilationAt K c hA hs hplace hK 0).f.boundary = p.f.boundary := rfl
  cases h₁ : (p.confinedDilationAt K c hA hs hplace hK 0).f
  cases h₂ : p.f
  simp only [h₁,h₂] at hm hb
  cases hb
  cases hm
  rfl

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]

theorem continuous_confinedDilation :
    Continuous (p.confinedDilationAt K c hA hs hplace hK) := by
  apply continuous_of_jointly_smooth_immersion (IP := 𝓘(ℝ,ℝ))
  exact p.f.contMDiff_postcompose_family (ConfinedDilation.isotopy c hA hs)
    (ConfinedDilation.contDiff_isotopy c hA hs)

/-- A genuine fixed-radius endpoint correction, with the outer physical
region stationary throughout. -/
def confinedDilationPath : Path p (p.confinedDilationAt K c hA hs hplace hK 1) where
  toFun t := p.confinedDilationAt K c hA hs hplace hK (t:ℝ)
  continuous_toFun := (p.continuous_confinedDilation K c hA hs hplace hK).comp
    continuous_subtype_val
  source' := p.confinedDilationAt_zero K c hA hs hplace hK
  target' := rfl

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.TameParameterSpace.Point.confined_localFormula,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.confined_collarFormula,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.confinedDilationAt,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.confinedDilationAt_normal,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.confinedDilationAt_fixed,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.confinedDilationAt_zero,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_confinedDilation,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.confinedDilationPath] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
