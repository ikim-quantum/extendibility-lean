import ExtendibilityPaper.Geometry.TameConfinedDilation
import ExtendibilityPaper.Geometry.TameRelativeParameters

/-! # Confined endpoint dilation in the actual relative parameter space

Metric separation of the closed inward collars constructs a path at the
original tame radius. The fixed source collar, including its deepest endpoint,
is pointwise stationary. This is the endpoint correction in the relative
scaling remark; amplification of a smaller-radius middle family is separate.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.TameRelative.Region

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ} {fixed : Set N}
variable {ref : Reference b R fixed} (p : Region ref)
variable (K : Set N) (c : Ambient d) {A s : ℝ} (hA : 0<A) (hs : 1≤s)
variable (hplace : p.val.ConfinedCollarPlacement K c A s) (hK : IsClopen K)
variable (hfixed : fixed ⊆ Kᶜ)

include hplace hfixed in
private theorem boundary_outside {n : N} (hn : n∈fixed) :
    2*(s*A) < dist (p.val.f.map (b.inclusion n)) c := by
  have hh := (hplace n 0 le_rfl p.val.positive.le).2 (hfixed hn)
  simpa only [zero_smul,sub_zero,ImmersedRegion.boundaryMap,
    ContMDiffMap.comp_apply,p.val.boundary_eq] using hh

/-- The actual relative point, using the constructed confined collar. -/
def confinedDilationAt (u : ℝ) : Region ref :=
  ⟨p.val.confinedDilationAt K c hA hs hplace hK u,by
    constructor
    · intro n hn
      exact (p.val.confinedDilationAt_fixed K c hA hs hplace hK u
        (boundary_outside p K c hplace hfixed hn).le).trans (p.property.1 n hn)
    · exact p.property.2⟩

@[simp] theorem confinedDilationAt_map (u : ℝ) (x : M) :
    (p.confinedDilationAt K c hA hs hplace hK hfixed u).val.f.map x =
      ConfinedDilation.isotopy c hA hs u (p.val.f.map x) := rfl

@[simp] theorem confinedDilationAt_normal (u : ℝ) (n : N) :
    (p.confinedDilationAt K c hA hs hplace hK hfixed u).val.normal.map n =
      p.val.normal.map n := rfl

theorem confinedDilationAt_zero :
    p.confinedDilationAt K c hA hs hplace hK hfixed 0 = p := by
  apply Subtype.ext
  exact p.val.confinedDilationAt_zero K c hA hs hplace hK

/-- Every point of the original full closed fixed collar stays at its
original physical position, including depth exactly R. -/
theorem confinedDilationAt_closedCollar (u : ℝ)
    (collar : ClosedFixedNormalCollar p.val fixed) (z : fixed × Icc (0:ℝ) R) :
    (p.confinedDilationAt K c hA hs hplace hK hfixed u).val.f.map (collar.map z) =
      p.val.f.map (collar.map z) := by
  apply p.val.confinedDilationAt_fixed K c hA hs hplace hK u
  rw [collar.normal_formula]
  have hh := (hplace z.1.val z.2.val z.2.property.1 z.2.property.2).2
    (hfixed z.1.property)
  simpa only [ImmersedRegion.boundaryMap,ContMDiffMap.comp_apply,
    p.val.boundary_eq] using hh.le

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]

theorem continuous_confinedDilation :
    Continuous (p.confinedDilationAt K c hA hs hplace hK hfixed) :=
  (p.val.continuous_confinedDilation K c hA hs hplace hK).subtype_mk _

/-- Confined dilation gives a genuine path of relative tame regions. -/
def confinedDilationPath :
    Path p (p.confinedDilationAt K c hA hs hplace hK hfixed 1) where
  toFun t := p.confinedDilationAt K c hA hs hplace hK hfixed (t:ℝ)
  continuous_toFun := (p.continuous_confinedDilation K c hA hs hplace hK hfixed).comp
    continuous_subtype_val
  source' := p.confinedDilationAt_zero K c hA hs hplace hK hfixed
  target' := rfl

end ExtendibilityPaper.Geometry.TameRelative.Region

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.TameRelative.Region.confinedDilationAt,
      ``ExtendibilityPaper.Geometry.TameRelative.Region.confinedDilationAt_map,
      ``ExtendibilityPaper.Geometry.TameRelative.Region.confinedDilationAt_normal,
      ``ExtendibilityPaper.Geometry.TameRelative.Region.confinedDilationAt_zero,
      ``ExtendibilityPaper.Geometry.TameRelative.Region.confinedDilationAt_closedCollar,
      ``ExtendibilityPaper.Geometry.TameRelative.Region.continuous_confinedDilation,
      ``ExtendibilityPaper.Geometry.TameRelative.Region.confinedDilationPath] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
