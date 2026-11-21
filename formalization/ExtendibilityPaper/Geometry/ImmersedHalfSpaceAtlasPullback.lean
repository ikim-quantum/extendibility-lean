import ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas
import ExtendibilityPaper.Geometry.SmoothSublevelManifold

/-!
# Pulling physical halfspace charts back along actual local homeomorphisms

A physical-preserving open partial homeomorphism transports genuine chart
formulas to its source. Its target may be any open part of the model region.
For a regular scalar sublevel, the charts and their ambient smooth formulas
are constructed by the existing implicit-function theorem. No transition
smoothness, global physical injectivity, or full-target assumption is used.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas

variable {d : ℕ} [NeZero d]
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {F : X → Ambient d} {G : Y → Ambient d}

namespace ChartData

/-- Pull back an actual physical chart through an actual local homeomorphism.
The inverse physical formula follows from the forward formula and inverse law. -/
def pullback (C : ChartData G) (e : OpenPartialHomeomorph X Y)
    (hphysical : ∀ x ∈ e.source, F x = G (e x)) : ChartData F where
  chart := e.trans C.chart
  forward := C.forward
  inverse := C.inverse
  forward_smooth := by
    intro x hx
    change x ∈ e.source ∧ e x ∈ C.chart.source at hx
    rw [hphysical x hx.1]
    exact C.forward_smooth (e x) hx.2
  inverse_smooth := by
    intro y hy
    change y ∈ C.chart.target ∧ C.chart.symm y ∈ e.target at hy
    exact C.inverse_smooth y hy.1
  chart_eq := by
    intro x hx
    change x ∈ e.source ∧ e x ∈ C.chart.source at hx
    change (C.chart (e x)).val = C.forward (F x)
    rw [C.chart_eq (e x) hx.2, hphysical x hx.1]
  symm_eq := by
    intro y hy
    change y ∈ C.chart.target ∧ C.chart.symm y ∈ e.target at hy
    change F (e.symm (C.chart.symm y)) = C.inverse y.val
    rw [hphysical _ (e.map_target hy.2), e.right_inv hy.2]
    exact C.symm_eq y hy.1

theorem mem_pullback_source_iff (C : ChartData G) (e : OpenPartialHomeomorph X Y)
    (hphysical : ∀ x ∈ e.source, F x = G (e x)) (x : X) :
    x ∈ (C.pullback e hphysical).chart.source ↔ x ∈ e.source ∧ e x ∈ C.chart.source :=
  Iff.rfl

theorem pullback_chart_apply (C : ChartData G) (e : OpenPartialHomeomorph X Y)
    (hphysical : ∀ x ∈ e.source, F x = G (e x)) (x : X) :
    (C.pullback e hphysical).chart x = C.chart (e x) := rfl

theorem pullback_chart_symm_apply (C : ChartData G) (e : OpenPartialHomeomorph X Y)
    (hphysical : ∀ x ∈ e.source, F x = G (e x)) (y : EuclideanHalfSpace d) :
    (C.pullback e hphysical).chart.symm y = e.symm (C.chart.symm y) := rfl

/-- A global homeomorphism is a special case; in particular this applies to
`Homeomorph.setCongr` without choosing any new physical representation. -/
def pullbackHomeomorph (C : ChartData G) (e : X ≃ₜ Y)
    (hphysical : ∀ x, F x = G (e x)) : ChartData F :=
  C.pullback e.toOpenPartialHomeomorph (fun x _ => hphysical x)

theorem mem_pullbackHomeomorph_source_iff (C : ChartData G) (e : X ≃ₜ Y)
    (hphysical : ∀ x, F x = G (e x)) (x : X) :
    x ∈ (C.pullbackHomeomorph e hphysical).chart.source ↔ e x ∈ C.chart.source := by
  change (x ∈ (univ : Set X) ∧ e x ∈ C.chart.source) ↔ _
  simp

end ChartData

/-- Existing ambient formulas for a regular sublevel are physical chart data
for the literal subtype inclusion. -/
def chartDataOfSublevel {f : Ambient d → ℝ} {a : ℝ}
    (C : SmoothSublevel.SublevelChartData f a) :
    ChartData (Subtype.val : {z : Ambient d | f z ≤ a} → Ambient d) where
  chart := C.chart
  forward := C.forward
  inverse := C.inverse
  forward_smooth := fun _ _ => C.forward_smooth.contDiffAt
  inverse_smooth := C.inverse_smooth
  chart_eq := C.chart_eq
  symm_eq := C.symm_eq

variable {f : Ambient d → ℝ} {a : ℝ}

/-- The actual selected IFT chart at the image of a source point, pulled back
through the given local physical parametrization. -/
def sublevelPullbackChart (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ y : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f y.val‖)
    (e : OpenPartialHomeomorph X {z : Ambient d | f z ≤ a})
    (hphysical : ∀ z ∈ e.source, F z = (e z).val) (x : X) : ChartData F :=
  (chartDataOfSublevel (SmoothSublevel.sublevelChartData hf hreg (e x))).pullback e hphysical

theorem mem_sublevelPullbackChart_source (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ y : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f y.val‖)
    (e : OpenPartialHomeomorph X {z : Ambient d | f z ≤ a})
    (hphysical : ∀ z ∈ e.source, F z = (e z).val) (x : X) (hx : x ∈ e.source) :
    x ∈ (sublevelPullbackChart hf hreg e hphysical x).chart.source :=
  ⟨hx, SmoothSublevel.mem_sublevelChartData_source hf hreg (e x)⟩

/-- The source chart detects precisely the original scalar boundary. -/
theorem sublevelPullbackChart_boundary_iff (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ y : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f y.val‖)
    (e : OpenPartialHomeomorph X {z : Ambient d | f z ≤ a})
    (hphysical : ∀ z ∈ e.source, F z = (e z).val) (x : X) (hx : x ∈ e.source) :
    ((sublevelPullbackChart hf hreg e hphysical x).chart x).val 0 = 0 ↔ f (F x) = a := by
  rw [hphysical x hx]
  exact SmoothSublevel.sublevelChartData_boundary_iff hf hreg (e x)

/-- Every point of a physical local sublevel copy has genuine physical
halfspace chart data, including its exact scalar boundary readout. -/
theorem exists_chartData_of_sublevel (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ y : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f y.val‖)
    (e : OpenPartialHomeomorph X {z : Ambient d | f z ≤ a})
    (hphysical : ∀ z ∈ e.source, F z = (e z).val) (x : X) (hx : x ∈ e.source) :
    ∃ C : ChartData F, x ∈ C.chart.source ∧ ((C.chart x).val 0 = 0 ↔ f (F x) = a) :=
  ⟨sublevelPullbackChart hf hreg e hphysical x,
    mem_sublevelPullbackChart_source hf hreg e hphysical x hx,
    sublevelPullbackChart_boundary_iff hf hreg e hphysical x hx⟩

/-- The global-set-equality version uses the actual set-congruence homeomorphism. -/
theorem exists_chartData_of_set_eq_sublevel {S : Set (Ambient d)}
    (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ y : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f y.val‖)
    (hS : S = {z | f z ≤ a}) (x : S) :
    ∃ C : ChartData (Subtype.val : S → Ambient d),
      x ∈ C.chart.source ∧ ((C.chart x).val 0 = 0 ↔ f x.val = a) := by
  apply exists_chartData_of_sublevel hf hreg (Homeomorph.setCongr hS).toOpenPartialHomeomorph
    (fun _ _ => rfl) x
  exact mem_univ x

end ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.ChartData.pullback,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.ChartData.mem_pullback_source_iff,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.ChartData.pullback_chart_apply,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.ChartData.pullback_chart_symm_apply,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.ChartData.pullbackHomeomorph,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.ChartData.mem_pullbackHomeomorph_source_iff,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.chartDataOfSublevel,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.sublevelPullbackChart,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.mem_sublevelPullbackChart_source,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.sublevelPullbackChart_boundary_iff,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.exists_chartData_of_sublevel,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.exists_chartData_of_set_eq_sublevel] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
