import ExtendibilityPaper.Geometry.RoundBallCharts
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The closed round ball as a smooth manifold with boundary

The two explicit inversion charts furnish the genuine half-space atlas.
Their ambient extensions prove smooth transition maps, smooth inclusion,
and a criterion for lifting ambient smooth maps into the closed ball.
-/

noncomputable section
open Set EuclideanGeometry
open scoped Manifold ContDiff Topology

namespace ExtendibilityPaper.Geometry.RoundBall

variable (d : ℕ) [NeZero d]

/-- The two inversion charts, indexed by the sign of their excluded pole. -/
def ballChart : Bool → OpenPartialHomeomorph (Source d) (EuclideanHalfSpace d)
  | false => chartMinus d
  | true => chartPlus d

def chooseChart (x : Source d) : Bool := if x.val = -e0 d then true else false

theorem mem_chosenChart_source (x : Source d) : x ∈ (ballChart d (chooseChart d x)).source := by
  classical
  by_cases hx : x.val = -e0 d
  · simpa only [chooseChart, ite_eq_left hx, ballChart, mem_chartPlus_source] using
      fun h : x.val = e0 d => e0_ne_neg_e0 d (h.symm.trans hx)
  · simpa only [chooseChart, ite_eq_right hx, ballChart, mem_chartMinus_source] using hx

/-- The closed ball carries the atlas of its two explicit half-space charts. -/
instance instChartedSpaceSource : ChartedSpace (EuclideanHalfSpace d) (Source d) where
  atlas := Set.range (ballChart d)
  chartAt x := ballChart d (chooseChart d x)
  mem_chart_source := mem_chosenChart_source d
  chart_mem_atlas x := ⟨chooseChart d x, rfl⟩

theorem chartAt_eq (x : Source d) :
    chartAt (EuclideanHalfSpace d) x = ballChart d (chooseChart d x) := rfl

/-- Ambient extension of each chart, smooth away from its excluded pole. -/
def chartForward : Bool → Ambient d → Ambient d
  | false => inversion (-e0 d) (Real.sqrt 2)
  | true => fun x ↦ -inversion (e0 d) (Real.sqrt 2) x

/-- Ambient extension of each inverse chart. -/
def chartInverse : Bool → Ambient d → Ambient d
  | false => inversion (-e0 d) (Real.sqrt 2)
  | true => fun x ↦ inversion (e0 d) (Real.sqrt 2) (-x)

theorem ballChart_apply (i : Bool) {x : Source d} (hx : x ∈ (ballChart d i).source) :
    (ballChart d i x).val = chartForward d i x.val := by
  cases i
  · exact chartMinus_apply d hx
  · exact chartPlus_apply d hx

theorem ballChart_symm_apply (i : Bool) (y : EuclideanHalfSpace d) :
    ((ballChart d i).symm y).val = chartInverse d i y.val := by
  cases i
  · exact chartMinus_symm_apply d y
  · exact chartPlus_symm_apply d y

theorem contDiffAt_chartForward (i : Bool) {x : Source d}
    (hx : x ∈ (ballChart d i).source) : ContDiffAt ℝ ∞ (chartForward d i) x.val := by
  cases i
  · exact contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx
  · exact (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx).neg

theorem contDiffAt_chartInverse (i : Bool) (y : EuclideanHalfSpace d) :
    ContDiffAt ℝ ∞ (chartInverse d i) y.val := by
  cases i
  · exact contDiffAt_const.inversion contDiffAt_const contDiffAt_id (halfSpace_ne_minus_pole d y)
  · apply contDiffAt_const.inversion contDiffAt_const contDiffAt_id.neg
    intro h
    apply halfSpace_ne_minus_pole d y
    simpa only [neg_neg, id_eq] using congrArg Neg.neg h

/-- The actual inversion atlas is smooth up to its boundary. -/
instance instIsManifoldSource : IsManifold (𝓡∂ d) ∞ (Source d) := by
  apply isManifold_of_contDiffOn
  intro a b ha hb
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  have heq : Set.EqOn ((𝓡∂ d) ∘ ((ballChart d i).symm ≫ₕ ballChart d j) ∘ (𝓡∂ d).symm)
      (chartForward d j ∘ chartInverse d i)
      ((𝓡∂ d).symm ⁻¹' ((ballChart d i).symm ≫ₕ ballChart d j).source ∩ Set.range (𝓡∂ d)) := by
    rintro z ⟨hz, ⟨y, rfl⟩⟩
    simp only [mfld_simps] at hz ⊢
    change ((ballChart d j ((ballChart d i).symm y)).val) =
      chartForward d j (chartInverse d i y.val)
    rw [ballChart_apply d j hz.2, ballChart_symm_apply]
  apply ContDiffOn.congr _ heq
  rintro z ⟨hz, ⟨y, rfl⟩⟩
  simp only [mfld_simps] at hz
  have hs := contDiffAt_chartForward d j hz.2
  rw [ballChart_symm_apply] at hs
  exact (hs.comp _ (contDiffAt_chartInverse d i y)).contDiffWithinAt

/-- The inclusion of the genuine closed-ball manifold into Euclidean space
is smooth, including at the boundary. -/
theorem contMDiff_coe : ContMDiff (𝓡∂ d) (𝓡 d) ∞ (fun x : Source d ↦ x.val) := by
  rw [contMDiff_iff]
  refine ⟨continuous_subtype_val, ?_⟩
  intro x y
  simp only [extChartAt, mfld_simps]
  apply ContDiffOn.congr (f := chartInverse d (chooseChart d x))
  · rintro z ⟨⟨u, rfl⟩, _⟩
    exact (contDiffAt_chartInverse d (chooseChart d x) u).contDiffWithinAt
  · rintro z ⟨⟨u, rfl⟩, _⟩
    simp only [mfld_simps, chartAt_eq]
    exact ballChart_symm_apply d (chooseChart d x) u

section IntoBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- A map into the closed ball is smooth within a set exactly when its
ambient coordinates are smooth. No extension across the boundary is assumed. -/
theorem contMDiffWithinAt_iff_coe {g : X → Source d} {s : Set X} {x : X} :
    ContMDiffWithinAt J (𝓡∂ d) ∞ g s x ↔
      ContMDiffWithinAt J (𝓡 d) ∞ (fun z ↦ (g z).val) s x := by
  constructor
  · intro hg
    exact (contMDiff_coe d (g x)).comp_contMDiffWithinAt x hg
  · intro hg
    have hcont : ContinuousWithinAt g s x :=
      Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr hg.continuousWithinAt
    rw [contMDiffWithinAt_iff_target]
    refine ⟨hcont, ?_⟩
    have hlocal := (contDiffAt_chartForward d (chooseChart d (g x))
      (mem_chosenChart_source d (g x))).comp_contMDiffWithinAt
        (f := fun z : X ↦ (g z).val) (x := x) hg
    apply hlocal.congr_of_eventuallyEq
    · have hmem : ∀ᶠ z in 𝓝[s] x, g z ∈ (ballChart d (chooseChart d (g x))).source :=
        hcont ((ballChart d (chooseChart d (g x))).open_source.mem_nhds
          (mem_chosenChart_source d (g x)))
      filter_upwards [hmem] with z hz
      simpa only [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply,
        chartAt_eq, modelWithCornersEuclideanHalfSpace_apply] using
          ballChart_apply d (chooseChart d (g x)) hz
    · simpa only [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply,
        chartAt_eq, modelWithCornersEuclideanHalfSpace_apply] using
          ballChart_apply d (chooseChart d (g x)) (mem_chosenChart_source d (g x))

theorem contMDiffAt_iff_coe {g : X → Source d} {x : X} :
    ContMDiffAt J (𝓡∂ d) ∞ g x ↔ ContMDiffAt J (𝓡 d) ∞ (fun z ↦ (g z).val) x :=
  contMDiffWithinAt_iff_coe d

theorem contMDiffOn_iff_coe {g : X → Source d} {s : Set X} :
    ContMDiffOn J (𝓡∂ d) ∞ g s ↔ ContMDiffOn J (𝓡 d) ∞ (fun z ↦ (g z).val) s := by
  simp only [ContMDiffOn, contMDiffWithinAt_iff_coe]

theorem contMDiff_iff_coe {g : X → Source d} :
    ContMDiff J (𝓡∂ d) ∞ g ↔ ContMDiff J (𝓡 d) ∞ (fun z ↦ (g z).val) := by
  simp only [ContMDiff, contMDiffAt_iff_coe]

end IntoBall

/-- The ambient inclusion has injective differential at every point,
including the boundary. A smooth ambient extension of the local chart is
a left inverse on tangent vectors. -/
theorem mfderiv_coe_injective (x : Source d) :
    Function.Injective (mfderiv (𝓡∂ d) (𝓡 d) (fun x : Source d ↦ x.val) x) := by
  let F := chartForward d (chooseChart d x)
  have hf := (contMDiff_coe d).mdifferentiableAt (x := x) (by simp)
  have hF : MDifferentiableAt (𝓡 d) (𝓡 d) F x.val :=
    (contDiffAt_chartForward d (chooseChart d x) (mem_chosenChart_source d x)).contMDiffAt.mdifferentiableAt
      (by simp)
  have heq : F ∘ (fun x : Source d ↦ x.val) =ᶠ[𝓝 x] extChartAt (𝓡∂ d) x := by
    have hmem : ∀ᶠ z in 𝓝 x, z ∈ (ballChart d (chooseChart d x)).source :=
      (ballChart d (chooseChart d x)).open_source.mem_nhds (mem_chosenChart_source d x)
    filter_upwards [hmem] with z hz
    simpa only [F, Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_coe,
      chartAt_eq, modelWithCornersEuclideanHalfSpace_apply] using
        (ballChart_apply d (chooseChart d x) hz).symm
  have hcomp := mfderiv_comp x hF hf
  rw [heq.mfderiv_eq, mfderiv_extChartAt_self] at hcomp
  intro v w hvw
  have h := congrArg (fun A ↦ A v) hcomp
  have h' := congrArg (fun A ↦ A w) hcomp
  apply (tangentSpaceCast (𝓡 d) (extChartAt (𝓡∂ d) x x) ((F ∘ fun x : Source d ↦ x.val) x)).injective
  exact h.trans ((congrArg (mfderiv (𝓡 d) (𝓡 d) F x.val) hvw).trans h'.symm)

/-- The manifold boundary criterion is precisely the ordinary unit-sphere
equation in either of the two actual inversion charts. -/
theorem isBoundaryPoint_iff_norm (x : Source d) :
    (𝓡∂ d).IsBoundaryPoint x ↔ ‖x.val‖ = 1 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  change (0 = (ballChart d (chooseChart d x) x).val 0) ↔ ‖x.val‖ = 1
  have hs := mem_chosenChart_source d x
  generalize hi : chooseChart d x = i at hs ⊢
  cases i
  · exact eq_comm.trans (chartMinus_coord_zero_iff d hs)
  · exact eq_comm.trans (chartPlus_coord_zero_iff d hs)

/-- The specified smooth atlas has exactly the geometric sphere as its
boundary, with the inherited source topology. -/
theorem boundary_eq_sphere :
    (𝓡∂ d).boundary (Source d) = {x : Source d | ‖x.val‖ = 1} := by
  ext x
  exact isBoundaryPoint_iff_norm d x

end ExtendibilityPaper.Geometry.RoundBall

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundBall.instIsManifoldSource,
      ``ExtendibilityPaper.Geometry.RoundBall.contMDiff_coe,
      ``ExtendibilityPaper.Geometry.RoundBall.contMDiffWithinAt_iff_coe,
      ``ExtendibilityPaper.Geometry.RoundBall.contMDiffOn_iff_coe,
      ``ExtendibilityPaper.Geometry.RoundBall.contMDiff_iff_coe,
      ``ExtendibilityPaper.Geometry.RoundBall.mfderiv_coe_injective,
      ``ExtendibilityPaper.Geometry.RoundBall.boundary_eq_sphere] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
