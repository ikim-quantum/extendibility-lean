import ExtendibilityPaper.Geometry.OutwardNormalFamilyCoordinates
import ExtendibilityPaper.Geometry.TameParameterSpace

/-! # Joint smoothness of the actual outward normals of a raw smooth tame family -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Topology
namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
open ImmersedRegion.InnerNormalCollar OutwardNormalFamily
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
variable {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
variable {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]

/-- Smoothness of the immersion family alone forces joint smoothness of the
outward normals selected by the pointwise genuine inward collars. -/
theorem contMDiff_normal_joint (p : P → Point b R)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
      (fun q : P × M => (p q.1).f.map q.2)) :
    ContMDiff (IP.prod (𝓡 (d-1))) (𝓡 d) ∞
      (fun q : P × N => (p q.1).normal.map q.2) := by
  intro q₀
  let u := (p q₀.1).collar
  let I := (𝓡 (d-1)).prod (𝓡∂ 1)
  let J := IP.prod (𝓡 (d-1))
  let G : (P × N) → N × EuclideanHalfSpace 1 → Ambient d :=
    fun q z => (p q.1).f.map (u.chart z)
  let h : P × N → N × EuclideanHalfSpace 1 := fun q => (q.2,0)
  let C := inTangentCoordinates I (𝓡 d) h (fun q => G q (h q))
    (fun q => mfderiv I (𝓡 d) (G q) (h q)) q₀
  have hu : ContMDiffAt I (𝓡∂ d) ∞ u.chart (h q₀) :=
    (u.smooth _ (u.boundary_mem_source (p q₀.1).positive q₀.2)).contMDiffAt
      (u.chart.open_source.mem_nhds (u.boundary_mem_source (p q₀.1).positive q₀.2))
  have hG : ContMDiffAt (J.prod I) (𝓡 d) ∞ (Function.uncurry G) (q₀,h q₀) :=
    hF.contMDiffAt.comp _
      ((contMDiffAt_fst.comp (q₀,h q₀) contMDiffAt_fst).prodMk
        (hu.comp (q₀,h q₀) contMDiffAt_snd))
  have hd : ContMDiffAt J 𝓘(ℝ, (Ambient (d-1) × Ambient 1) →L[ℝ] Ambient d) ∞ C q₀ :=
    hG.mfderiv G h (contMDiffAt_snd.prodMk contMDiffAt_const) (by simp)
  have hC (q : P × N) (hq : q.2 ∈ (extChartAt (𝓡 (d-1)) q₀.2).source) :
      C q = ((collarCoordinateEquiv q₀.2 q.2 hq).trans
        (u.referenceDifferentialEquiv (p q₀.1).positive (p q.1).f q.2)).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    dsimp only [C]
    rw [inTangentCoordinates_eq _ _ _ (x₀ := q₀) (x := q) ?_ (by exact Set.mem_univ _)]
    · rw [tangentBundleCore_coordChange_model_space]
      change (mfderiv I (𝓡 d) (G q) (h q)) _ = _
      exact (u.referenceDifferentialEquiv_apply (p q₀.1).positive (p q.1).f q.2 _).symm
    · change (q.2,(0 : EuclideanHalfSpace 1)) ∈ (chartAt _ (q₀.2,(0 : EuclideanHalfSpace 1))).source
      rw [← extChartAt_source I]
      rw [extChartAt_prod]
      exact ⟨hq,mem_extChartAt_source _⟩
  let A₀ := (collarCoordinateEquiv q₀.2 q₀.2 (mem_extChartAt_source _)).trans
    (u.referenceDifferentialEquiv (p q₀.1).positive (p q₀.1).f q₀.2)
  have hC₀ : C q₀ = A₀.toContinuousLinearMap := hC q₀ (mem_extChartAt_source _)
  have hsmooth := (contDiffAt_operatorNormal (m := (∞ : WithTop ℕ∞)) A₀
    (depthCovector d) (v₀ := inwardVector d) (by rfl)).contMDiffAt
  rw [← hC₀] at hsmooth
  have hh := hsmooth.comp q₀ hd
  apply hh.congr_of_eventuallyEq
  have hnear : ∀ᶠ q : P × N in 𝓝 q₀,
      q.2 ∈ (extChartAt (𝓡 (d-1)) q₀.2).source :=
    continuous_snd.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _)
  filter_upwards [hnear] with q hq
  change (p q.1).normal.map q.2 = operatorNormal (depthCovector d) (C q)
  rw [hC q hq, operatorNormal_equiv, dualConormal_collarCoordinateEquiv]
  exact u.normal_eq_referenceFormula (p q₀.1).positive
    ((p q₀.1).boundary_eq.trans (p q.1).boundary_eq.symm) (p q.1).collar (p q.1).positive q.2

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.contMDiff_normal_joint do
    unless allowed.contains ax do
      throwError "joint normal smoothness depends on forbidden axiom {ax}"
