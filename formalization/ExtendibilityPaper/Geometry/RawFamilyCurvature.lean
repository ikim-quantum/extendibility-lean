import ExtendibilityPaper.Geometry.RawFamilyNormal
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! Uniform curvature for compact genuinely smooth families, constructed from
one fixed source collar. No collars or curvature bounds on the target family
are hypotheses. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar
open OutwardNormalFamily
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- Ambient extension of the actual boundary shape operator. -/
def ambientShape (u : f.InnerNormalCollar normal R) (hR : 0<R)
    (g : ImmersedRegion d M N) (n : g.UnitNormal) (x : N) :
    Ambient d →L[ℝ] Ambient d :=
  (n.derivative x).comp ((ContinuousLinearMap.fst ℝ (Ambient (d-1)) (Ambient 1)).comp
    (u.referenceDifferentialEquiv hR g x).symm.toContinuousLinearMap)

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
theorem ambientShape_boundaryDerivative (u : f.InnerNormalCollar normal R) (hR : 0<R)
    (g : ImmersedRegion d M N) (n : g.UnitNormal) (hb : f.boundary=g.boundary)
    (x : N) (v : TangentSpace (𝓡 (d-1)) x) :
    u.ambientShape hR g n x (g.boundaryDerivative x v)=n.derivative x v := by
  have he : u.referenceDifferentialEquiv hR g x (v,0)=g.boundaryDerivative x v := by
    rw [u.referenceDifferentialEquiv_apply hR, u.reference_physical_tangent hR hb]
  rw [←he]
  change n.derivative x (((u.referenceDifferentialEquiv hR g x).symm
    (u.referenceDifferentialEquiv hR g x (v,0))).1)=n.derivative x v
  rw [ContinuousLinearEquiv.symm_apply_apply]

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
variable {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
variable {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]

theorem continuous_ambientShape (u : f.InnerNormalCollar normal R) (hR : 0<R)
    (g : P → ImmersedRegion d M N) (n : ∀q, (g q).UnitNormal)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞ (fun q : P×M => (g q.1).map q.2))
    (hN : ContMDiff (IP.prod (𝓡 (d-1))) (𝓡 d) ∞ (fun q : P×N => (n q.1).map q.2)) :
    Continuous (fun q : P×N => u.ambientShape hR (g q.1) (n q.1) q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q₀
  let I := (𝓡 (d - 1)).prod (𝓡∂ 1)
  let J := IP.prod (𝓡 (d - 1))
  let G : (P × N) → N × EuclideanHalfSpace 1 → Ambient d :=
    fun q z => (g q.1).map (u.chart z)
  let h : P × N → N × EuclideanHalfSpace 1 := fun q => (q.2, 0)
  let C := inTangentCoordinates I (𝓡 d) h (fun q => G q (h q))
    (fun q => mfderiv I (𝓡 d) (G q) (h q)) q₀
  have hu : ContMDiffAt I (𝓡∂ d) ∞ u.chart (h q₀) :=
    (u.smooth _ (u.boundary_mem_source hR q₀.2)).contMDiffAt
      (u.chart.open_source.mem_nhds (u.boundary_mem_source hR q₀.2))
  have hG : ContMDiffAt (J.prod I) (𝓡 d) ∞ (Function.uncurry G) (q₀, h q₀) :=
    hF.contMDiffAt.comp _
      ((contMDiffAt_fst.comp (q₀, h q₀) contMDiffAt_fst).prodMk
        (hu.comp (q₀, h q₀) contMDiffAt_snd))
  have hd : ContMDiffAt J 𝓘(ℝ, (Ambient (d - 1) × Ambient 1) →L[ℝ] Ambient d) ∞ C q₀ :=
    hG.mfderiv G h (contMDiffAt_snd.prodMk contMDiffAt_const) (by simp)
  have hC (q : P × N) (hq : q.2 ∈ (extChartAt (𝓡 (d - 1)) q₀.2).source) :
      C q = ((collarCoordinateEquiv q₀.2 q.2 hq).trans
        (u.referenceDifferentialEquiv hR (g q.1) q.2)).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    dsimp only [C]
    rw [inTangentCoordinates_eq _ _ _ (x₀ := q₀) (x := q) ?_ (by exact Set.mem_univ _)]
    · rw [tangentBundleCore_coordChange_model_space]
      change (mfderiv I (𝓡 d) (G q) (h q)) _ = _
      exact (u.referenceDifferentialEquiv_apply hR (g q.1) q.2 _).symm
    · change (q.2, (0 : EuclideanHalfSpace 1)) ∈
        (chartAt _ (q₀.2, (0 : EuclideanHalfSpace 1))).source
      rw [← extChartAt_source I, extChartAt_prod]
      exact ⟨hq, mem_extChartAt_source _⟩
  let A₀ := (collarCoordinateEquiv q₀.2 q₀.2 (mem_extChartAt_source _)).trans
    (u.referenceDifferentialEquiv hR (g q₀.1) q₀.2)
  have hC₀ : C q₀ = A₀.toContinuousLinearMap := hC q₀ (mem_extChartAt_source _)
  let H : (P×N) → N×EuclideanHalfSpace 1 → Ambient d :=
    fun q z => (n q.1).map z.1
  let D := inTangentCoordinates I (𝓡 d) h (fun q => H q (h q))
    (fun q => mfderiv I (𝓡 d) (H q) (h q)) q₀
  have hH : ContMDiffAt (J.prod I) (𝓡 d) ∞ (Function.uncurry H) (q₀,h q₀) :=
    hN.contMDiffAt.comp _
      ((contMDiffAt_fst.comp (q₀,h q₀) contMDiffAt_fst).prodMk
        (contMDiffAt_fst.comp (q₀,h q₀) contMDiffAt_snd))
  have hD : ContMDiffAt J 𝓘(ℝ, (Ambient (d-1)×Ambient 1) →L[ℝ] Ambient d) ∞ D q₀ :=
    hH.mfderiv H h (contMDiffAt_snd.prodMk contMDiffAt_const) (by simp)
  have hi := (contDiffAt_map_inverse A₀ (n := (∞ : WithTop ℕ∞))).continuousAt
  rw [←hC₀] at hi
  have hh := hD.continuousAt.clm_comp (hi.comp hd.continuousAt)
  apply hh.congr_of_eventuallyEq
  have hnear : ∀ᶠ q : P×N in 𝓝 q₀,
      q.2 ∈ (extChartAt (𝓡 (d-1)) q₀.2).source :=
    continuous_snd.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _)
  filter_upwards [hnear] with q hq
  dsimp only [Function.comp_apply]
  rw [hC q hq]
  simp only [ContinuousLinearMap.inverse_equiv]
  apply ContinuousLinearMap.ext
  intro v
  dsimp only [ContinuousLinearMap.comp_apply]
  have he : D q = ((n q.1).derivative q.2).comp
      ((ContinuousLinearMap.fst ℝ (Ambient (d-1)) (Ambient 1)).comp
        (collarCoordinateEquiv q₀.2 q.2 hq).toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro w
    dsimp only [D]
    rw [inTangentCoordinates_eq _ _ _ (x₀ := q₀) (x := q) ?_ (by exact Set.mem_univ _)]
    · rw [tangentBundleCore_coordChange_model_space]
      change (mfderiv I (𝓡 d) (H q) (h q)) _ = _
      have hm := mfderiv_comp (h q) ((n q.1).map.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
        (mdifferentiableAt_fst (I := 𝓡 (d-1)) (I' := 𝓡∂ 1))
      change mfderiv I (𝓡 d) (H q) (h q) = _ at hm
      rw [hm, mfderiv_fst]
      rfl
    · change (q.2,(0:EuclideanHalfSpace 1)) ∈ (chartAt _ (q₀.2,(0:EuclideanHalfSpace 1))).source
      rw [←extChartAt_source I, extChartAt_prod]
      exact ⟨hq,mem_extChartAt_source _⟩
  rw [he]
  change (n q.1).derivative q.2 ((u.referenceDifferentialEquiv hR (g q.1) q.2).symm v).1 =
    (n q.1).derivative q.2 ((collarCoordinateEquiv q₀.2 q.2 hq)
      ((collarCoordinateEquiv q₀.2 q.2 hq).symm
        ((u.referenceDifferentialEquiv hR (g q.1) q.2).symm v))).1
  rw [ContinuousLinearEquiv.apply_symm_apply]


/-- One positive radius controls the actual normal derivative for every
member of a compact smooth family. -/
theorem exists_uniform_curvatureBound [CompactSpace P] [CompactSpace N]
    (u : f.InnerNormalCollar normal R) (hR : 0<R)
    (g : P → ImmersedRegion d M N) (n : ∀q, (g q).UnitNormal)
    (hb : ∀q, f.boundary=(g q).boundary)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞ (fun q : P×M => (g q.1).map q.2))
    (hN : ContMDiff (IP.prod (𝓡 (d-1))) (𝓡 d) ∞ (fun q : P×N => (n q.1).map q.2)) :
    ∃ κ : ℝ, 0<κ ∧ ∀q, (g q).CurvatureBound (n q) κ := by
  obtain ⟨K,hK⟩ := (isCompact_univ : IsCompact (Set.univ : Set (P×N))).exists_bound_of_continuousOn
    (u.continuous_ambientShape hR g n hF hN).continuousOn
  have hpos : 0<max 1 K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(max 1 K)⁻¹,inv_pos.mpr hpos,?_⟩
  intro q x v
  have hnorm := (u.ambientShape hR (g q) (n q) x).le_opNorm ((g q).boundaryDerivative x v)
  rw [u.ambientShape_boundaryDerivative hR (g q) (n q) (hb q)] at hnorm
  have hbound : ‖(n q).derivative x v‖ ≤ max 1 K * ‖(g q).boundaryDerivative x v‖ :=
    hnorm.trans (mul_le_mul_of_nonneg_right ((hK (q,x) (Set.mem_univ _)).trans
      (le_max_right _ _)) (norm_nonneg _))
  calc
    (max 1 K)⁻¹ * ‖(n q).derivative x v‖ ≤
        (max 1 K)⁻¹ * (max 1 K * ‖(g q).boundaryDerivative x v‖) :=
      mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hpos.le)
    _ = ‖(g q).boundaryDerivative x v‖ := by rw [←mul_assoc,inv_mul_cancel₀ hpos.ne',one_mul]

/-- Raw smooth immersions acquire their normals from the one reference
collar; the resulting curvature bound is uniform over compact parameters. -/
theorem exists_uniform_inducedNormal_curvatureBound [CompactSpace P] [CompactSpace N]
    (u : f.InnerNormalCollar normal R) (hR : 0<R)
    (g : P → ImmersedRegion d M N) (hb : ∀q, f.boundary=(g q).boundary)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞ (fun q : P×M => (g q.1).map q.2)) :
    ∃ κ : ℝ, 0<κ ∧ ∀q, (g q).CurvatureBound (u.inducedNormal hR (g q) (hb q)) κ :=
  u.exists_uniform_curvatureBound hR g (fun q => u.inducedNormal hR (g q) (hb q)) hb hF
    (u.contMDiff_inducedNormal_joint hR g hb hF)

end ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.ambientShape_boundaryDerivative,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.continuous_ambientShape,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_curvatureBound,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_inducedNormal_curvatureBound] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
