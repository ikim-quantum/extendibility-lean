import ExtendibilityPaper.Geometry.TameParameterSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact

/-!
# Stability of the differential-induced norm in the actual C¹ topology

Local tangent trivializations reduce the comparison to finite-dimensional
linear maps. Compact unit spheres make the local comparison uniform in tangent
directions; compactness of the source makes it uniform in the source point.
-/
noncomputable section
open scoped Manifold ContDiff
open Set Filter Topology
namespace ExtendibilityPaper.Geometry.TameParameterSpace

private theorem norm_compare_of_unit
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : E →L[ℝ] F) (ε : ℝ)
    (h : ∀ v : E, ‖v‖ = 1 →
      (1 - ε) * ‖B v‖ ≤ ‖A v‖ ∧ ‖A v‖ ≤ (1 + ε) * ‖B v‖) (v : E) :
    (1 - ε) * ‖B v‖ ≤ ‖A v‖ ∧ ‖A v‖ ≤ (1 + ε) * ‖B v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn.ne']
  have hh := h ((‖v‖⁻¹ : ℝ) • v) hw
  simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm] at hh
  constructor
  · apply (mul_le_mul_iff_right₀ (inv_pos.mpr hn)).mp
    simpa only [mul_left_comm] using hh.1
  · apply (mul_le_mul_iff_right₀ (inv_pos.mpr hn)).mp
    simpa only [mul_left_comm] using hh.2

/-- Nearby continuous linear maps have relatively close output norms whenever
the two maps agree and are injective at the central parameter. -/
theorem eventually_norm_compare
    {P E F : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : P → E →L[ℝ] F} {p : P}
    (hA : ContinuousAt A p) (hB : ContinuousAt B p)
    (heq : A p = B p) (hinj : Function.Injective (B p)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, ∀ v : E,
      (1 - ε) * ‖B q v‖ ≤ ‖A q v‖ ∧ ‖A q v‖ ≤ (1 + ε) * ‖B q v‖ := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  have hu : ∀ᶠ q in 𝓝 p, ∀ v ∈ Metric.sphere (0 : E) 1,
      (1 - ε) * ‖B q v‖ < ‖A q v‖ ∧ ‖A q v‖ < (1 + ε) * ‖B q v‖ := by
    apply (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hvn : ‖v‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hv
    have hv0 : v ≠ 0 := by intro h; simp [h] at hvn
    have hpos : 0 < ‖B p v‖ := norm_pos_iff.mpr (fun h ↦ hv0 (hinj (h.trans (map_zero _).symm)))
    have ha : ContinuousAt (fun q : P × E ↦ A q.1 q.2) (p, v) :=
      (hA.comp continuous_fst.continuousAt).clm_apply continuous_snd.continuousAt
    have hb : ContinuousAt (fun q : P × E ↦ B q.1 q.2) (p, v) :=
      (hB.comp continuous_fst.continuousAt).clm_apply continuous_snd.continuousAt
    have hlo := (hb.norm.const_mul (1 - ε)).eventually_lt ha.norm (by simpa only [heq] using
      (show (1 - ε) * ‖B p v‖ < ‖B p v‖ by nlinarith))
    have hhi := ha.norm.eventually_lt (hb.norm.const_mul (1 + ε)) (by simpa only [heq] using
      (show ‖B p v‖ < (1 + ε) * ‖B p v‖ by nlinarith))
    exact hlo.and hhi
  filter_upwards [hu] with q hq v
  exact norm_compare_of_unit (A q) (B q) ε
    (fun w hw ↦ ⟨(hq w (by simpa only [Metric.mem_sphere, dist_zero_right] using hw)).1.le,
      (hq w (by simpa only [Metric.mem_sphere, dist_zero_right] using hw)).2.le⟩) v

/-- A continuous family of fiberwise linear maps, injective at the central
parameter, has uniformly close relative output norms over a compact base.
This is a consequence of bundle trivializations, not a metric-comparison
hypothesis or a compact-unit-bundle assumption. -/
theorem eventually_norm_compare_bundle
    {P X F G : Type*} {E : X → Type*}
    [TopologicalSpace P] [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    (D : P → ∀ x, E x →L[ℝ] G)
    (hD : Continuous (fun z : P × Bundle.TotalSpace F E ↦ D z.1 z.2.1 z.2.2))
    (p : P) (hinj : ∀ x, Function.Injective (D p x)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, ∀ x (v : E x),
      (1 - ε) * ‖D p x v‖ ≤ ‖D q x v‖ ∧ ‖D q x v‖ ≤ (1 + ε) * ‖D p x v‖ := by
  have hall : ∀ᶠ q in 𝓝 p, ∀ x ∈ (Set.univ : Set X), ∀ v : E x,
      (1 - ε) * ‖D p x v‖ ≤ ‖D q x v‖ ∧ ‖D q x v‖ ≤ (1 + ε) * ‖D p x v‖ := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    let e := trivializationAt F E x
    have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F E x
    let A : P × X → F →L[ℝ] G := fun z ↦ (D z.1 z.2).comp (e.symmL ℝ z.2)
    have hA : ContinuousAt A (p, x) := by
      apply continuousAt_clm_apply.mpr
      intro w
      have hs : ContinuousAt (fun y ↦ (⟨y, e.symmL ℝ y w⟩ : Bundle.TotalSpace F E)) x := by
        apply (e.continuousAt_symm_prodMk_left (v := w) hx).congr_of_eventuallyEq
        filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
        rw [e.symmL_apply hy, e.mk_symm hy]
      have hpair : ContinuousAt
          (fun z : P × X ↦ (z.1, (⟨z.2, e.symmL ℝ z.2 w⟩ : Bundle.TotalSpace F E)))
          (p, x) := continuous_fst.continuousAt.prodMk
            (hs.comp (continuous_snd.continuousAt (x := (p, x))))
      exact hD.continuousAt.comp hpair
    have hB : ContinuousAt (fun z : P × X ↦ A (p, z.2)) (p, x) := by
      have hp : ContinuousAt (fun z : P × X ↦ (p, z.2)) (p, x) :=
        (continuous_const.prodMk continuous_snd).continuousAt
      have hh := Filter.Tendsto.comp hA hp
      exact hh
    have hi : Function.Injective (A (p, x)) := by
      intro v w hvw
      have hw : e.symmL ℝ x v = e.symmL ℝ x w := hinj x hvw
      have hweq := congrArg (e.continuousLinearMapAt ℝ x) hw
      simpa only [e.continuousLinearMapAt_symmL hx] using hweq
    have hh := eventually_norm_compare hA hB rfl hi hε
    have hbase : ∀ᶠ z : P × X in 𝓝 (p, x), z.2 ∈ e.baseSet :=
      continuous_snd.continuousAt (e.open_baseSet.mem_nhds hx)
    filter_upwards [hh, hbase] with z hz hb v
    have hv := hz (e.continuousLinearMapAt ℝ z.2 v)
    simpa only [A, ContinuousLinearMap.comp_apply, e.symmL_continuousLinearMapAt hb] using hv
  filter_upwards [hall] with q hq x v
  exact hq x (Set.mem_univ _) v

namespace Point
variable {d : ℕ} [NeZero d]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
  {b : SmoothBoundary d M N} {R : ℝ}

/-- The actual differential with its canonical ambient-valued target. -/
abbrev differential (p : Point b R) (x : M) : TangentSpace (𝓡∂ d) x →L[ℝ] Ambient d :=
  mfderiv (𝓡∂ d) (𝓡 d) p.f.map x

/-- Actual differential evaluation is jointly continuous in the encoded C¹
parameter and tangent vector. No continuity of an auxiliary metric is assumed. -/
theorem continuous_differential_eval :
    Continuous (fun z : Point b R × TangentBundle (𝓡∂ d) M ↦
      z.1.differential z.2.1 z.2.2) := by
  let : LocallyCompactSpace (TangentBundle (𝓡∂ d) M) :=
    Manifold.locallyCompact_of_finiteDimensional (𝓡∂ d).tangent
  have ht : Continuous (fun z : Point b R × TangentBundle (𝓡∂ d) M ↦
      z.1.tangentContinuous z.2) :=
    (continuous_tangentContinuous.comp continuous_fst).eval continuous_snd
  exact (tangentBundleModelSpaceHomeomorph (𝓡 d)).continuous.snd.comp ht

/-- For a compact source, the genuine C¹ topology controls the induced tangent
norm simultaneously at every point and in every direction. -/
theorem eventually_differential_norm_compare [CompactSpace M]
    (p : Point b R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, ∀ x (v : TangentSpace (𝓡∂ d) x),
      (1 - ε) * ‖p.differential x v‖ ≤ ‖q.differential x v‖ ∧
      ‖q.differential x v‖ ≤ (1 + ε) * ‖p.differential x v‖ :=
  eventually_norm_compare_bundle (F := Ambient d)
    (fun q x ↦ q.differential x)
    continuous_differential_eval p p.f.differential_injective hε

/-- The comparison holds throughout an actual open neighborhood of the fixed
immersion. The neighborhood may depend on its shape and the chosen tolerance. -/
theorem exists_open_differential_norm_compare [CompactSpace M]
    (p : Point b R) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (Point b R), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, ∀ x (v : TangentSpace (𝓡∂ d) x),
        (1 - ε) * ‖p.differential x v‖ ≤ ‖q.differential x v‖ ∧
        ‖q.differential x v‖ ≤ (1 + ε) * ‖p.differential x v‖ := by
  obtain ⟨U, hU, hUopen, hpU⟩ := mem_nhds_iff.mp (p.eventually_differential_norm_compare hε)
  exact ⟨U, hUopen, hpU, fun q hq ↦ hU hq⟩

end Point

end ExtendibilityPaper.Geometry.TameParameterSpace

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.TameParameterSpace.eventually_norm_compare,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.eventually_norm_compare_bundle,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_differential_eval,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.eventually_differential_norm_compare,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_differential_norm_compare] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
