import ExtendibilityPaper.Geometry.OutwardNormalFamilyCoordinates

/-!
# Outward normals for raw immersion families from one source collar

One genuine inward collar supplies source coordinates and their inward sign.
Every other immersion of the same source then has a canonical unit normal,
obtained by applying the inverse dual differential to the depth covector.
Joint smoothness is proved directly from the raw immersion family. No inward
collar or curvature bound for the other immersions is assumed here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology

namespace ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar
open OutwardNormalFamily

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- The inverse-dual depth normal uses only the reference source collar and
the new immersion's actual differential. -/
def inducedNormalValue (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : ImmersedRegion d M N) (x : N) : Ambient d :=
  -(‖dualConormal (u.referenceDifferentialEquiv hR g x) (depthCovector d)‖⁻¹ •
    dualConormal (u.referenceDifferentialEquiv hR g x) (depthCovector d))

theorem inducedNormalValue_norm (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : ImmersedRegion d M N) (x : N) : ‖u.inducedNormalValue hR g x‖ = 1 := by
  have hn := norm_ne_zero_iff.mpr
    (dualConormal_ne_zero (u.referenceDifferentialEquiv hR g x) (depthCovector d)
      (v₀ := inwardVector d) (by rfl))
  simp only [inducedNormalValue, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_norm, inv_mul_cancel₀ hn]

theorem inducedNormalValue_orthogonal (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : ImmersedRegion d M N) (hb : f.boundary = g.boundary)
    (x : N) (v : TangentSpace (𝓡 (d - 1)) x) :
    inner ℝ (g.boundaryDerivative x v) (u.inducedNormalValue hR g x) = 0 := by
  have hh := dualConormal_inner (u.referenceDifferentialEquiv hR g x)
    (depthCovector d) (v, 0)
  rw [u.referenceDifferentialEquiv_apply hR, u.reference_physical_tangent hR hb] at hh
  have hz : inner ℝ (g.boundaryDerivative x v)
      (dualConormal (u.referenceDifferentialEquiv hR g x) (depthCovector d)) = 0 := by
    rw [real_inner_comm]
    exact hh
  simp only [inducedNormalValue, inner_neg_right, real_inner_smul_right, hz,
    mul_zero, neg_zero]

/-- The induced normal is strictly opposite the physical inward reference
vector. This sign is proved without a collar for the new immersion. -/
theorem inducedNormalValue_inward (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : ImmersedRegion d M N) (x : N) :
    inner ℝ (u.referenceDifferentialEquiv hR g x (inwardVector d))
      (u.inducedNormalValue hR g x) < 0 := by
  have hh := dualConormal_inner (u.referenceDifferentialEquiv hR g x)
    (depthCovector d) (inwardVector d)
  have hpos : 0 < ‖dualConormal (u.referenceDifferentialEquiv hR g x) (depthCovector d)‖ :=
    norm_pos_iff.mpr (dualConormal_ne_zero _ _ (v₀ := inwardVector d) (by rfl))
  rw [real_inner_comm] at hh
  change inner ℝ _ _ = 1 at hh
  simp only [inducedNormalValue, inner_neg_right, real_inner_smul_right, hh, mul_one]
  exact neg_neg_of_pos (inv_pos.mpr hpos)

variable [IsManifold (𝓡 (d - 1)) ∞ N]

section Family
variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
variable {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
variable {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]

/-- Joint smoothness of the raw physical immersion family gives joint
smoothness of its inverse-dual normal. The family members need no collars. -/
theorem contMDiff_inducedNormalValue_joint (u : f.InnerNormalCollar normal R)
    (hR : 0 < R) (g : P → ImmersedRegion d M N)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
      (fun q : P × M => (g q.1).map q.2)) :
    ContMDiff (IP.prod (𝓡 (d - 1))) (𝓡 d) ∞
      (fun q : P × N => u.inducedNormalValue hR (g q.1) q.2) := by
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
  have hsmooth := (contDiffAt_operatorNormal (m := (∞ : WithTop ℕ∞)) A₀
    (depthCovector d) (v₀ := inwardVector d) (by rfl)).contMDiffAt
  rw [← hC₀] at hsmooth
  apply (hsmooth.comp q₀ hd).congr_of_eventuallyEq
  have hnear : ∀ᶠ q : P × N in 𝓝 q₀,
      q.2 ∈ (extChartAt (𝓡 (d - 1)) q₀.2).source :=
    continuous_snd.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _)
  filter_upwards [hnear] with q hq
  change u.inducedNormalValue hR (g q.1) q.2 = operatorNormal (depthCovector d) (C q)
  rw [hC q hq, operatorNormal_equiv, dualConormal_collarCoordinateEquiv]
  rfl

end Family

theorem contMDiff_inducedNormalValue (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : ImmersedRegion d M N) :
    ContMDiff (𝓡 (d - 1)) (𝓡 d) ∞ (u.inducedNormalValue hR g) := by
  have hF : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun q : ℝ × M => g.map q.2) := g.map.contMDiff.comp contMDiff_snd
  have hh : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 (d - 1))) (𝓡 d) ∞
      (fun q : ℝ × N => u.inducedNormalValue hR g q.2) :=
    u.contMDiff_inducedNormalValue_joint (IP := 𝓘(ℝ, ℝ)) hR (fun _ : ℝ => g) hF
  have hslice : ContMDiff (𝓡 (d - 1)) ((𝓘(ℝ, ℝ)).prod (𝓡 (d - 1))) ∞
      (fun x : N => ((0 : ℝ), x)) := contMDiff_const.prodMk contMDiff_id
  have hcomp := hh.comp hslice
  exact hcomp.congr (fun _ => rfl)

/-- A genuine smooth unit normal for every immersion with the reference
source boundary, without any assumed collar for that immersion. -/
def inducedNormal (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : ImmersedRegion d M N) (hb : f.boundary = g.boundary) : g.UnitNormal where
  map := ⟨u.inducedNormalValue hR g, u.contMDiff_inducedNormalValue hR g⟩
  norm_one := u.inducedNormalValue_norm hR g
  orthogonal := u.inducedNormalValue_orthogonal hR g hb

@[simp] theorem inducedNormal_map (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : ImmersedRegion d M N) (hb : f.boundary = g.boundary) (x : N) :
    (u.inducedNormal hR g hb).map x = u.inducedNormalValue hR g x := rfl

/-- The constructed normal agrees with any normal that actually admits an
inward collar for the new immersion. -/
theorem inducedNormal_eq_of_innerCollar (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : ImmersedRegion d M N) (hb : f.boundary = g.boundary)
    {normal' : g.UnitNormal} {S : ℝ} (w : g.InnerNormalCollar normal' S) (hS : 0 < S) :
    u.inducedNormal hR g hb = normal' := by
  have hm : (u.inducedNormal hR g hb).map = normal'.map := by
    apply ContMDiffMap.ext
    intro x
    exact (u.normal_eq_referenceFormula hR hb w hS x).symm
  cases normal'
  cases hm
  rfl

section Family
variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
variable {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
variable {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]

theorem contMDiff_inducedNormal_joint (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : P → ImmersedRegion d M N) (hb : ∀ q, f.boundary = (g q).boundary)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
      (fun q : P × M => (g q.1).map q.2)) :
    ContMDiff (IP.prod (𝓡 (d - 1))) (𝓡 d) ∞
      (fun q : P × N => (u.inducedNormal hR (g q.1) (hb q.1)).map q.2) :=
  u.contMDiff_inducedNormalValue_joint hR g hF

end Family
end ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.inducedNormalValue_norm,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.inducedNormalValue_orthogonal,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.inducedNormalValue_inward,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.contMDiff_inducedNormalValue_joint,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.inducedNormal,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.inducedNormal_eq_of_innerCollar,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.contMDiff_inducedNormal_joint] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
