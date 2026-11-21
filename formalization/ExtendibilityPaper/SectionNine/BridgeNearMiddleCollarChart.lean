import ExtendibilityPaper.SectionNine.BridgeReferenceQuotientCharts

/-! The radial collar of an open face chart is a smooth chart of the ambient
space.

For an open face chart `F` on `U` the radial product
`outerCollar F (t,x) = (1 - t) • F x` is injective on `|t| < 1`, `x ∈ U`,
smooth and regular there: the derivative of `F` is tangent to the sphere and
injective, and the radial direction is normal. By the inverse function
theorem it is an open partial homeomorphism with a smooth inverse. Its zero
section is the chart and its first coordinate is one minus the norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry

/-- An injective smooth map with injective derivative on an open set of a
space of the same dimension is an open partial homeomorphism with smooth
inverse. -/
theorem chart_of_injOn_regular {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (dim : Module.finrank ℝ X = Module.finrank ℝ Y) {f : X → Y} {W : Set X} (op : IsOpen W)
    (inj : InjOn f W) (sm : ContDiffOn ℝ ∞ f W) (reg : ∀ x ∈ W, Injective (fderiv ℝ f x)) :
    ∃ e : OpenPartialHomeomorph X Y, e.source = W ∧ (∀ x, e x = f x) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have smAt {x : X} (hx : x ∈ W) : ContDiffAt ℝ ∞ f x := sm.contDiffAt (op.mem_nhds hx)
  have localDeriv {x : X} (hx : x ∈ W) :
      ∃ L : X ≃L[ℝ] Y, HasFDerivAt f L.toContinuousLinearMap x := by
    obtain ⟨L,eq⟩ : (fderiv ℝ f x).IsInvertible :=
      ⟨((fderiv ℝ f x).toLinearMap.linearEquivOfInjective (reg x hx) dim).toContinuousLinearEquiv,
        rfl⟩
    exact ⟨L,eq ▸ ((smAt hx).differentiableAt (by simp)).hasFDerivAt⟩
  have loc : IsLocalHomeomorphOn f W := by
    intro x hx
    obtain ⟨L,hL⟩ := localDeriv hx
    exact ⟨(smAt hx).toOpenPartialHomeomorph f hL (by simp),
      (smAt hx).mem_toOpenPartialHomeomorph_source hL (by simp),rfl⟩
  have hOpen : IsOpenMap (W.domRestrict f) := by
    apply IsLocalHomeomorph.isOpenMap
    apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    exact loc.comp op.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      (fun x _ => x.property)
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (inj.toPartialEquiv f W) sm.continuousOn hOpen op
  refine ⟨e,rfl,fun _ => rfl,sm,?_⟩
  intro y hy
  obtain ⟨L,hL⟩ := localDeriv (e.map_target hy)
  exact (e.contDiffAt_symm hy hL (smAt (e.map_target hy))).contDiffWithinAt

variable {m : ℕ}
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m
local notation "V" => Ambient (m+1)

/-- The ambient values of an open face chart are smooth. -/
theorem OpenFaceChartOn.contDiffOn_val {F : E → S} {U : Set E} (c : OpenFaceChartOn F U) :
    ContDiffOn ℝ ∞ (fun x => (F x : V)) U :=
  contMDiffOn_iff_contDiffOn.mp
    ((RoundBall.contMDiff_boundary_coe (m+1)).comp_contMDiffOn c.smooth)

theorem OpenFaceChartOn.hasFDerivAt_val {F : E → S} {U : Set E} (c : OpenFaceChartOn F U)
    {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => (F y : V)) (fderiv ℝ (fun y => (F y : V)) x) x :=
  ((c.contDiffOn_val.contDiffAt (c.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt

/-- The ambient derivative of an open face chart is injective. -/
theorem OpenFaceChartOn.fderiv_val_injective {F : E → S} {U : Set E} (c : OpenFaceChartOn F U)
    {x : E} (hx : x ∈ U) : Injective (fderiv ℝ (fun y => (F y : V)) x) := by
  have dι : MDifferentiableAt (𝓡 m) (𝓡 (m+1)) (fun n : S => (n : V)) (F x) :=
    (RoundBall.contMDiff_boundary_coe (m+1)).contMDiffAt.mdifferentiableAt (by simp)
  have dF : MDifferentiableAt (𝓡 m) (𝓡 m) F x :=
    (c.smooth.contMDiffAt (c.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have comp := mfderiv_comp x dι dF
  have bridge : mfderiv (𝓡 m) (𝓡 (m+1)) ((fun n : S => (n : V)) ∘ F) x =
      fderiv ℝ (fun y => (F y : V)) x := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [←bridge,comp]
  exact (RoundBall.boundary_coe_derivative_injective (d:=m+1) (F x)).comp (c.regular x hx)

/-- The ambient derivative of an open face chart is tangent to the sphere. -/
theorem OpenFaceChartOn.inner_fderiv_val {F : E → S} {U : Set E} (c : OpenFaceChartOn F U)
    {x : E} (hx : x ∈ U) (ξ : E) :
    ⟪(F x : V),fderiv ℝ (fun y => (F y : V)) x ξ⟫_ℝ = 0 := by
  have hG := c.hasFDerivAt_val hx
  have h := hG.inner ℝ hG
  have const : (fun y : E => ⟪(F y : V),(F y : V)⟫_ℝ) = fun _ => (1:ℝ) := by
    funext y
    rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp (F y).property,one_pow]
  rw [const] at h
  have app := congrArg (fun L : E →L[ℝ] ℝ => L ξ) (h.unique (hasFDerivAt_const (1:ℝ) x))
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,fderivInnerCLM_apply,
    zero_apply] at app
  rw [real_inner_comm (F x : V)] at app
  linarith

theorem outerCollar_zero (F : E → S) (x : E) : outerCollar F (0,x) = (F x : V) := by
  simp [outerCollar]

/-- The radial collar of an open face chart is an open smooth chart of the
ambient space with a smooth inverse. -/
theorem OpenFaceChartOn.exists_outerCollar_chart {F : E → S} {U : Set E}
    (c : OpenFaceChartOn F U) :
    ∃ b : OpenPartialHomeomorph P V, b.source = {p : P | |p.1| < 1 ∧ p.2 ∈ U} ∧
      (∀ p, b p = outerCollar F p) ∧ ContDiffOn ℝ ∞ b b.source ∧
      ContDiffOn ℝ ∞ b.symm b.target := by
  have dim : Module.finrank ℝ P = Module.finrank ℝ V := by
    simp [add_comm]
  have op : IsOpen {p : P | |p.1| < 1 ∧ p.2 ∈ U} :=
    (isOpen_lt continuous_fst.abs continuous_const).inter (c.isOpen.preimage continuous_snd)
  have unit (x : E) : ‖(F x : V)‖ = 1 := mem_sphere_zero_iff_norm.mp (F x).property
  refine chart_of_injOn_regular dim op ?_ ?_ ?_
  · intro p hp q hq eq
    have np := norm_outerCollar F (p:=p) (abs_lt.mp hp.1).2.le
    have nq := norm_outerCollar F (p:=q) (abs_lt.mp hq.1).2.le
    have first : p.1 = q.1 := by
      rw [eq,nq] at np
      linarith
    have ne : (1-p.1) ≠ 0 := by linarith [(abs_lt.mp hp.1).2]
    have val : (F p.2 : V) = (F q.2 : V) := by
      apply smul_right_injective V ne
      change outerCollar F p = (1-p.1) • (F q.2 : V)
      rw [eq,first]
      rfl
    exact Prod.ext first (c.injOn hp.2 hq.2 (Subtype.ext val))
  · exact (contDiff_const.sub contDiff_fst).contDiffOn.smul
      (c.contDiffOn_val.comp contDiff_snd.contDiffOn (fun p hp => hp.2))
  · intro p hp
    have hG := c.hasFDerivAt_val hp.2
    have hc : HasFDerivAt (fun q : P => 1-q.1) (-(ContinuousLinearMap.fst ℝ ℝ E)) p :=
      (hasFDerivAt_fst (𝕜:=ℝ) (p:=p)).const_sub 1
    have hf : HasFDerivAt (fun q : P => (F q.2 : V))
        ((fderiv ℝ (fun y => (F y : V)) p.2).comp (ContinuousLinearMap.snd ℝ ℝ E)) p :=
      HasFDerivAt.comp (g := fun y => (F y : V)) (f := Prod.snd) p hG hasFDerivAt_snd
    have hR := hc.smul hf
    have der : fderiv ℝ (outerCollar F) p = _ := hR.fderiv
    rw [der,injective_iff_map_eq_zero]
    intro v hv
    have expand : (1-p.1) • fderiv ℝ (fun y => (F y : V)) p.2 v.2 + (-v.1) • (F p.2 : V) = 0 := by
      simpa using hv
    have tangent := c.inner_fderiv_val hp.2 v.2
    have ip := congrArg (fun w : V => ⟪(F p.2 : V),w⟫_ℝ) expand
    simp only [inner_add_right,real_inner_smul_right,tangent,mul_zero,zero_add,
      real_inner_self_eq_norm_sq,unit,one_pow,mul_one,inner_zero_right] at ip
    have v1 : v.1 = 0 := by linarith
    rw [v1,neg_zero,zero_smul,add_zero] at expand
    have ne : (1-p.1) ≠ 0 := by linarith [(abs_lt.mp hp.1).2]
    have v2 := (injective_iff_map_eq_zero _).mp (c.fderiv_val_injective hp.2) v.2
      ((smul_eq_zero.mp expand).resolve_left ne)
    exact Prod.ext v1 v2

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.chart_of_injOn_regular,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.OpenFaceChartOn.exists_outerCollar_chart] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
