import ExtendibilityPaper.Geometry.TameGrowthSelectedCircuit
import ExtendibilityPaper.Geometry.TameGrowthBranchClopen
import ExtendibilityPaper.Geometry.WorkingCollarSelectedCut

/-! Literal admitted selected growth on the actual compact completion.
Every retained gate has its full standard reference-ball branch inside the
selected six-radius witness. Branch confinement is derived, not assumed. -/
noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff ENNReal
namespace ExtendibilityPaper.Geometry.WorkingCollar
open MicroRecipe
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- Standard physical configuration with a full admitted source branch
inside the literal selected witness. -/
def SelectedCompletedBallRealization (f : ImmersedRegion d M N) (normal : f.UnitNormal)
    (a micro r : ℝ) (K : Set N) (w : ℝ) (gate : Gate (Completion f.boundary a)) : Prop :=
  ∃ cfg ∈ standardScheduledConfigurations d micro r,
    gate.image (extendedMap f normal a) = cfg.toGate ∧
    InjOn (extendedMap f normal a) gate.support ∧
    ∃ c ∈ cfg.support, cfg.support ⊆ ball c r ∧
    ∃ branch : ball c r → Completion f.boundary a,
      IsOpenEmbedding branch ∧
      (∀z, extendedMap f normal a (branch z) = z.val) ∧
      gate.support ⊆ range branch ∧ range branch ⊆ selectedWitnessRegion f.boundary a K w

theorem SelectedCompletedBallRealization.forget {a micro r w : ℝ} {K : Set N}
    {g : Gate (Completion f.boundary a)}
    (h : SelectedCompletedBallRealization f normal a micro r K w g) :
    CompletedBallRealization f normal a micro r g := by
  obtain ⟨cfg,hcfg,hi,hj,c,hc,hball,branch,ho,hr,hs,_⟩ := h
  exact ⟨cfg,hcfg,hi,hj,c,hc,hball,branch,ho,hr,hs⟩

/-- Literal three-region readouts on the selected full branch, ready for
finite occurrence constraints without any identification of other sheets. -/
theorem SelectedCompletedBallRealization.exists_exact_branch {a micro r w : ℝ} {K : Set N}
    {g : Gate (Completion f.boundary a)}
    (h : SelectedCompletedBallRealization f normal a micro r K w g) :
    ∃ cfg ∈ standardScheduledConfigurations d micro r,
    ∃ c ∈ cfg.support, cfg.support ⊆ ball c r ∧
    ∃ branch : ball c r → Completion f.boundary a,
      IsOpenEmbedding branch ∧ (∀z, extendedMap f normal a (branch z) = z.val) ∧
      g.support = range branch ∩ extendedMap f normal a ⁻¹' cfg.support ∧
      g.input = range branch ∩ extendedMap f normal a ⁻¹' cfg.input ∧
      g.output = range branch ∩ extendedMap f normal a ⁻¹' cfg.output ∧
      range branch ⊆ selectedWitnessRegion f.boundary a K w := by
  obtain ⟨cfg,hcfg,himage,_hinj,c,hc,hball,branch,hopen,hright,hcontain,hselected⟩ := h
  obtain ⟨hs,hi,ho⟩ := Gate.sets_eq_branch_preimage (extendedMap f normal a) branch hright hcontain himage
  exact ⟨cfg,hcfg,c,hc,hball,branch,hopen,hright,hs,hi,ho,hselected⟩

/-- Admission of the original gate and actual retained-component selection
imply admission of its complete branch on the selected host. -/
theorem transferGate_selectedBallRealization [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M] (u : f.InnerNormalCollar normal R)
    (a b : ℝ) {r micro : ℝ} (hr : 0<r)
    (ha : 8*r≤a) (hb : 8*r≤b) (hbR : b<R) {K : Set N} (hK : IsClopen K)
    {gate : Gate (N × ℝ)} (hgate : f.StandardBallRealization normal micro r gate)
    (hkeep : Disjoint gate.support (Prod.fst ⁻¹' K)) :
    SelectedCompletedBallRealization f normal a micro r K (6*r) (transferGate u a b gate) := by
  obtain ⟨cfg,hcfg,himage,hinj,c,hcenter,hsupport,branch,hopen,hright,hcontain,hvertical⟩ := hgate
  have ha0 : 0≤a := by linarith
  have hb0 : 0<b := by linarith
  have hband (z : ball c r) : (branch z).2 ∈ Icc (-b) a := by
    obtain ⟨hl,hu⟩ := abs_lt.mp (hvertical z)
    constructor <;> linarith
  have hstrip (z : ball c r) : -b<(branch z).2 := by
    linarith [(abs_lt.mp (hvertical z)).1]
  have hgateBand : gate.support ⊆ sourceBand a b := by
    rintro x hx
    obtain ⟨z,rfl⟩ := hcontain hx
    exact hband z
  refine ⟨cfg,hcfg,
    (transferGate_physical_image_unclipped u a b hb0.le hbR gate hgateBand).trans himage,
    transferGate_physical_injOn u a b hb0.le hbR gate hinj,c,hcenter,hsupport,
    completeSourceBranch u a b branch hband,
    completeSourceBranch_isOpenEmbedding u a b ha0 hb0 hbR branch hband hstrip hopen,
    completeSourceBranch_rightInverse u a b hb0.le hbR branch hband hright,
    transferGate_support_subset_completeBranch u a b branch hband hcontain,?_⟩
  exact admitted_completeSourceBranch_subset_selected u a b (6*r) branch hopen hband hK
    gate cfg.toGate himage hcenter hcontain hkeep (fun z => (abs_lt.mp (hvertical z)).2)

end ExtendibilityPaper.Geometry.WorkingCollar
namespace ExtendibilityPaper.Geometry.ImmersedRegion
open WorkingCollar TameGrowth
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N] [CompactSpace N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- Actual selected macro growth with full standard admitted branches in the
selected six-radius host and the original dimension-controlled layer depth. -/
theorem CurvatureBound.exists_selected_admitted_completion_circuit_eight
    (hc : f.CurvatureBound normal R) (u : f.InnerNormalCollar normal R)
    {r micro : ℝ} (hr : 0<r) (hscale : 256*r≤R) (hmicro : 0<micro)
    (hmicroMax : micro≤r/(294912*(packingBound d 32 : ℝ)^2))
    (K : Set N) (hK : IsClopen K) :
    ∃ C : Circuit (Completion f.boundary (8*r)),
      C.length = 61440*(packingBound d 32)^2 ∧
      C.Transforms (selectedCut u (8*r) (8*r) K (-2*r))
        (selectedCut u (8*r) (8*r) K (3*r)) ∧
      ∀ L∈C, ∀j, SelectedCompletedBallRealization f normal (8*r) micro r K (6*r) (L.gate j) := by
  have hb : 0≤8*r := by linarith
  have hbR : 8*r<R := by linarith
  obtain ⟨C₀,hlen,hrun,hgate,_hband,_hcore,hkeep,_hbound⟩ :=
    hc.exists_selected_standard_macro_circuit hr hscale hmicro hmicroMax K hK
  let C := C₀.outside (fixedCylinder K)
  refine ⟨transferCircuit u (8*r) (8*r) hb hbR C,?_,?_,?_⟩
  · rw [transferCircuit_length]
    exact hlen
  · apply transferCircuit_selected_transforms u (8*r) (8*r) hb hbR K
    convert hrun using 1 <;> ext z <;> rfl
  · intro L hL j
    obtain ⟨L₀,hL₀,rfl⟩ := transferCircuit_gate_provenance u (8*r) (8*r) hb hbR C hL
    exact transferGate_selectedBallRealization u (8*r) (8*r) hr le_rfl le_rfl hbR hK
      (hgate L₀ hL₀ j) (hkeep L₀ hL₀ j)

end ExtendibilityPaper.Geometry.ImmersedRegion
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.WorkingCollar.SelectedCompletedBallRealization.exists_exact_branch,
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferGate_selectedBallRealization,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_selected_admitted_completion_circuit_eight] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
