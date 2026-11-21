import ExtendibilityPaper.Geometry.TameGrowthReconstructionGeometry
import ExtendibilityPaper.Geometry.TameGrowthCompletionAdmission

/-!
# Reconstruction inside the strict working witness

The actual source reconstruction is transferred into the width-eight working
completion. Each complete physical reference ball has an open embedded branch
inside the strict height-two witness region. The branch realizes all three
gate sets exactly, so admission does not discard points outside gate support.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff ENNReal NNReal

namespace ExtendibilityPaper.Geometry.WorkingCollar

open TameGrowth MicroRecipe

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- A complete canonical reference-ball branch contained in the strict
working witness, with exact physical image and faithful source support. -/
def CompletedWitnessBallRealization (f : ImmersedRegion d M N) (normal : f.UnitNormal)
    (a micro r₁ w : ℝ) (gate : Gate (Completion f.boundary a)) : Prop :=
  ∃ cfg ∈ standardScheduledConfigurations d micro r₁,
    gate.image (extendedMap f normal a) = cfg.toGate ∧
    Set.InjOn (extendedMap f normal a) gate.support ∧
    ∃ c ∈ cfg.support, cfg.support ⊆ ball c r₁ ∧
    ∃ branch : ball c r₁ → Completion f.boundary a,
      IsOpenEmbedding branch ∧
      (∀ z, extendedMap f normal a (branch z) = z.val) ∧
      gate.support ⊆ Set.range branch ∧
      Set.range branch ⊆ witnessRegion f.boundary a w

theorem CompletedWitnessBallRealization.toCompletedBallRealization
    {a micro r₁ w : ℝ} {gate : Gate (Completion f.boundary a)}
    (h : CompletedWitnessBallRealization f normal a micro r₁ w gate) :
    CompletedBallRealization f normal a micro r₁ gate := by
  obtain ⟨cfg,hcfg,himage,hinj,c,hcenter,hsupport,branch,hopen,hright,hcontain,_⟩ := h
  exact ⟨cfg,hcfg,himage,hinj,c,hcenter,hsupport,branch,hopen,hright,hcontain⟩

/-- A source branch strictly below outward height `w` lies in the strict
witness after attachment, including its entire physical-ball domain. -/
theorem completeSourceBranch_range_subset_witnessRegion
    (u : f.InnerNormalCollar normal R) (a b : ℝ) {w : ℝ} (hw : 0 < w)
    {V : Set (Ambient d)} (branch : V → N × ℝ)
    (hband : ∀ z, (branch z).2 ∈ Icc (-b) a)
    (hupper : ∀ z, (branch z).2 < w) :
    Set.range (completeSourceBranch u a b branch hband) ⊆ witnessRegion f.boundary a w := by
  rintro p ⟨z,rfl⟩
  change -w < min (-(branch z).2) 0
  exact lt_min (by linarith [hupper z]) (by linarith)

/-- The complete tightly admitted source ball survives transfer to the
width-eight completion and stays inside its strict height-two witness. -/
theorem transferGate_reconstructionBallRealization [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M] (u : f.InnerNormalCollar normal R)
    {r₁ micro : ℝ} (hr : 0 < r₁) (hbR : 8*r₁ < R)
    {gate : Gate (N × ℝ)} (hgate : f.ReconstructionBallRealization normal micro r₁ gate) :
    CompletedWitnessBallRealization f normal (8*r₁) micro r₁ (2*r₁)
      (transferGate u (8*r₁) (8*r₁) gate) := by
  obtain ⟨cfg,hcfg,himage,hinj,c,hcenter,hsupport,branch,hopen,hright,hcontain,hvertical⟩ := hgate
  have hb : 0 < 8*r₁ := by linarith
  have hband (z : ball c r₁) : (branch z).2 ∈ Icc (-(8*r₁)) (8*r₁) := by
    obtain ⟨hl,hu⟩ := hvertical z
    constructor <;> linarith
  have hstrip (z : ball c r₁) : -(8*r₁) < (branch z).2 := by
    linarith [(hvertical z).1]
  have hgateBand : gate.support ⊆ sourceBand (8*r₁) (8*r₁) := by
    rintro p hp
    obtain ⟨z,rfl⟩ := hcontain hp
    exact hband z
  have hphysical := (transferGate_physical_image_unclipped u (8*r₁) (8*r₁)
    hb.le hbR gate hgateBand).trans himage
  exact ⟨cfg,hcfg,hphysical,transferGate_physical_injOn u (8*r₁) (8*r₁) hb.le hbR gate hinj,
    c,hcenter,hsupport,completeSourceBranch u (8*r₁) (8*r₁) branch hband,
    completeSourceBranch_isOpenEmbedding u (8*r₁) (8*r₁) hb.le hb hbR branch hband hstrip hopen,
    completeSourceBranch_rightInverse u (8*r₁) (8*r₁) hb.le hbR branch hband hright,
    transferGate_support_subset_completeBranch u (8*r₁) (8*r₁) branch hband hcontain,
    completeSourceBranch_range_subset_witnessRegion u (8*r₁) (8*r₁) (by linarith : 0 < 2*r₁)
      branch hband (fun z => (hvertical z).2)⟩

/-- The same complete branch realizes support, input, and output exactly,
while every point of that branch remains in the strict witness. -/
theorem CompletedWitnessBallRealization.exists_exact_branch
    {a micro r₁ w : ℝ} {gate : Gate (Completion f.boundary a)}
    (h : CompletedWitnessBallRealization f normal a micro r₁ w gate) :
    ∃ cfg ∈ standardScheduledConfigurations d micro r₁,
    ∃ c ∈ cfg.support, cfg.support ⊆ ball c r₁ ∧
    ∃ branch : ball c r₁ → Completion f.boundary a,
      IsOpenEmbedding branch ∧
      (∀ z, extendedMap f normal a (branch z) = z.val) ∧
      gate.support = Set.range branch ∩ extendedMap f normal a ⁻¹' cfg.support ∧
      gate.input = Set.range branch ∩ extendedMap f normal a ⁻¹' cfg.input ∧
      gate.output = Set.range branch ∩ extendedMap f normal a ⁻¹' cfg.output ∧
      Set.range branch ⊆ witnessRegion f.boundary a w := by
  obtain ⟨cfg,hcfg,himage,_,c,hcenter,hsupport,branch,hopen,hright,hcontain,hwitness⟩ := h
  obtain ⟨hs,hi,ho⟩ := Gate.sets_eq_branch_preimage (extendedMap f normal a)
    branch hright hcontain himage
  exact ⟨cfg,hcfg,c,hcenter,hsupport,branch,hopen,hright,hs,hi,ho,hwitness⟩

end ExtendibilityPaper.Geometry.WorkingCollar

namespace ExtendibilityPaper.Geometry.ImmersedRegion

open TameGrowth WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N] [CompactSpace N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- The actual compact reconstruction circuit grows the inward cut at five
gate radii to the visible source. Every complete physical gate ball is
admitted inside the strict height-two witness of the width-eight completion. -/
theorem CurvatureBound.exists_admitted_reconstruction_completion_circuit_eight
    (hc : f.CurvatureBound normal R) (u : f.InnerNormalCollar normal R)
    {r₁ micro : ℝ} (hr : 0 < r₁) (hscale : 512*r₁ ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r₁/(294912*(packingBound d 32 : ℝ)^2)) :
    ∃ C : Circuit (Completion f.boundary (8*r₁)),
      C.length = 61440*(packingBound d 32)^2 ∧
      C.Transforms (cutRegion u (8*r₁) (8*r₁) (-5*r₁))
        (visibleRegion f.boundary (8*r₁)) ∧
      ∀ L ∈ C, ∀ j,
        CompletedWitnessBallRealization f normal (8*r₁) micro r₁ (2*r₁) (L.gate j) := by
  have hb : 0 ≤ 8*r₁ := by linarith
  have hbR : 8*r₁ < R := by linarith
  obtain ⟨C₀,hlen,hrun,hgate,_,_⟩ :=
    hc.exists_standard_reconstruction_circuit hr hscale hmicro hmicroMax
  have htrans := transferCircuit_transforms u (8*r₁) (8*r₁) hb hbR hrun
  rw [cutRegion_zero u (8*r₁) (8*r₁) hb] at htrans
  refine ⟨transferCircuit u (8*r₁) (8*r₁) hb hbR C₀,?_,htrans,?_⟩
  · rw [transferCircuit_length,hlen]
  · intro L hL j
    obtain ⟨L₀,hL₀,rfl⟩ := transferCircuit_gate_provenance u (8*r₁) (8*r₁) hb hbR C₀ hL
    exact transferGate_reconstructionBallRealization u hr hbR (hgate L₀ hL₀ j)

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.WorkingCollar.completeSourceBranch_range_subset_witnessRegion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferGate_reconstructionBallRealization,
      ``ExtendibilityPaper.Geometry.WorkingCollar.CompletedWitnessBallRealization.exists_exact_branch,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_admitted_reconstruction_completion_circuit_eight] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
