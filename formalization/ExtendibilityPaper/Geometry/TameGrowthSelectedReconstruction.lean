import ExtendibilityPaper.Geometry.TameGrowthReconstructionCompletion
import ExtendibilityPaper.Geometry.TameGrowthSelectedCompletion

/-!
# Reconstruction using only the selected strict two-radius witness

The original reconstruction gates have complete reference-ball branches
with outward height strictly below `2*r`. Clopen component confinement
therefore admits every retained branch in the selected witness. The actual
filtered circuit grows the moving inward-five-radius cut to the visible
source while retaining the entire original fixed component collar.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff ENNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion
open TameGrowth
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- The complete admitted ball is connected, so its actual source branch
and every gate it contains stay on one side of a clopen boundary subset. -/
theorem ReconstructionBallRealization.support_clopen_dichotomy
    {micro r : ℝ} {gate : Gate (N × ℝ)}
    (hgate : f.ReconstructionBallRealization normal micro r gate)
    {K : Set N} (hK : IsClopen K) :
    gate.support ⊆ fixedCylinder K ∨ Disjoint gate.support (fixedCylinder K) := by
  obtain ⟨cfg,hcfg,himage,hinj,c,hcenter,hsupport,branch,hopen,hright,hcontain,hvertical⟩ := hgate
  rcases ballBranch_clopen_dichotomy branch hopen.continuous hK with h | h
  · exact Or.inl (hcontain.trans h)
  · exact Or.inr (h.mono_left hcontain)

variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]

/-- The literal original reconstruction circuit filtered to moving
components. Every surviving gate keeps its complete strictly admitted ball. -/
theorem CurvatureBound.exists_selected_standard_reconstruction_circuit [CompactSpace N]
    (hc : f.CurvatureBound normal R) {r micro : ℝ}
    (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (K : Set N) (hK : IsClopen K) :
    ∃ C₀ : Circuit (N × ℝ),
      let C := C₀.outside (fixedCylinder K)
      C.length = 61440*(packingBound d 32)^2 ∧
      C.Transforms (selectedSublevel K (-5*r)) (selectedSublevel K 0) ∧
      (∀ L ∈ C, ∀ j, f.ReconstructionBallRealization normal micro r (L.gate j)) ∧
      (∀ L ∈ C, ∀ j, (L.gate j).support ⊆ Set.univ ×ˢ Icc (-5*r-r/2) (r/2)) ∧
      (∀ L ∈ C, ∀ j, Disjoint {z : N × ℝ | z.2 ≤ -6*r} (L.gate j).support) ∧
      (∀ L ∈ C, ∀ j, Disjoint (L.gate j).support (fixedCylinder K)) ∧
      C₀.length = 61440*(packingBound d 32)^2 ∧
      C₀.Transforms {z | z.2 ≤ -5*r} {z | z.2 ≤ 0} ∧
      (∀ L ∈ C₀, ∀ j, f.ReconstructionBallRealization normal micro r (L.gate j)) ∧
      (∀ L ∈ C₀, ∀ j, (L.gate j).support ⊆ Set.univ ×ˢ Icc (-5*r-r/2) (r/2)) ∧
      ∀ L ∈ C₀, ∀ j, Disjoint {z : N × ℝ | z.2 ≤ -6*r} (L.gate j).support := by
  obtain ⟨C₀,hlen,hRun,hrecipe,hband,hcore⟩ :=
    hc.exists_standard_reconstruction_circuit hr hscale hmicro hmicroMax
  refine ⟨C₀,?_,?_,?_,?_,?_,?_,hlen,hRun,hrecipe,hband,hcore⟩
  · rw [Circuit.outside_length,hlen]
  · exact Circuit.outside_transforms (fixedCylinder K)
      ({z : N × ℝ | z.2 ≤ 0} ∩ fixedCylinder K) inter_subset_right
      (fun L hL j => (hrecipe L hL j).support_clopen_dichotomy hK) hRun
  · intro L hL j
    obtain ⟨L₀,hL₀,j₀,hgate,_⟩ := selectedCircuit_gate_provenance C₀ K hL j
    rw [hgate]
    exact hrecipe L₀ hL₀ j₀
  · intro L hL j
    obtain ⟨L₀,hL₀,j₀,hgate,_⟩ := selectedCircuit_gate_provenance C₀ K hL j
    rw [hgate]
    exact hband L₀ hL₀ j₀
  · intro L hL j
    obtain ⟨L₀,hL₀,j₀,hgate,_⟩ := selectedCircuit_gate_provenance C₀ K hL j
    rw [hgate]
    exact hcore L₀ hL₀ j₀
  · intro L hL j
    obtain ⟨L₀,hL₀,j₀,hgate,hdis⟩ := selectedCircuit_gate_provenance C₀ K hL j
    rwa [hgate]

end ExtendibilityPaper.Geometry.ImmersedRegion

namespace ExtendibilityPaper.Geometry.WorkingCollar
open MicroRecipe
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- The exact reconstruction gate, with its whole reference ball admitted
inside the strict selected two-radius witness. The strict height bound is
inherited from the proved tight reconstruction geometry. -/
theorem transferGate_selectedReconstructionBallRealization [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M] (u : f.InnerNormalCollar normal R)
    {r micro : ℝ} (hr : 0 < r) (hbR : 8*r < R) {K : Set N} (hK : IsClopen K)
    {gate : Gate (N × ℝ)} (hgate : f.ReconstructionBallRealization normal micro r gate)
    (hkeep : Disjoint gate.support (Prod.fst ⁻¹' K)) :
    SelectedCompletedBallRealization f normal (8*r) micro r K (2*r)
      (transferGate u (8*r) (8*r) gate) := by
  obtain ⟨cfg,hcfg,himage,hinj,c,hcenter,hsupport,branch,hopen,hright,hcontain,hvertical⟩ := hgate
  have hb : 0 < 8*r := by linarith
  have hband (z : ball c r) : (branch z).2 ∈ Icc (-(8*r)) (8*r) := by
    obtain ⟨hl,hu⟩ := hvertical z
    constructor <;> linarith
  have hstrip (z : ball c r) : -(8*r) < (branch z).2 := by
    linarith [(hvertical z).1]
  have hgateBand : gate.support ⊆ sourceBand (8*r) (8*r) := by
    rintro p hp
    obtain ⟨z,rfl⟩ := hcontain hp
    exact hband z
  refine ⟨cfg,hcfg,
    (transferGate_physical_image_unclipped u (8*r) (8*r) hb.le hbR gate hgateBand).trans himage,
    transferGate_physical_injOn u (8*r) (8*r) hb.le hbR gate hinj,c,hcenter,hsupport,
    completeSourceBranch u (8*r) (8*r) branch hband,
    completeSourceBranch_isOpenEmbedding u (8*r) (8*r) hb.le hb hbR branch hband hstrip hopen,
    completeSourceBranch_rightInverse u (8*r) (8*r) hb.le hbR branch hband hright,
    transferGate_support_subset_completeBranch u (8*r) (8*r) branch hband hcontain,?_⟩
  exact admitted_completeSourceBranch_subset_selected u (8*r) (8*r) (2*r)
    branch hopen hband hK gate cfg.toGate himage hcenter hcontain hkeep
    (fun z => (hvertical z).2)

end ExtendibilityPaper.Geometry.WorkingCollar

namespace ExtendibilityPaper.Geometry.ImmersedRegion
open TameGrowth WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N] [CompactSpace N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- Actual reconstruction from the selected deep cut to the visible source,
with every whole standard gate ball inside the selected strict witness. -/
theorem CurvatureBound.exists_selected_admitted_reconstruction_completion_circuit_eight
    (hc : f.CurvatureBound normal R) (u : f.InnerNormalCollar normal R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (K : Set N) (hK : IsClopen K) :
    ∃ C : Circuit (Completion f.boundary (8*r)),
      C.length = 61440*(packingBound d 32)^2 ∧
      C.Transforms (selectedCut u (8*r) (8*r) K (-5*r))
        (visibleRegion f.boundary (8*r)) ∧
      ∀ L ∈ C, ∀ j,
        SelectedCompletedBallRealization f normal (8*r) micro r K (2*r) (L.gate j) := by
  have hb : 0 ≤ 8*r := by linarith
  have hbR : 8*r < R := by linarith
  obtain ⟨C₀,hlen,hRun,hrecipe,_hband,_hcore,hkeep,_⟩ :=
    hc.exists_selected_standard_reconstruction_circuit hr hscale hmicro hmicroMax K hK
  let C := C₀.outside (fixedCylinder K)
  refine ⟨transferCircuit u (8*r) (8*r) hb hbR C,?_,?_,?_⟩
  · rw [transferCircuit_length]
    exact hlen
  · have htrans := transferCircuit_selected_transforms u (8*r) (8*r) hb hbR K hRun
    rwa [selectedCut_zero u (8*r) (8*r) hb K] at htrans
  · intro L hL j
    obtain ⟨L₀,hL₀,rfl⟩ := transferCircuit_gate_provenance u (8*r) (8*r) hb hbR C hL
    exact transferGate_selectedReconstructionBallRealization u hr hbR hK
      (hrecipe L₀ hL₀ j) (hkeep L₀ hL₀ j)

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.ReconstructionBallRealization.support_clopen_dichotomy,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_selected_standard_reconstruction_circuit,
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferGate_selectedReconstructionBallRealization,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_selected_admitted_reconstruction_completion_circuit_eight] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
