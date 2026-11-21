import ExtendibilityPaper.Geometry.TameGrowthSelectedReconstruction
import ExtendibilityPaper.Geometry.CircuitTransfer

/-! # Physical strip circuits from embedded selected completions

The complete reference ball of every original microscopic gate is retained
when a selected reconstruction circuit is placed in physical space. For a
globally embedded completion the parallel layers and transformation are
unchanged. Round annular strips will supply the embedding and exact images.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry
open MicroRecipe

/-- An original standard gate, together with its complete reference ball
inside the physical witness. This is independent of spin systems or states. -/
def HostedStandardGate {d : ℕ} (micro r : ℝ) (W : Set (Ambient d))
    (gate : Gate (Ambient d)) : Prop :=
  ∃ cfg ∈ standardScheduledConfigurations d micro r, gate = cfg.toGate ∧
    ∃ c ∈ cfg.support, cfg.support ⊆ ball c r ∧ ball c r ⊆ W

theorem HostedStandardGate.mono {d : ℕ} {micro r : ℝ}
    {W W' : Set (Ambient d)} {gate : Gate (Ambient d)}
    (h : HostedStandardGate micro r W gate) (hW : W ⊆ W') :
    HostedStandardGate micro r W' gate := by
  obtain ⟨cfg,hcfg,hgate,c,hc,hs,hb⟩ := h
  exact ⟨cfg,hcfg,hgate,c,hc,hs,hb.trans hW⟩

namespace WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal}

/-- The entire physical reference ball, including points outside the gate
support, lies in the image of the selected witness. -/
theorem SelectedCompletedBallRealization.hosted_physical
    {a micro r w : ℝ} {K : Set N} {gate : Gate (Completion f.boundary a)}
    (h : SelectedCompletedBallRealization f normal a micro r K w gate) :
    HostedStandardGate micro r
      (extendedMap f normal a '' selectedWitnessRegion f.boundary a K w)
      (gate.image (extendedMap f normal a)) := by
  obtain ⟨cfg,hcfg,himage,_hinj,c,hc,hs,branch,_ho,hr,_hg,hw⟩ := h
  refine ⟨cfg,hcfg,himage,c,hc,hs,?_⟩
  intro x hx
  exact ⟨branch ⟨x,hx⟩,hw ⟨⟨x,hx⟩,rfl⟩,hr ⟨x,hx⟩⟩

end WorkingCollar

namespace ImmersedRegion
open WorkingCollar TameGrowth
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
variable [IsManifold (𝓡 (d-1)) ∞ N] [T3Space N] [CompactSpace N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- Actual physical reconstruction of one selected five-radius strip.
Global injectivity is used only to place the proved parallel circuit; all
microscopic gates and full-ball admissions come from its construction. -/
theorem CurvatureBound.exists_selected_physical_reconstruction
    (hc : f.CurvatureBound normal R) (u : f.InnerNormalCollar normal R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (K : Set N) (hK : IsClopen K)
    (hinj : Function.Injective (extendedMap f normal (8*r))) :
    ∃ C : Circuit (Ambient d),
      C.length = 61440*(packingBound d 32)^2 ∧
      C.Transforms
        (extendedMap f normal (8*r) '' selectedCut u (8*r) (8*r) K (-5*r))
        (extendedMap f normal (8*r) '' visibleRegion f.boundary (8*r)) ∧
      ∀ L ∈ C, ∀ j, HostedStandardGate micro r
        (extendedMap f normal (8*r) '' selectedWitnessRegion f.boundary (8*r) K (2*r))
        (L.gate j) := by
  obtain ⟨C,hlen,hrun,hgate⟩ :=
    hc.exists_selected_admitted_reconstruction_completion_circuit_eight
      u hr hscale hmicro hmicroMax K hK
  refine ⟨C.image (extendedMap f normal (8*r)) hinj,?_,hrun.image _ hinj,?_⟩
  · exact (Circuit.image_length _ _ _).trans hlen
  · intro L hL j
    obtain ⟨L₀,hL₀,rfl⟩ := List.mem_map.mp hL
    exact (hgate L₀ hL₀ j).hosted_physical

end ImmersedRegion
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.HostedStandardGate.mono,
      ``ExtendibilityPaper.Geometry.WorkingCollar.SelectedCompletedBallRealization.hosted_physical,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_selected_physical_reconstruction] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
