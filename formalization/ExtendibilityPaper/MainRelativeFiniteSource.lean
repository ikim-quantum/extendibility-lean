import ExtendibilityPaper.MainRelativeTransport
import ExtendibilityPaper.Quantum.GeometricFiniteSource

/-! Relative transport from one bounded physical source and its supplied
positive density matrix. Only its admitted finite marginals are used.
The compact-family guard is a given-family tool, not a construction of the
smooth shapes or guards required by the separate large-scale theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameRelativeFiniteSource
open Geometry Geometry.TameParameterSpace Geometry.TameRelative Geometry.MicroRecipe
open TameStateFamily TameSelectedNearbyChannel Transport
universe u v w uA uP
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r micro : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {V : Set (Ambient d)}
variable (F : Reference b R fixed) (hV : Bornology.IsBounded V) (σ : H.RegionState V hV)
variable (hr : 0 < r) (hmicro : 0 < micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
variable (hσ : FiniteSource.IsExtendible hV σ (standardScheduledConfigurations d micro r))

/-- The retained physical package on every prescribed joint reference fiber.
No state, reference patch, or recovery test is extended outside V. -/
def bufferedRelativeTransport (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)) :
    PhysicalQuantumHomotopyTransport A
      (fun p : BufferedRegion F (8*r) V =>
        TameRelativeStateFamily.stateSetWithAncilla F
          (BallDataOn.ofFiniteState (H:=H) (R:=R) hV σ)
          (8*r) (by linarith only [hr])
          (MainScales.constants_working_width_lt hr hscale) hr
          (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ p.val)
      (fun p => (TameRelativeStateFamily.readout H F p.val).ancilla A) :=
  TameRelativeTransport.bufferedRelativeTransport F
    (BallDataOn.ofFiniteState (H:=H) (R:=R) hV σ)
    hr hmicro hsmall hscale (hσ.ofFiniteState R) A τ

/-- The finite-source specialization retains exactly the existing physical
forward representative, before choosing the spectator or its prescribed state. -/
theorem bufferedRelativeTransport_forward (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F))
    {p q : BufferedRegion F (8*r) V} (γ : Path p q) :
    ((bufferedRelativeTransport F hV σ hr hmicro hsmall hscale hσ A τ).transport.comparison γ).forward =
      ((TameSelectedTransport.bufferedTransport.{u,v,w,uA}
        (BallDataOn.ofFiniteState (H:=H) (R:=R) hV σ) F.base fixed
        hr hmicro hsmall hscale F.fixed_clopen (hσ.ofFiniteState R)).comparison
        (γ.map (TameRelativePointBridge.bufferedHomeomorph F (8*r) V).continuous)).forward.ancilla A :=
  (bufferedRelativeTransport F hV σ hr hmicro hsmall hscale hσ A τ).forward_eq γ

theorem bufferedRelativeTransport_backward (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F))
    {p q : BufferedRegion F (8*r) V} (γ : Path p q) :
    ((bufferedRelativeTransport F hV σ hr hmicro hsmall hscale hσ A τ).transport.comparison γ).backward =
      ((TameSelectedTransport.bufferedTransport.{u,v,w,uA}
        (BallDataOn.ofFiniteState (H:=H) (R:=R) hV σ) F.base fixed
        hr hmicro hsmall hscale F.fixed_clopen (hσ.ofFiniteState R)).comparison
        (γ.map (TameRelativePointBridge.bufferedHomeomorph F (8*r) V).continuous)).backward.ancilla A :=
  (bufferedRelativeTransport F hV σ hr hmicro hsmall hscale hσ A τ).backward_eq γ

include hmicro hsmall hσ in
/-- Arbitrary joint reference densities are allowed, including incompatible
ones with empty fibers. -/
theorem hasPhysicalQuantumHomotopyTransport (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)) :
    HasPhysicalQuantumHomotopyTransport A
      (fun p : BufferedRegion F (8*r) V =>
        TameRelativeStateFamily.stateSetWithAncilla F
          (BallDataOn.ofFiniteState (H:=H) (R:=R) hV σ)
          (8*r) (by linarith only [hr])
          (MainScales.constants_working_width_lt hr hscale) hr
          (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ p.val)
      (fun p => (TameRelativeStateFamily.readout H F p.val).ancilla A) :=
  ⟨bufferedRelativeTransport F hV σ hr hmicro hsmall hscale hσ A τ⟩

/-- One bounded guard for a given compact continuous relative family works
for every smaller working width. It is chosen using geometry alone, before
H, microscopic radii, or a finite source state are supplied. -/
theorem exists_uniform_family_guard {P : Type uP} [TopologicalSpace P] [CompactSpace P]
    (F : Reference b R fixed) (f : P → Region F) (hf : Continuous f)
    (aMax : ℝ) (haMax : 0 ≤ aMax) :
    ∃ G > 0, ∀ a ≤ aMax, ∀ p,
      (f p).val.HasDataBuffer (Metric.closedBall 0 G) a := by
  obtain ⟨G,hG,hbuffer⟩ := Point.exists_uniform_dataGuard
    (fun p => (f p).val) (continuous_subtype_val.comp hf) haMax
  exact ⟨G,hG,fun a ha p => (hbuffer p).restrict ha⟩

end ExtendibilityPaper.TameRelativeFiniteSource
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TameRelativeFiniteSource.bufferedRelativeTransport,
      ``ExtendibilityPaper.TameRelativeFiniteSource.bufferedRelativeTransport_forward,
      ``ExtendibilityPaper.TameRelativeFiniteSource.bufferedRelativeTransport_backward,
      ``ExtendibilityPaper.TameRelativeFiniteSource.hasPhysicalQuantumHomotopyTransport,
      ``ExtendibilityPaper.TameRelativeFiniteSource.exists_uniform_family_guard] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
