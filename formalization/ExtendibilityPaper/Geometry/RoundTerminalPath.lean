import ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath

/-! # Actual relative paths to a round terminal, retaining source coordinates

The package records a constructed source diffeomorphism and path. The full
closed collar identity is a consequence, not an extra certificate.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry
open TameParameterSpace TameRelative
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable {b : SmoothBoundary d M N} {Q : ℝ} {fixed : Set N}

/-- A physical path and its original source labels, chosen before all
microscopic scales, spin systems and densities. -/
structure RoundTerminalPath (ref : Reference b Q fixed) (c : Ambient d)
    (L : ℝ) (hQ : 0<Q) (hL : 4*Q≤L) where
  reparam : SmoothBoundaryReparametrization (RoundAnnulus.boundary d) b
  fixed_preimage : reparam.boundary ⁻¹' fixed=RoundAnnulus.fixedOuter d
  initial : Region (RoundAnnulus.terminalReference d c L Q hQ hL)
  initial_val : initial.val=reparam.point ref.base
  path : Path initial (Region.basePoint (RoundAnnulus.terminalReference d c L Q hQ hL))

namespace RoundTerminalPath
variable (ref : Reference b Q fixed) (c : Ambient d) (L : ℝ)
variable (hQ : 0<Q) (hL : 4*Q≤L)

/-- Construct the package by appending the actual native width deformation
to an original relative path with a proved round endpoint. -/
theorem nonempty_of_round_endpoint
    (e : SmoothBoundaryReparametrization (RoundAnnulus.boundary d) b)
    (hfixed : e.boundary ⁻¹' fixed=RoundAnnulus.fixedOuter d)
    {w : ℝ} (hw : 2*Q≤w) (hinner : Q≤L-w)
    (q₁ : Region ref)
    (hq₁ : ∀x : RoundAnnulus.Source d,
      q₁.val.f.map (e.source x)=RoundAnnulus.physicalMap d c L w x)
    (γ : Path (Region.basePoint ref) q₁) :
    Nonempty (RoundTerminalPath ref c L hQ hL) := by
  obtain ⟨p,hp,⟨κ⟩⟩ := SmoothRoundTerminalWidthPath.exists_native_terminal_path
    e hQ hw hinner hL ref hfixed q₁ hq₁ γ
  exact ⟨⟨e,hfixed,p,hp,κ⟩⟩

variable [T2Space M]
variable (W : RoundTerminalPath ref c L hQ hL)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] in
/-- The actual moving source collar maps onto the original full closed
collar, including its endpoint at Q. -/
theorem initial_collar_image :
    W.reparam.source ''
      (Region.collar (RoundAnnulus.terminalReference d c L Q hQ hL) W.initial).region=
      ref.collar.region :=
  SmoothRoundTerminalWidthPath.initial_collar_image W.reparam hQ hL ref
    W.fixed_preimage W.initial W.initial_val

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [T2Space M] in
@[simp] theorem initial_map (x : RoundAnnulus.Source d) :
    W.initial.val.f.map x=ref.base.f.map (W.reparam.source x) := by
  rw [W.initial_val,W.reparam.point_map]

end RoundTerminalPath
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundTerminalPath.nonempty_of_round_endpoint,
      ``ExtendibilityPaper.Geometry.RoundTerminalPath.initial_collar_image,
      ``ExtendibilityPaper.Geometry.RoundTerminalPath.initial_map] do
    unless (←getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
