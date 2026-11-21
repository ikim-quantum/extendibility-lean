import ExtendibilityPaper.Geometry.RoundAnnulusTame
import ExtendibilityPaper.Geometry.RoundAnnulusClosedCollar
import ExtendibilityPaper.Geometry.TameRelativeParameters

/-! # The full fixed outer reference collar of the round terminal annulus

The reference uses the literal closed radius-R collar. Its endpoint is
retained, and its source region is exactly the radial outer strip. The
smaller tame scale used for intermediate reconstruction strips does not
change this terminal reference or its quantum readout.
-/
noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.RoundAnnulus
open TameParameterSpace TameRelative
variable (d : ℕ) [NeZero d]

def outerBoundaryHomeomorph : RoundBall.Boundary d ≃ₜ
    range (Sum.inl : RoundBall.Boundary d → Boundary d) :=
  Topology.IsEmbedding.inl.toHomeomorph

def outerParameterHomeomorph (R : ℝ) :
    (RoundBall.Boundary d × Icc (0:ℝ) R) ≃ₜ
      (range (Sum.inl : RoundBall.Boundary d → Boundary d) × Icc (0:ℝ) R) :=
  (outerBoundaryHomeomorph d).prodCongr (Homeomorph.refl _)

theorem terminal_collar_physical_parameter (center : Ambient d) (L R : ℝ)
    (hR : 0 < R) (hL : 4*R ≤ L) (z : RoundBall.Boundary d × Icc (0:ℝ) R) :
    ClosedFixedNormalCollar.physical (terminalPoint d center L R hR hL)
      (range (Sum.inl : RoundBall.Boundary d → Boundary d))
      (outerParameterHomeomorph d R z) = center+(L-z.2.val) • (z.1 : Ambient d) := by
  change physicalMap d center L (2*R) (outerInclusion d z.1) -
    z.2.val • normalMap d (Sum.inl z.1) = _
  rw [physicalMap_outer,normalMap_outer]
  rw [sub_smul]
  abel

theorem terminal_collar_physical_isEmbedding (center : Ambient d) (L R : ℝ)
    (hR : 0 < R) (hL : 4*R ≤ L) :
    IsEmbedding (ClosedFixedNormalCollar.physical (terminalPoint d center L R hR hL)
      (range (Sum.inl : RoundBall.Boundary d → Boundary d))) := by
  let e := outerParameterHomeomorph d R
  have h := ((isEmbedding_physicalMap d center L (2*R) (by linarith) (by linarith)).comp
    (isEmbedding_outerClosedCollar d (2*R) R (by linarith) (by linarith))).comp
      e.symm.isEmbedding
  have heq : (fun z => physicalMap d center L (2*R)
      (outerClosedCollar d (2*R) R (by linarith) (by linarith) (e.symm z))) =
      ClosedFixedNormalCollar.physical (terminalPoint d center L R hR hL)
        (range (Sum.inl : RoundBall.Boundary d → Boundary d)) := by
    funext z
    obtain ⟨y,rfl⟩ := e.surjective z
    rw [e.symm_apply_apply,physicalMap_outerClosedCollar]
    exact (terminal_collar_physical_parameter d center L R hR hL y).symm
  exact heq ▸ h

/-- A genuine reference for relative transport with the entire fixed
outer radius-R collar and its physical embedding. -/
def terminalReference (center : Ambient d) (L R : ℝ) (hR : 0 < R) (hL : 4*R ≤ L) :
    Reference (boundary d) R (range (Sum.inl : RoundBall.Boundary d → Boundary d)) where
  base := terminalPoint d center L R hR hL
  fixed_clopen := isClopen_range_inl
  collar := (terminalPoint d center L R hR hL).closedFixedNormalCollar _
  physical_isEmbedding := terminal_collar_physical_isEmbedding d center L R hR hL

/-- The constructed canonical closed collar has exactly the explicit
radial parameter values, including the endpoint at depth R. -/
theorem terminal_collar_map_parameter (center : Ambient d) (L R : ℝ)
    (hR : 0 < R) (hL : 4*R ≤ L) (z : RoundBall.Boundary d × Icc (0:ℝ) R) :
    (terminalReference d center L R hR hL).collar.map (outerParameterHomeomorph d R z) =
      outerClosedCollar d (2*R) R (by linarith) (by linarith) z := by
  apply physicalMap_injective d center L (2*R) (by linarith) (by linarith)
  have hc := (terminalReference d center L R hR hL).collar.normal_formula
    (outerParameterHomeomorph d R z)
  change physicalMap d center L (2*R)
    ((terminalReference d center L R hR hL).collar.map (outerParameterHomeomorph d R z)) =
      ClosedFixedNormalCollar.physical (terminalPoint d center L R hR hL)
        (range (Sum.inl : RoundBall.Boundary d → Boundary d))
        (outerParameterHomeomorph d R z) at hc
  rw [hc,terminal_collar_physical_parameter,physicalMap_outerClosedCollar]

theorem terminal_collar_region (center : Ambient d) (L R : ℝ)
    (hR : 0 < R) (hL : 4*R ≤ L) :
    (terminalReference d center L R hR hL).collar.region = outerStrip d (2*R) R := by
  rw [← outerClosedCollar_range d (2*R) R (by linarith) (by linarith)]
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨y,rfl⟩ := (outerParameterHomeomorph d R).surjective z
    exact ⟨y,(terminal_collar_map_parameter d center L R hR hL y).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨outerParameterHomeomorph d R z,
      terminal_collar_map_parameter d center L R hR hL z⟩

/-- Its literal physical image is the full closed shell of thickness R. -/
theorem terminal_collar_physical_image (center : Ambient d) (L R : ℝ)
    (hR : 0 < R) (hL : 4*R ≤ L) :
    physicalMap d center L (2*R) '' (terminalReference d center L R hR hL).collar.region =
      shell d center L R := by
  rw [terminal_collar_region]
  exact physicalMap_image_outerStrip d center L (2*R) R
    (by linarith) (by linarith) hR.le (by linarith)

end ExtendibilityPaper.Geometry.RoundAnnulus

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundAnnulus.terminal_collar_physical_isEmbedding,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.terminalReference,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.terminal_collar_map_parameter,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.terminal_collar_region,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.terminal_collar_physical_image] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
