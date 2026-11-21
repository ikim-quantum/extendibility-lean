import ExtendibilityPaper.SectionNine.BridgeStandardHandleEnds
import ExtendibilityPaper.SectionNine.BridgeUnmarkedPhysicalNonemptiness

/-! Theorem 9.11 in physical units for a bridge with a standard handle
presentation.

The marked annular ends are the canonical ends of the presentation. The
hypotheses at the ends concern only the outer disks of the presentation:
their boundaries have two-sided tubes at the radius of the host and the
two disks have the clearance `δ`. The sector readouts are on the outer
faces of the annular pieces. -/
noncomputable section
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry Geometry.MicroRecipe TameParameterSpace BridgeFrame GeometricCollar ImmersedConstraints
universe u
variable {d : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d+2)) M]
  [IsManifold (𝓡∂ (d+2)) ∞ M] [CompactSpace M] [T2Space M] [TopologicalSpace N]
  [ChartedSpace (Geometry.Ambient ((d+2)-1)) N] [IsManifold (𝓡 ((d+2)-1)) ∞ N]
  {b : SmoothBoundary (d+2) M N} {Q : ℝ}

/-- Sector nonemptiness on the outer faces of the two annular pieces of a
standard handle presentation whose capped body is a disk. No marked
annular end is supplied. -/
theorem standard_handle_physical_nonempty (p : Point b Q)
    (A : CapHandle.StandardHandlePresentation (m:=d+1) p.f)
    (disk : ∃ Z : Geometry.Ambient (d+2) ≃ₘ[ℝ] (ℝ × Geometry.Ambient (d+1)),
      Z '' closedBall 0 1=A.cappedBody)
    (ft : ∀ i, (A.outer i).IsTameBoundary Q) {δ : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(A.outer false).image, ∀ y∈(A.outer true).image, δ≤dist x y)
    {r micro : ℝ} (hr : 0 < r) (hm : 0 < micro) (sq : r≤(MainScales.constants (d+2)).macroscopic*(Q/8))
    (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (d+2))) (σ : GlobalState H.siteBasis)
    (ext : MicroExtendible H σ micro r) (small : micro≤(MainScales.constants (d+2)).microscopic*r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth d : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith only [p.positive] : Q/8≤Q)
      (MainScales.constants (d+2)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0≤8*r := by positivity
    let marks := fun i => b.inclusion ⁻¹' (A.attachment.ann i ∩ p.f.map ⁻¹' frontier (A.outer i).image)
    GlobalSeparateSectorNonempty (H:=H) σ p ha hw hr ref marks ∧
      (16*r < δ → GlobalJointSectorNonempty (H:=H) σ p ha hw hr ref marks) := by
  intro sr hw ref ha marks
  obtain ⟨P⟩ := A.puncturedPresentation_of_disk disk
  have h := unmarked_bridge_physical_nonempty p P A.canonicalEnd A.canonicalEnd_apart A.canonicalEnd_near
    ft hδ gap hr hm sq H σ ext small step D dim
  have eq : (fun i => b.inclusion ⁻¹' (A.canonicalEnd i).outerSource)=marks :=
    funext fun i => by rw [A.canonicalEnd_outerSource]
  simpa only [eq] using h

end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.standard_handle_physical_nonempty] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.standard_handle_physical_nonempty
