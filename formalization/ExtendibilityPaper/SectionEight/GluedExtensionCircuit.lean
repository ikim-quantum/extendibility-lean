import ExtendibilityPaper.SectionEight.GluedExtensionStatement
import ExtendibilityPaper.SectionEight.GluedExtensionShellRegisters

/-! Visible recovery channels chosen uniformly before either input state. -/
noncomputable section
attribute [local irreducible] ExtendibilityPaper.ImmersedConstraints.Source.regionSites
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 512
namespace ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ExtensionSide ExtensionPair ImmersedConstraints
open TameParameterSpace TameStateFamily MarkovTensor MarkovGluing FiniteSystem
open scoped Manifold ContDiff
namespace BoundaryQuantum
variable {E P Q X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace X]
  [CompactSpace P] [CompactSpace Q] [CompactSpace X]
  {sL : Source H P} {sR : Source H Q} {s : Source H X}
  {VL WL : Set P} {VR WR : Set Q} {V W : Set X} {r R : ℝ} {U : Set E}
  (g : Placement sL sR s VL WL VR WR V W r)
local notation "CL" => (g.eL.map '' VL)
local notation "CR" => (g.eR.map '' VR)
local notation "ML" => (g.eL.map '' g.cutL)
local notation "MR" => (g.eR.map '' g.cutR)
local notation "A₀" => s.RegionBasis (CL \ g.B)
local notation "D₀" => s.RegionBasis (CR \ g.C)
variable (noSeam : Disjoint (s.regionSites (g.eL.map '' VL)) (s.regionSites (g.eR.map '' VR)))
variable (data : BallDataOn H U R) (hr : r ≤ R)

variable (b : ShellContext g.eL WL (g.eL.map '' g.cutL) (g.eR.map '' g.cutR) g.B)
  (c : ShellContext g.eR WR (g.eR.map '' g.cutR) (g.eL.map '' g.cutL) g.C)
  (Φ : QChannel (sL.RegionBasis b.I) (sL.RegionBasis b.O))
  (Ψ : QChannel (sR.RegionBasis c.I) (sR.RegionBasis c.O))

theorem gluing_with (left : b.Admitted data hr Φ (s.RegionBasis (ML \ MR)))
    (right : c.Admitted data hr Ψ (s.RegionBasis (MR \ ML))) :
    GluingWith g noSeam data hr (g.forwardChannel b Φ) (g.backwardChannel c Ψ) := by
  intro ρ σ hρ hσ hag
  exact boundary_gluing_channels g noSeam data hr ρ σ hρ hσ hag
    (g.forward_rule data hr b Φ left ρ hρ) (g.backward_rule data hr c Ψ right σ hσ)

theorem relative_gluing_with.{z}
    (left : ∀ (Z : Type z) [Fintype Z] [DecidableEq Z], b.Admitted data hr Φ (Z × s.RegionBasis (ML \ MR)))
    (right : c.Admitted data hr Ψ (s.RegionBasis (MR \ ML))) :
    RelativeGluingWith.{_,_,_,_,z,_} g noSeam data hr (g.backwardChannel c Ψ) := by
  intro Z _ _ ρ σ hρ hσ hag fixed hfixed
  exact relative_boundary_gluing_channel g noSeam data hr Z ρ σ hρ hσ hag
    (g.forward_rule_with data hr b Φ Z (left Z) ρ hρ) (g.backward_rule data hr c Ψ right σ hσ) hfixed

theorem uniform_gluing (left : b.Admitted data hr Φ (s.RegionBasis (ML \ MR)))
    (right : c.Admitted data hr Ψ (s.RegionBasis (MR \ ML))) :
    UniformGluing g noSeam data hr :=
  ⟨_,_,gluing_with g noSeam data hr b c Φ Ψ left right⟩

theorem uniform_relative_gluing.{z}
    (left : ∀ (Z : Type z) [Fintype Z] [DecidableEq Z], b.Admitted data hr Φ (Z × s.RegionBasis (ML \ MR)))
    (right : c.Admitted data hr Ψ (s.RegionBasis (MR \ ML))) :
    UniformRelativeGluing.{_,_,_,_,z,_} g noSeam data hr :=
  ⟨_,relative_gluing_with g noSeam data hr b c Φ Ψ left right⟩

end BoundaryQuantum
end ExtendibilityPaper.SectionEight
