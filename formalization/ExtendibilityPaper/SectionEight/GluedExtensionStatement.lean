import ExtendibilityPaper.SectionEight.GluedExtensionTheorems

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

def GluingWith (F : QChannel (s.RegionBasis g.B) (s.RegionBasis g.B × s.RegionBasis g.C))
    (G : QChannel (s.RegionBasis g.C) (s.RegionBasis g.C × s.RegionBasis g.B)) : Prop :=
  ∀ (ρ : sL.RegionState WL) (σ : sR.RegionState WR)
    (hρ : IsConsistentOn sL data WL r hr ρ) (hσ : IsConsistentOn sR data WR r hr σ)
    (agree : s.SeamAgree ML MR (g.leftWitness ρ) (g.rightWitness σ)),
    ∃ τ : s.RegionState V, τ ∈ informationConvexOn s data V W g.visible_subset_witness r hr ∧
      (s.restriction g.leftCore_subset).mapState τ = g.leftVisible ρ ∧
      (s.restriction g.rightCore_subset).mapState τ = g.rightVisible σ ∧
      let ab := relabel g.leftCoordinates (g.leftVisible ρ)
      let cd := relabel g.rightCoordinates (g.rightVisible σ)
      let τ' := relabel (g.visibleCoordinates noSeam) τ
      τ' = ((fromVisibleRight G cd).ancilla A₀).mapState ab ∧
        groupLeft (groupLeft τ') = (amplifyLeft (C := D₀) (fromVisibleLeft F ab)).mapState cd

def RelativeGluingWith.{z} (G : QChannel (s.RegionBasis g.C) (s.RegionBasis g.C × s.RegionBasis g.B)) : Prop :=
  ∀ (Z : Type z) [Fintype Z] [DecidableEq Z] (ρ : QState (Z × sL.RegionBasis WL)) (σ : sR.RegionState WR)
    (hρ : IsConsistentOn sL data WL r hr (Source.ptQ Z ρ)) (hσ : IsConsistentOn sR data WR r hr σ)
    (agree : s.SeamAgree ML MR (Source.ptQ Z (g.leftWitnessWith Z ρ)) (g.rightWitness σ))
    {fixed : Set X} (hfixed : fixed ⊆ CL),
    ∃ τ : QState (Z × s.RegionBasis V), τ ∈
        (constraints s data W r hr).informationConvexWithAncilla Z (s.regionSites_mono g.visible_subset_witness) ∧
      ((s.restriction (hfixed.trans g.leftCore_subset)).ancilla Z).mapState τ =
        ((s.restriction hfixed).ancilla Z).mapState (g.leftVisibleWith Z ρ) ∧
      ((s.restriction g.leftCore_subset).ancilla Z).mapState τ = g.leftVisibleWith Z ρ ∧
      (s.restriction g.rightCore_subset).mapState (Source.ptQ Z τ) = g.rightVisible σ ∧
      relabel (g.visibleCoordinatesWith noSeam Z) τ =
        ((fromVisibleRight G (relabel g.rightCoordinates (g.rightVisible σ))).ancilla (Z × A₀)).mapState
          (relabel (g.leftCoordinatesWith Z) (g.leftVisibleWith Z ρ))

def UniformGluing : Prop :=
  ∃ F G, GluingWith g noSeam data hr F G

def UniformRelativeGluing.{z} : Prop :=
  ∃ G, RelativeGluingWith.{_,_,_,_,z,_} g noSeam data hr G

end BoundaryQuantum
end ExtendibilityPaper.SectionEight
