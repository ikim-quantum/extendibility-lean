import ExtendibilityPaper.SectionNine.HairpinSeedGeometryJoinedFiber
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorSeed

/-! The model seed. A bridge placed in the fixed joined hairpin source, with
its two labeled half-collars in the two marked annuli, has a state in its
global joint sector. The quantum input is `PhysicalModel.joined_vacuum`
alone; the bridge enters only through its placement. The bridge and the
joined source are in the coordinates of `reflectedSystem H`, in which the
ground model is evaluated, so no reflection of the bridge is involved. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open ExtendibilityPaper.Geometry Geometry.MicroRecipe Hairpin ImmersedConstraints TameParameterSpace WorkingCollar
open GeometricCollar
universe u
variable {d n : ℕ} (M : PhysicalModel.{u} d) (H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)) (g : GlobalState H.siteBasis)
variable (F : ChainFinger d M.R M.ε M.positive M.bound n)
variable {X N : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (d+2)) X]
  [TopologicalSpace N] [ChartedSpace (Geometry.Ambient ((d+2)-1)) N]
  [IsManifold (𝓡∂ (d+2)) ∞ X] [IsManifold (𝓡 ((d+2)-1)) ∞ N] [CompactSpace X] [T2Space X]
  {b : SmoothBoundary (d+2) X N} {R : ℝ} {p : Point b R} {a : ℝ} {ends : Bool → Set N}

omit [IsManifold (𝓡∂ (d+2)) ∞ X] [IsManifold (𝓡 ((d+2)-1)) ∞ N] [CompactSpace X] [T2Space X] in
/-- The joined vacuum is the host statement for every placement at
reference radius one. The annuli and the window are those of the bridge. -/
theorem PhysicalModel.hostVacuum {micro : ℝ} (hg : MicroExtendible H g micro 1) (hμ : 0 < micro)
    (hseed : micro≤(MainScales.constants (d+2)).microscopic)
    (hstep : micro≤1/(294912*((2*depth d : ℕ):ℝ)^2)) (D : ℕ)
    (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D)
    (place : SeedGeometry p a 1 ends (fixedSource (H:=H) F) (joinedRings (H:=H) F)) :
    place.HostVacuum (H:=reflectedSystem H) g one_pos (joinedRings_embedded (H:=H) F) ((4*M.W)*M.R)
      (MainScales.constants_reference_le_data one_pos M.macroScale) :=
  M.joined_vacuum H g F hg hμ hseed hstep D dim _ place.marked _

/-- The model seed in the global joint sector of the placed bridge, at
any tame radius of the bridge that admits the unit reference radius. -/
theorem PhysicalModel.global_joint_seed {micro : ℝ} (hg : MicroExtendible H g micro 1) (hμ : 0 < micro)
    (hseed : micro≤(MainScales.constants (d+2)).microscopic)
    (hstep : micro≤1/(294912*((2*depth d : ℕ):ℝ)^2)) (D : ℕ)
    (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D)
    (place : SeedGeometry p a 1 ends (fixedSource (H:=H) F) (joinedRings (H:=H) F))
    (ha : 0≤a) (haR : a<R) (hrR : 1≤R) :
    GlobalJointSectorNonempty (H:=reflectedSystem H) g p ha haR one_pos hrR ends :=
  place.joint_nonempty g ha haR one_pos hrR (joinedRings_embedded (H:=H) F)
    (MainScales.constants_reference_le_data one_pos M.macroScale)
    (M.hostVacuum H g F hg hμ hseed hstep D dim place)

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.PhysicalModel.hostVacuum,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.PhysicalModel.global_joint_seed] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
