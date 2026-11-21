import ExtendibilityPaper.SectionNine.BridgeCapRimExtension
import ExtendibilityPaper.SectionNine.BridgeCapParametrizedPlacement
import ExtendibilityPaper.SectionNine.ReverseCompletedArmRecipe

/-! # Global round coordinates of a smooth disk with its marked patches

Every smooth disk embedding `F` agrees on the closed unit ball with a
diffeomorphism `Ψ` of the ambient space. The chart of `F` on an open
neighborhood of the closed ball is extended by the extension theorem for
parametrized chart disks. Since `Ψ` equals `F` point for point on the
closed ball, it maps the ball onto the disk, the sphere onto the boundary
and the closed hemisphere about every unit vector onto the patch of the
boundary on that side. In particular the two closed hemispheres about a
coordinate pole go onto the two marked patches. No marked chart is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeMarkedDiskAmbient
open ExtendibilityPaper.Geometry RoundBall ReverseCompletedArm

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- A smooth disk embedding extends, point for point on the closed unit
ball, to a diffeomorphism of the ambient space. -/
theorem exists_ambient_extension :
    ∃ Ψ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞,
      EqOn Ψ F.ambientMap (closedBall 0 1) := by
  obtain ⟨e,inside,se,si,agree⟩ := BridgeSpine.chart_of_disk_embedding F
  obtain ⟨D,hD⟩ := BridgeSpine.extend_parametrized_chart_disk e se si zero_lt_one inside
  exact ⟨D,fun x hx => (hD hx).trans (agree hx)⟩

section Identities
variable {F} {Ψ : Ambient d → Ambient d} (agree : EqOn Ψ F.ambientMap (closedBall 0 1))
include agree

/-- An extension of the disk map carries the closed unit ball onto the disk. -/
theorem image_closedBall : Ψ '' closedBall 0 1 = F.image :=
  agree.image_eq.trans F.ambientMap_image_closedBall

/-- An extension of the disk map carries the unit sphere onto the boundary. -/
theorem image_sphere : Ψ '' sphere 0 1 = range F.boundaryMap :=
  (agree.mono sphere_subset_closedBall).image_eq.trans F.ambientMap_image_sphere

/-- An extension of the disk map carries the closed hemisphere about `n`
onto the patch of the boundary on the side of `n`. -/
theorem image_hemisphere (n : Ambient d) :
    Ψ '' {u | ‖u‖ = 1 ∧ 0 ≤ ⟪n,u⟫_ℝ} = nearPatch F n := by
  ext y
  constructor
  · rintro ⟨u,⟨hu,cap⟩,rfl⟩
    let p : Boundary d := ⟨u,mem_sphere_zero_iff_norm.mpr hu⟩
    refine ⟨p,cap,?_⟩
    rw [agree (mem_closedBall_zero_iff.mpr hu.le)]
    exact (F.ambientMap_coe (boundaryInclusion d p)).symm
  · rintro ⟨p,cap,rfl⟩
    refine ⟨p.val,⟨mem_sphere_zero_iff_norm.mp p.property,cap⟩,?_⟩
    rw [agree (sphere_subset_closedBall p.property)]
    exact F.ambientMap_coe (boundaryInclusion d p)

end Identities

/-- Global round coordinates of a smooth disk. One diffeomorphism of the
ambient space equals the disk map on the closed unit ball and carries the
closed hemisphere about every vector onto the corresponding patch. -/
theorem exists_ambient_chart :
    ∃ Ψ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞,
      EqOn Ψ F.ambientMap (closedBall 0 1) ∧ Ψ '' closedBall 0 1 = F.image ∧
      Ψ '' sphere 0 1 = range F.boundaryMap ∧
      ∀ n : Ambient d, Ψ '' {u | ‖u‖ = 1 ∧ 0 ≤ ⟪n,u⟫_ℝ} = nearPatch F n := by
  obtain ⟨Ψ,agree⟩ := exists_ambient_extension F
  exact ⟨Ψ,agree,image_closedBall agree,image_sphere agree,image_hemisphere agree⟩

/-- The marked chart of a smooth disk, in the form used for the cut of the
completed arms: the ball goes onto the disk, the sphere onto its boundary
and the two closed hemispheres about the pole of the coordinate `i` onto
the upper and the lower patch. -/
theorem exists_marked_chart (i : Fin d) :
    ∃ Ψ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞,
      Ψ '' closedBall 0 1 = F.image ∧ Ψ '' sphere 0 1 = range F.boundaryMap ∧
      Ψ '' {x | ‖x‖ = 1 ∧ 0 ≤ ⟪(EuclideanSpace.single i (1:ℝ) : Ambient d),x⟫_ℝ} =
        F.upperPatch i ∧
      Ψ '' {x | ‖x‖ = 1 ∧ 0 ≤ ⟪-(EuclideanSpace.single i (1:ℝ) : Ambient d),x⟫_ℝ} =
        F.lowerPatch i := by
  obtain ⟨Ψ,-,ball,sphere,cap⟩ := exists_ambient_chart F
  exact ⟨Ψ,ball,sphere,(cap _).trans (nearPatch_pole F i),(cap _).trans (nearPatch_neg_pole F i)⟩

end ExtendibilityPaper.SectionNine.BridgeMarkedDiskAmbient

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeMarkedDiskAmbient.exists_ambient_extension,
      ``ExtendibilityPaper.SectionNine.BridgeMarkedDiskAmbient.image_closedBall,
      ``ExtendibilityPaper.SectionNine.BridgeMarkedDiskAmbient.image_sphere,
      ``ExtendibilityPaper.SectionNine.BridgeMarkedDiskAmbient.image_hemisphere,
      ``ExtendibilityPaper.SectionNine.BridgeMarkedDiskAmbient.exists_ambient_chart,
      ``ExtendibilityPaper.SectionNine.BridgeMarkedDiskAmbient.exists_marked_chart] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeMarkedDiskAmbient.exists_marked_chart
