import ExtendibilityPaper.Geometry.TameGrowthQueryCut

/-!
# Source coordinates of causal cones after working-collar placement

A query in the placed signed band has its entire transferred backward cone
inside the placement of its original source cone. Intersecting with an input
cut retains the original signed-height bound. These statements use the
injectivity of collar placement and require no physical injectivity of the
immersed region or its normal-offset map.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- Restriction to the signed band and actual collar placement can only
shrink the original source cone. Every original source label is retained. -/
theorem transferCircuit_cone_subset_placed
    (u : f.InnerNormalCollar normal R) (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R)
    (C : Circuit (N × ℝ)) {Q : Set (Completion f.boundary a)} {A : Set (N × ℝ)}
    (hQ : Q ⊆ outwardPlacement u a b '' (bandProjection a b ⁻¹' A)) :
    (transferCircuit u a b hb hbR C).cone Q ⊆
      outwardPlacement u a b '' (bandProjection a b ⁻¹' C.cone A) := by
  apply ((transferCircuit u a b hb hbR C).cone_mono hQ).trans
  rw [transferCircuit, Circuit.cone_image]
  exact Set.image_mono (C.pullback_cone_subset (bandProjection a b) (Set.Subset.refl _))

/-- Intersecting the transferred cone with any input cut keeps exactly the
corresponding signed-height sublevel of the original source cone. -/
theorem transferCircuit_cone_inter_cut_subset_placed
    (u : f.InnerNormalCollar normal R) (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R)
    (C : Circuit (N × ℝ)) (t : ℝ)
    {Q : Set (Completion f.boundary a)} {A : Set (N × ℝ)}
    (hQ : Q ⊆ outwardPlacement u a b '' (bandProjection a b ⁻¹' A)) :
    (transferCircuit u a b hb hbR C).cone Q ∩ cutRegion u a b t ⊆
      outwardPlacement u a b ''
        (bandProjection a b ⁻¹' (C.cone A ∩ {p : N × ℝ | p.2 ≤ t})) := by
  rintro z ⟨hz,hcut⟩
  obtain ⟨p,hp,rfl⟩ := transferCircuit_cone_subset_placed u a b hb hbR C hQ hz
  exact ⟨p,⟨hp,(outwardPlacement_mem_cutRegion_iff u a b hb hbR t p).mp hcut⟩,rfl⟩

/-- A causal input point has an actual signed-band representative, carrying
both its raw cone membership and its exact completed physical position. -/
theorem exists_bandPoint_of_mem_transferCircuit_cone_cut
    (u : f.InnerNormalCollar normal R) (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R)
    (C : Circuit (N × ℝ)) {t : ℝ}
    {Q : Set (Completion f.boundary a)} {A : Set (N × ℝ)}
    (hQ : Q ⊆ outwardPlacement u a b '' (bandProjection a b ⁻¹' A))
    {z : Completion f.boundary a}
    (hz : z ∈ (transferCircuit u a b hb hbR C).cone Q)
    (hcut : z ∈ cutRegion u a b t) :
    ∃ p : OutwardBand N a b,
      bandProjection a b p ∈ C.cone A ∧ p.2.val ≤ t ∧
      outwardPlacement u a b p = z ∧
      extendedMap f normal a z = f.sourceOffsetMap normal (bandProjection a b p) := by
  obtain ⟨p,⟨hp,ht⟩,rfl⟩ :=
    transferCircuit_cone_inter_cut_subset_placed u a b hb hbR C t hQ ⟨hz,hcut⟩
  exact ⟨p,hp,ht,rfl,extendedMap_outwardPlacement u a b hb hbR p⟩

/-- The same source representative in the original `N × ℝ` coordinates.
The last clause records exact placement, beyond physical equality alone. -/
theorem exists_source_of_mem_transferCircuit_cone_cut
    (u : f.InnerNormalCollar normal R) (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R)
    (C : Circuit (N × ℝ)) {t : ℝ}
    {Q : Set (Completion f.boundary a)} {A : Set (N × ℝ)}
    (hQ : Q ⊆ outwardPlacement u a b '' (bandProjection a b ⁻¹' A))
    {z : Completion f.boundary a}
    (hz : z ∈ (transferCircuit u a b hb hbR C).cone Q)
    (hcut : z ∈ cutRegion u a b t) :
    ∃ p ∈ C.cone A, p ∈ sourceBand a b ∧ p.2 ≤ t ∧
      extendedMap f normal a z = f.sourceOffsetMap normal p ∧
      z ∈ outwardPlacement u a b '' (bandProjection a b ⁻¹' ({p} : Set (N × ℝ))) := by
  obtain ⟨p,hp,ht,hplace,hphysical⟩ :=
    exists_bandPoint_of_mem_transferCircuit_cone_cut u a b hb hbR C hQ hz hcut
  exact ⟨bandProjection a b p,hp,p.2.property,ht,hphysical,⟨p,rfl,hplace⟩⟩

/-- If a raw source enclosure contains the original cone below the input
height, its actual placement contains the complete transferred causal base. -/
theorem transferCircuit_cone_inter_cut_subset_source_enclosure
    (u : f.InnerNormalCollar normal R) (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R)
    (C : Circuit (N × ℝ)) (t : ℝ)
    {Q : Set (Completion f.boundary a)} {A E : Set (N × ℝ)}
    (hQ : Q ⊆ outwardPlacement u a b '' (bandProjection a b ⁻¹' A))
    (hE : C.cone A ∩ {p : N × ℝ | p.2 ≤ t} ⊆ E) :
    (transferCircuit u a b hb hbR C).cone Q ∩ cutRegion u a b t ⊆
      outwardPlacement u a b '' (bandProjection a b ⁻¹' E) :=
  (transferCircuit_cone_inter_cut_subset_placed u a b hb hbR C t hQ).trans
    (Set.image_mono (Set.preimage_mono hE))

end ExtendibilityPaper.Geometry.WorkingCollar

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_cone_subset_placed,
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_cone_inter_cut_subset_placed,
      ``ExtendibilityPaper.Geometry.WorkingCollar.exists_bandPoint_of_mem_transferCircuit_cone_cut,
      ``ExtendibilityPaper.Geometry.WorkingCollar.exists_source_of_mem_transferCircuit_cone_cut,
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_cone_inter_cut_subset_source_enclosure] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
