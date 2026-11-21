import ExtendibilityPaper.Geometry.WorkingCollarCircuit

/-!
# Recovering query height from an actual working-collar cut

Placement is injective on the full signed band and disjoint from the
untouched core. Consequently cut membership of a placed source point
records its original outward coordinate, including negative cut levels.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- Cut membership of a placed point is exactly its outward-height bound.
The cutoff may be negative. -/
theorem outwardPlacement_mem_cutRegion_iff
    (u : f.InnerNormalCollar normal R) (a b : ℝ)
    (hb : 0 ≤ b) (hbR : b < R) (s : ℝ) (p : OutwardBand N a b) :
    outwardPlacement u a b p ∈ cutRegion u a b s ↔ p.2.val ≤ s := by
  constructor
  · rintro (hcore | ⟨q,hq,heq⟩)
    · exact (hcore ⟨p,rfl⟩).elim
    · have hqp := outwardPlacement_injective u a b hb hbR heq
      simpa only [hqp, mem_ofPred_eq] using hq
  · intro hp
    exact Or.inr ⟨p,hp,rfl⟩

/-- Pulling a cut back along the actual band placement gives the exact
signed-coordinate sublevel. -/
theorem outwardPlacement_preimage_cutRegion
    (u : f.InnerNormalCollar normal R) (a b : ℝ)
    (hb : 0 ≤ b) (hbR : b < R) (s : ℝ) :
    outwardPlacement u a b ⁻¹' cutRegion u a b s =
      {p : OutwardBand N a b | p.2.val ≤ s} := by
  ext p
  exact outwardPlacement_mem_cutRegion_iff u a b hb hbR s p

/-- For a source query lying in the placement band, its placed image lies
in a cut exactly when its original collar heights lie below that cutoff. -/
theorem placed_source_subset_cutRegion_iff
    (u : f.InnerNormalCollar normal R) (a b : ℝ)
    (hb : 0 ≤ b) (hbR : b < R) (s : ℝ) {A : Set (N × ℝ)}
    (hA : A ⊆ sourceBand a b) :
    outwardPlacement u a b '' (bandProjection a b ⁻¹' A) ⊆ cutRegion u a b s ↔
      A ⊆ {p | p.2 ≤ s} := by
  constructor
  · intro hcut p hp
    let q : OutwardBand N a b := (p.1,⟨p.2,hA hp⟩)
    have hq : outwardPlacement u a b q ∈ cutRegion u a b s :=
      hcut ⟨q,hp,rfl⟩
    exact (outwardPlacement_mem_cutRegion_iff u a b hb hbR s q).mp hq
  · intro hsub z hz
    obtain ⟨p,hp,rfl⟩ := hz
    exact (outwardPlacement_mem_cutRegion_iff u a b hb hbR s p).mpr (hsub hp)

/-- The upper-height bound recovered from any placed source query. -/
theorem source_subset_sublevel_of_placed_subset_cutRegion
    (u : f.InnerNormalCollar normal R) (a b : ℝ)
    (hb : 0 ≤ b) (hbR : b < R) (s : ℝ) {A : Set (N × ℝ)}
    (hA : A ⊆ sourceBand a b)
    (hcut : outwardPlacement u a b '' (bandProjection a b ⁻¹' A) ⊆
      cutRegion u a b s) :
    A ⊆ {p | p.2 ≤ s} :=
  (placed_source_subset_cutRegion_iff u a b hb hbR s hA).mp hcut

end ExtendibilityPaper.Geometry.WorkingCollar

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.WorkingCollar.outwardPlacement_mem_cutRegion_iff,
      ``ExtendibilityPaper.Geometry.WorkingCollar.outwardPlacement_preimage_cutRegion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.placed_source_subset_cutRegion_iff,
      ``ExtendibilityPaper.Geometry.WorkingCollar.source_subset_sublevel_of_placed_subset_cutRegion] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
