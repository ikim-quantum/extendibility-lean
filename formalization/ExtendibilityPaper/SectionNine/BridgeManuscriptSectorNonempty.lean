import ExtendibilityPaper.SectionNine.BridgeManuscriptDeformingBridgesExact
import ExtendibilityPaper.SectionNine.BridgeUnmarkedPhysicalNonemptiness
import ExtendibilityPaper.SectionNine.BridgeInwardSectorTransfer

/-! Theorem 9.11 (nonemptiness of the bridge sectors) for a standard tame
bridge in the revised definition.

The bridge is a point `p` of the tame parameter space at radius `Q`. Its
source has an unmarked round chart (`HasRoundChart`), or is diffeomorphic to
an actual round region. The two standard annuli are given as in Lemma 9.4:
compact pieces of the source embedded onto the shells
`outer i \ interior (inner i)`, with a closed tube which with the two pieces
covers the source and meets each piece only over its inner sphere. Each
shell is the range of a tame embedding at `Q` in the sense of Section 5,
with injective two-sided normal map, and each outer disk is a tame region
at `Q`. The two-sided tube of each outer sphere is the restriction of the
tube of its annulus.

The spin system `H`, the global state `σ`, the data radius `r`, the
microscopic radius `micro` and the bound `D` on the local dimension enter
with the scale hypotheses of the earlier statements, unchanged.

The conclusion is on the physical half-collars: `occurrence p (8r) S` is the
inner collar of depth `Q/2` of the source over the set `S` of boundary
points, here the outer sphere of label `i`.

* The separate sector is nonempty: there is a state of the bridge which is
  `r`-consistent with the global state on an outer collar of width `2r` and
  whose marginal on each of the two half-collars, read in the ambient
  space, is that of `σ`. This holds for every `δ ≥ 0`, so also when the two
  outer disks overlap or coincide.
* If the two outer disks are at distance greater than `16r`, the joint
  sector is nonempty: the immersion is injective on the union of the two
  half-collars and the marginal on the union is that of `σ`.

`manuscript_bridge_sector_nonempty_of_decomposition` has every hypothesis
as an explicit argument. `manuscript_bridge_sector_nonempty_mixed` is the
variant in which the annuli are tame embeddings only at a radius `e` above
the working width `8r`, the outer disks still being tame regions at `Q`. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry Geometry.MicroRecipe TameParameterSpace BridgeFrame GeometricCollar
  ImmersedConstraints
universe u
variable {d : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d+2)) M]
  [IsManifold (𝓡∂ (d+2)) ∞ M] [CompactSpace M] [T2Space M] [TopologicalSpace N]
  [ChartedSpace (Geometry.Ambient ((d+2)-1)) N] [IsManifold (𝓡 ((d+2)-1)) ∞ N]
  {b : SmoothBoundary (d+2) M N} {Q : ℝ}
variable {Ma Na : Type*} [TopologicalSpace Ma] [ChartedSpace (EuclideanHalfSpace (d+2)) Ma]
  [TopologicalSpace Na] [ChartedSpace (Geometry.Ambient ((d+2)-1)) Na] [CompactSpace Na]

omit [IsManifold (𝓡∂ (d+2)) ∞ M] [CompactSpace M] [T2Space M] [IsManifold (𝓡 ((d+2)-1)) ∞ N] in
/-- The two-sided tube of each outer disk of the standard ends, from the
tame embeddings of the two shells. -/
theorem StandardEnds.tameBoundary_outer {p : Point b Q} (A : StandardEnds p.f) {e : ℝ}
    (ann : Bool → ImmersedRegion (d+2) Ma Na)
    (annRange : ∀ i, range (ann i).map = (A.outer i).image \ interior (A.inner i).image)
    (annTame : ∀ i, IsTameEmbedding (ann i) e)
    (fill : ∀ i, (A.outer i).toImmersedRegion.IsTame e) (i : Bool) :
    (A.marked i).outer.IsTameBoundary e := by
  refine (annTame i).tameBoundary_of_shell (fill i) ?_ ?_
  · rw [annRange i]
    exact A.frontier_outer_subset_shell i
  · rw [annRange i]
    exact sdiff_subset

/-- **Theorem 9.11.** For a standard tame bridge, the separate sector on the
two physical half-collars is nonempty, and the joint sector is nonempty when
the two outer disks are at distance greater than `16r`. -/
theorem manuscript_bridge_sector_nonempty (p : Point b Q) (round : HasRoundChart (d+2) M)
    (A : StandardEnds p.f) (ann : Bool → ImmersedRegion (d+2) Ma Na)
    (annRange : ∀ i, range (ann i).map = (A.outer i).image \ interior (A.inner i).image)
    (annTame : ∀ i, IsTameEmbedding (ann i) Q)
    (fill : ∀ i, (A.outer i).toImmersedRegion.IsTame Q) {δ : ℝ} (hδ : 0 ≤ δ)
    (gap : ∀ x ∈ (A.outer false).image, ∀ y ∈ (A.outer true).image, δ ≤ dist x y)
    {r micro : ℝ} (hr : 0 < r) (hm : 0 < micro)
    (sq : r ≤ (MainScales.constants (d+2)).macroscopic*(Q/8))
    (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (d+2))) (σ : GlobalState H.siteBasis)
    (ext : MicroExtendible H σ micro r)
    (small : micro ≤ (MainScales.constants (d+2)).microscopic*r)
    (step : micro ≤ r*(1/(294912*((2*Hairpin.depth d : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith only [p.positive] : Q/8 ≤ Q)
      (MainScales.constants (d+2)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0 ≤ 8*r := by positivity
    let marks := fun i => b.inclusion ⁻¹' A.outerSphere i
    GlobalSeparateSectorNonempty (H:=H) σ p ha hw hr ref marks ∧
      (16*r < δ → GlobalJointSectorNonempty (H:=H) σ p ha hw hr ref marks) := by
  intro sr hw ref ha marks
  obtain ⟨P⟩ := round.nonempty_presentation b
  have h := unmarked_bridge_physical_nonempty p P A.marked A.marked_apart A.marked_near
    (A.tameBoundary_outer ann annRange annTame fill) hδ gap hr hm sq H σ ext small step D dim
  have eq : (fun i => b.inclusion ⁻¹' (A.marked i).outerSource) = marks :=
    funext fun i => by rw [A.marked_outerSource]
  simpa only [eq] using h

/-- Theorem 9.11 with two radii. The outer disks are tame regions at the
radius `Q` of the bridge, and the annuli are tame embeddings at a radius `e`
above the working width `8r`. Both sectors are on the half-collars of depth
`Q/2`. -/
theorem manuscript_bridge_sector_nonempty_mixed (p : Point b Q)
    (round : HasRoundChart (d+2) M) (A : StandardEnds p.f)
    (ann : Bool → ImmersedRegion (d+2) Ma Na)
    (annRange : ∀ i, range (ann i).map = (A.outer i).image \ interior (A.inner i).image)
    {e : ℝ} (annTame : ∀ i, IsTameEmbedding (ann i) e)
    (fillE : ∀ i, (A.outer i).toImmersedRegion.IsTame e)
    (fill : ∀ i, (A.outer i).toImmersedRegion.IsTame Q) {δ : ℝ} (hδ : 0 ≤ δ)
    (gap : ∀ x ∈ (A.outer false).image, ∀ y ∈ (A.outer true).image, δ ≤ dist x y)
    {r micro : ℝ} (hr : 0 < r) (hm : 0 < micro) (he : 8*r < e)
    (sq : r ≤ (MainScales.constants (d+2)).macroscopic*(Q/8))
    (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (d+2))) (σ : GlobalState H.siteBasis)
    (ext : MicroExtendible H σ micro r)
    (small : micro ≤ (MainScales.constants (d+2)).microscopic*r)
    (step : micro ≤ r*(1/(294912*((2*Hairpin.depth d : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith only [p.positive] : Q/8 ≤ Q)
      (MainScales.constants (d+2)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0 ≤ 8*r := by positivity
    let marks := fun i => b.inclusion ⁻¹' A.outerSphere i
    GlobalSeparateSectorNonempty (H:=H) σ p ha hw hr ref marks ∧
      (16*r < δ → GlobalJointSectorNonempty (H:=H) σ p ha hw hr ref marks) := by
  intro sr hw ref ha marks
  obtain ⟨P⟩ := round.nonempty_presentation b
  have h := inward_unmarked_bridge_physical_nonempty p P A.marked A.marked_apart A.marked_near
    fill (A.tameBoundary_outer ann annRange annTame fillE) hδ gap hr hm he sq H σ ext small
    step D dim
  have eq : (fun i => b.inclusion ⁻¹' (A.marked i).outerSource) = marks :=
    funext fun i => by rw [A.marked_outerSource]
  simpa only [eq] using h

/-- Theorem 9.11 with the assumption on the source as stated: it is
diffeomorphic, as a smooth manifold with boundary, to an actual round region
with arbitrary centers and radii. -/
theorem manuscript_bridge_sector_nonempty_of_diffeomorph (p : Point b Q)
    (R : RoundRegion (d+2)) (Φ : Diffeomorph (𝓡∂ (d+2)) (𝓡∂ (d+2)) M R.Source ∞)
    (A : StandardEnds p.f) (ann : Bool → ImmersedRegion (d+2) Ma Na)
    (annRange : ∀ i, range (ann i).map = (A.outer i).image \ interior (A.inner i).image)
    (annTame : ∀ i, IsTameEmbedding (ann i) Q)
    (fill : ∀ i, (A.outer i).toImmersedRegion.IsTame Q) {δ : ℝ} (hδ : 0 ≤ δ)
    (gap : ∀ x ∈ (A.outer false).image, ∀ y ∈ (A.outer true).image, δ ≤ dist x y)
    {r micro : ℝ} (hr : 0 < r) (hm : 0 < micro)
    (sq : r ≤ (MainScales.constants (d+2)).macroscopic*(Q/8))
    (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (d+2))) (σ : GlobalState H.siteBasis)
    (ext : MicroExtendible H σ micro r)
    (small : micro ≤ (MainScales.constants (d+2)).microscopic*r)
    (step : micro ≤ r*(1/(294912*((2*Hairpin.depth d : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith only [p.positive] : Q/8 ≤ Q)
      (MainScales.constants (d+2)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0 ≤ 8*r := by positivity
    let marks := fun i => b.inclusion ⁻¹' A.outerSphere i
    GlobalSeparateSectorNonempty (H:=H) σ p ha hw hr ref marks ∧
      (16*r < δ → GlobalJointSectorNonempty (H:=H) σ p ha hw hr ref marks) :=
  manuscript_bridge_sector_nonempty p (R.hasRoundChart_of_diffeomorph Φ) A ann annRange annTame
    fill hδ gap hr hm sq H σ ext small step D dim

/-- **Theorem 9.11 with every hypothesis explicit.**

* `round`: the source has an unmarked round chart;
* `outer`, `inner`, `nested`: the disks `I_i ⊆ interior F_i`;
* `piece`, `compact`, `inj`, `shell`, `apart`: two disjoint compact annular
  pieces of the source, embedded by the immersion onto the shells;
* `tube`, `closed`, `cover`, `seam`: a closed tube which with the two pieces
  covers the source and meets each piece only in points mapped to the inner
  sphere;
* `ann`, `annRange`, `annTame`: each shell is the range of a tame embedding
  at `Q`, two-sided;
* `fill`: each outer disk is a tame region at `Q`;
* `gap`: the two outer disks are at distance at least `δ ≥ 0`;
* `hr`, `hm`, `sq`, `small`, `step`: the scales `micro ≪ r ≪ Q`;
* `ext`: the global state is locally extendible at these scales;
* `dim`: the local dimension of unit balls is at most `D`.

The outer sphere of label `i` is `piece i ∩ f ⁻¹' frontier (outer i)`. -/
theorem manuscript_bridge_sector_nonempty_of_decomposition (p : Point b Q)
    (round : HasRoundChart (d+2) M) (outer inner : Bool → SmoothDiskEmbedding (d+2))
    (nested : ∀ i, (inner i).image ⊆ interior (outer i).image)
    (piece : Bool → Set M) (compact : ∀ i, IsCompact (piece i))
    (inj : ∀ i, InjOn p.f.map (piece i))
    (shell : ∀ i, p.f.map '' piece i = (outer i).image \ interior (inner i).image)
    (apart : Disjoint (piece false) (piece true)) (tube : Set M) (closed : IsClosed tube)
    (cover : ∀ x, x ∈ piece false ∪ piece true ∪ tube)
    (seam : ∀ i, MapsTo p.f.map (piece i ∩ tube) (frontier (inner i).image))
    (ann : Bool → ImmersedRegion (d+2) Ma Na)
    (annRange : ∀ i, range (ann i).map = (outer i).image \ interior (inner i).image)
    (annTame : ∀ i, IsTameEmbedding (ann i) Q)
    (fill : ∀ i, (outer i).toImmersedRegion.IsTame Q) {δ : ℝ} (hδ : 0 ≤ δ)
    (gap : ∀ x ∈ (outer false).image, ∀ y ∈ (outer true).image, δ ≤ dist x y)
    {r micro : ℝ} (hr : 0 < r) (hm : 0 < micro)
    (sq : r ≤ (MainScales.constants (d+2)).macroscopic*(Q/8))
    (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (d+2))) (σ : GlobalState H.siteBasis)
    (ext : MicroExtendible H σ micro r)
    (small : micro ≤ (MainScales.constants (d+2)).microscopic*r)
    (step : micro ≤ r*(1/(294912*((2*Hairpin.depth d : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith only [p.positive] : Q/8 ≤ Q)
      (MainScales.constants (d+2)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0 ≤ 8*r := by positivity
    let marks := fun i => b.inclusion ⁻¹' (piece i ∩ p.f.map ⁻¹' frontier (outer i).image)
    GlobalSeparateSectorNonempty (H:=H) σ p ha hw hr ref marks ∧
      (16*r < δ → GlobalJointSectorNonempty (H:=H) σ p ha hw hr ref marks) :=
  manuscript_bridge_sector_nonempty p round
    (StandardEnds.ofInnerAttachments outer inner nested piece compact inj shell apart tube
      closed cover seam)
    ann annRange annTame fill hδ gap hr hm sq H σ ext small step D dim

end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.StandardEnds.tameBoundary_outer,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.manuscript_bridge_sector_nonempty,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.manuscript_bridge_sector_nonempty_mixed,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.manuscript_bridge_sector_nonempty_of_diffeomorph,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.manuscript_bridge_sector_nonempty_of_decomposition] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.manuscript_bridge_sector_nonempty
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.manuscript_bridge_sector_nonempty_mixed
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.manuscript_bridge_sector_nonempty_of_diffeomorph
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.manuscript_bridge_sector_nonempty_of_decomposition
