import ExtendibilityPaper.SectionNine.BridgeInwardExteriorOccurrenceSegment
import ExtendibilityPaper.SectionNine.BridgeInwardExteriorGap
import ExtendibilityPaper.SectionNine.BridgeFrameEndNormalMatch
import ExtendibilityPaper.SectionNine.BridgeUnmarkedSourceChart

/-! Emptiness of the physical sector at an end with a facing gap.

Two boundary points of one labeled end face each other when their normals
are opposite and the second lies on the outward normal ray of the first at
height `g`. One qubit is placed at depth `g` behind each of them, in the
maximally entangled state. This reference satisfies the microscopic
hypothesis once `3 * g < 2 * micro`, and for `2 * g < r` both sectors on
the labeled half-collars against it are empty.

The facing points are derived from a labeled inward filling that has a
facing pair. The labels enter through their range, the face equation and
the inward side condition, as in the hypotheses of the nonemptiness
theorems. The host is an arbitrary tame point. Nothing here constructs a
bridge. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SectionNine.GapSector
open _root_.ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameStateFamily
  ImmersedConstraints GeometricCollar ExteriorObstruction ExteriorGap BridgeFrame BridgeSpine
variable {d : ℕ} [NeZero d]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

section Labels
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- A facing pair of a labeled inward filling gives two labeled boundary
points of the host with opposite host normals, the second on the outward
host normal ray of the first at the height of the gap. Only the frontier
of the filling, the inward side and its own collar are used. -/
theorem exists_facing_labels (p : Point b R) (F : SmoothDiskEmbedding d)
    (j : RoundBall.Boundary d → N) (jo : IsOpen (range j))
    (face : range (p.f.boundaryMap ∘ j) = frontier F.image)
    (inward : ∀ n, ∀ᶠ s in 𝓝[>] (0:ℝ), p.f.boundaryMap (j n) - s • p.normal.map (j n) ∈ F.image)
    {ν : F.toImmersedRegion.UnitNormal} {S : ℝ} (v : F.toImmersedRegion.InnerNormalCollar ν S)
    (hS : 0 < S) {g : ℝ} (pair : FacingPair F ν g) :
    ∃ k₁ k₂, p.normal.map (j k₂) = -p.normal.map (j k₁) ∧
      p.f.boundaryMap (j k₂) = p.f.boundaryMap (j k₁) + g • p.normal.map (j k₁) := by
  obtain ⟨s, hs, n, tube, same⟩ := BridgeFrame.small_outward_reference F v hS
  have feet := F.boundaryMap_range_eq_frontier.trans face.symm
  have foot (x : RoundBall.Boundary d) :
      ∃ k, F.boundaryMap x = p.f.boundaryMap (j k) ∧ ν.map x = p.normal.map (j k) := by
    obtain ⟨k, hk⟩ := feet ▸ mem_range_self (f := F.boundaryMap) x
    exact ⟨k, hk.symm, (same x).symm.trans
      (BridgeFrame.matched_outer_normal F j jo face p.normal inward n hs tube x k hk.symm)⟩
  obtain ⟨k₁, e₁, n₁⟩ := foot pair.first
  obtain ⟨k₂, e₂, n₂⟩ := foot pair.second
  exact ⟨k₁, k₂, by rw [← n₂, ← n₁, pair.opposite], by rw [← e₂, ← e₁, ← n₁, pair.across]⟩

end Labels

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ}

section Facing
variable (p : Point b R) {r : ℝ} (hr : 0 < r) (ha : 0 ≤ 8*r) (haR : 8*r < R) (hrR : r ≤ R)
  (ends : Bool → Set N)

/-- Two facing boundary points of the labeled end `i`. One qubit at depth
`s` behind the first and one at depth `s'` behind the second, which is at
height `g + s'` on the outward normal ray of the first. The separate
sector of the entangled pair is empty. -/
theorem pair_sector_empty_of_facing (hscale : 128*r ≤ R) (i : Bool) {n₁ n₂ : N}
    (h₁ : n₁ ∈ ends i) (h₂ : n₂ ∈ ends i) {g : ℝ} (hg : 0 < g)
    (opposite : p.normal.map n₂ = -p.normal.map n₁)
    (across : p.f.boundaryMap n₂ = p.f.boundaryMap n₁ + g • p.normal.map n₁)
    {s s' : ℝ} (hs : 0 ≤ s) (hsr : s < r) (hs' : 0 ≤ s') (fit : g + s' < r) :
    ¬GlobalSeparateSectorNonempty
      (ExteriorDimer.state (p.f.boundaryMap n₁ - s • p.normal.map n₁)
        (p.f.boundaryMap n₁ + (g + s') • p.normal.map n₁)) p ha haR hr hrR ends := by
  apply pair_not_globalSeparateSectorNonempty p hr ha haR hrR ends hscale i h₁ hs hsr
    (by linarith) fit
  have hR := p.positive
  refine ⟨original b (8*r) (p.collar.chart (n₂, inwardHalf s')),
    ⟨_, mem_materialBand h₂ hs' (by linarith), rfl⟩, ?_⟩
  change p.completedMap (8*r) (original b (8*r) _) = _
  have source : (n₂, inwardHalf s') ∈ p.collar.chart.source := by
    rw [p.collar.source_eq]
    change max 0 s' < R
    rw [max_eq_right hs']
    linarith
  rw [p.completedMap_original, p.collar.normal_formula _ source]
  change p.f.boundaryMap n₂ - max 0 s' • p.normal.map n₂ = _
  rw [max_eq_right hs', across, opposite, add_smul, smul_neg]
  abel

/-- The plug-in for two facing boundary points of a labeled end. With both
qubits at depth `g`, the reference satisfies the scheduled microscopic
hypothesis and the unit dimension bound, and both sectors are empty. The
gap `g` is constrained only by the last two hypotheses. -/
theorem facing_gap_refutes (hscale : 128*r ≤ R) (i : Bool) {n₁ n₂ : N}
    (h₁ : n₁ ∈ ends i) (h₂ : n₂ ∈ ends i) {g : ℝ} (hg : 0 < g)
    (opposite : p.normal.map n₂ = -p.normal.map n₁)
    (across : p.f.boundaryMap n₂ = p.f.boundaryMap n₁ + g • p.normal.map n₁)
    {micro : ℝ} (narrow : 2*g < r) (short : 3*g < 2*micro) :
    ∃ x y : Ambient d,
      MicroExtendible (ExteriorDimer.system x y) (ExteriorDimer.state x y) micro r ∧
      (∀ c, Fintype.card ((ExteriorDimer.system x y).RegionBasis (ball c 1) isBounded_ball) ≤ 4) ∧
      ¬GlobalSeparateSectorNonempty (ExteriorDimer.state x y) p ha haR hr hrR ends ∧
      ¬GlobalJointSectorNonempty (ExteriorDimer.state x y) p ha haR hr hrR ends := by
  have separate := pair_sector_empty_of_facing p hr ha haR hrR ends hscale i h₁ h₂ hg opposite
    across (s := g) (s' := g) hg.le (by linarith) hg.le (by linarith)
  exact ⟨_, _, pair_microExtendible p n₁ hg.le (by linarith) (by linarith),
    ExteriorDimer.dimension_bound _ _, separate, fun joint => separate joint.separate⟩

/-- The plug-in for a labeled inward filling with a facing pair. The labels
`j` take values in the end `i`. The filling `F` is any filled disk whose
frontier is the labeled face and which contains the inward side. -/
theorem labeled_filling_gap_refutes (hscale : 128*r ≤ R) (i : Bool)
    (F : SmoothDiskEmbedding d) (j : RoundBall.Boundary d → N) (jo : IsOpen (range j))
    (sub : range j ⊆ ends i) (face : range (p.f.boundaryMap ∘ j) = frontier F.image)
    (inward : ∀ n, ∀ᶠ s in 𝓝[>] (0:ℝ), p.f.boundaryMap (j n) - s • p.normal.map (j n) ∈ F.image)
    {ν : F.toImmersedRegion.UnitNormal} {S : ℝ} (v : F.toImmersedRegion.InnerNormalCollar ν S)
    (hS : 0 < S) {g : ℝ} (pair : FacingPair F ν g)
    {micro : ℝ} (narrow : 2*g < r) (short : 3*g < 2*micro) :
    ∃ x y : Ambient d,
      MicroExtendible (ExteriorDimer.system x y) (ExteriorDimer.state x y) micro r ∧
      (∀ c, Fintype.card ((ExteriorDimer.system x y).RegionBasis (ball c 1) isBounded_ball) ≤ 4) ∧
      ¬GlobalSeparateSectorNonempty (ExteriorDimer.state x y) p ha haR hr hrR ends ∧
      ¬GlobalJointSectorNonempty (ExteriorDimer.state x y) p ha haR hr hrR ends := by
  obtain ⟨k₁, k₂, opposite, across⟩ := exists_facing_labels p F j jo face inward v hS pair
  exact facing_gap_refutes p hr ha haR hrR ends hscale i (sub (mem_range_self k₁))
    (sub (mem_range_self k₂)) pair.positive opposite across narrow short

/-- The same for a filling `G` with the image of a disk `F` that has the
facing pair, for instance a reparametrized lobe. -/
theorem labeled_filling_gap_refutes_of_image_eq (hscale : 128*r ≤ R) (i : Bool)
    (G F : SmoothDiskEmbedding d) (same : G.image = F.image)
    (j : RoundBall.Boundary d → N) (jo : IsOpen (range j))
    (sub : range j ⊆ ends i) (face : range (p.f.boundaryMap ∘ j) = frontier G.image)
    (inward : ∀ n, ∀ᶠ s in 𝓝[>] (0:ℝ), p.f.boundaryMap (j n) - s • p.normal.map (j n) ∈ G.image)
    {ν : F.toImmersedRegion.UnitNormal} {S : ℝ} (v : F.toImmersedRegion.InnerNormalCollar ν S)
    (hS : 0 < S) {g : ℝ} (pair : FacingPair F ν g)
    {micro : ℝ} (narrow : 2*g < r) (short : 3*g < 2*micro) :
    ∃ x y : Ambient d,
      MicroExtendible (ExteriorDimer.system x y) (ExteriorDimer.state x y) micro r ∧
      (∀ c, Fintype.card ((ExteriorDimer.system x y).RegionBasis (ball c 1) isBounded_ball) ≤ 4) ∧
      ¬GlobalSeparateSectorNonempty (ExteriorDimer.state x y) p ha haR hr hrR ends ∧
      ¬GlobalJointSectorNonempty (ExteriorDimer.state x y) p ha haR hr hrR ends :=
  labeled_filling_gap_refutes p hr ha haR hrR ends hscale i F j jo sub (same ▸ face)
    (same ▸ inward) v hS pair narrow short

end Facing

/-! ### Bridge endpoints

The two statements below take the endpoint data in the form used by the
nonemptiness theorems. They hold for every tame point with such an end. A
two-ended host with a facing pair on one outer filling is an input. -/
section Endpoint

/-- Charted endpoint. The sectors are on the ranges of the two labels, as
in the charted form of Theorem 9.11. -/
theorem charted_endpoint_gap_refutes {k : ImmersedRegion d M N} (p : Point b R)
    {u w : Ambient d} {ρ : ℝ} {G : Bool → SmoothDiskEmbedding d} (c : OuterFaceLabels k p u w ρ G)
    {r : ℝ} (hr : 0 < r) (ha : 0 ≤ 8*r) (haR : 8*r < R) (hrR : r ≤ R) (hscale : 128*r ≤ R)
    (i : Bool) {ν : (G i).toImmersedRegion.UnitNormal} {S : ℝ}
    (v : (G i).toImmersedRegion.InnerNormalCollar ν S) (hS : 0 < S) {g : ℝ}
    (pair : FacingPair (G i) ν g) {micro : ℝ} (narrow : 2*g < r) (short : 3*g < 2*micro) :
    ∃ x y : Ambient d,
      MicroExtendible (ExteriorDimer.system x y) (ExteriorDimer.state x y) micro r ∧
      (∀ c, Fintype.card ((ExteriorDimer.system x y).RegionBasis (ball c 1) isBounded_ball) ≤ 4) ∧
      ¬GlobalSeparateSectorNonempty (ExteriorDimer.state x y) p ha haR hr hrR
        (fun i => range (c.label i)) ∧
      ¬GlobalJointSectorNonempty (ExteriorDimer.state x y) p ha haR hr hrR
        (fun i => range (c.label i)) :=
  labeled_filling_gap_refutes p hr ha haR hrR (fun i => range (c.label i)) hscale i (G i)
    (c.label i) (c.open_range i) subset_rfl (c.face i) (c.inward i) v hS pair narrow short

/-- Unmarked endpoint. The hypotheses on the host are those of the unmarked
form of Theorem 9.11, without any exterior tube. One outer filling has a
facing pair of gap `g`. The sectors are on the marked outer boundaries. -/
theorem unmarked_endpoint_gap_refutes (hd : 2 ≤ d) (p : Point b R)
    (P : PuncturedPresentation d M N) (a : Bool → MarkedAnnularEnd p.f)
    (apart : Disjoint (a false).source (a true).source)
    (near : ∀ i n, (a i).mark (n,1) ∈ interior (a i).source)
    {r : ℝ} (hr : 0 < r) (ha : 0 ≤ 8*r) (haR : 8*r < R) (hrR : r ≤ R) (hscale : 128*r ≤ R)
    (i : Bool) {ν : (a i).outer.toImmersedRegion.UnitNormal} {S : ℝ}
    (v : (a i).outer.toImmersedRegion.InnerNormalCollar ν S) (hS : 0 < S) {g : ℝ}
    (pair : FacingPair (a i).outer ν g) {micro : ℝ} (narrow : 2*g < r) (short : 3*g < 2*micro) :
    ∃ x y : Ambient d,
      MicroExtendible (ExteriorDimer.system x y) (ExteriorDimer.state x y) micro r ∧
      (∀ c, Fintype.card ((ExteriorDimer.system x y).RegionBasis (ball c 1) isBounded_ball) ≤ 4) ∧
      ¬GlobalSeparateSectorNonempty (ExteriorDimer.state x y) p ha haR hr hrR
        (fun i => b.inclusion ⁻¹' (a i).outerSource) ∧
      ¬GlobalJointSectorNonempty (ExteriorDimer.state x y) p ha haR hr hrR
        (fun i => b.inclusion ⁻¹' (a i).outerSource) := by
  let e := RoundBall.e0 d
  have unit : ‖e‖ = 1 := RoundBall.norm_e0 _
  have neg : ‖-e‖ ≤ 1 := by rw [norm_neg, unit]
  have sep : 2 ≤ dist e (-e) := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ e, norm_smul, unit]
    norm_num
  obtain ⟨k, _, _, L, eq⟩ := chart_from_unmarked_source hd p P a apart near e (-e) unit.le neg sep
    (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  have h := charted_endpoint_gap_refutes p L hr ha haR hrR hscale i v hS pair
    (micro := micro) narrow short
  simpa only [funext eq] using h

end Endpoint

end ExtendibilityPaper.SectionNine.GapSector

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.GapSector.exists_facing_labels,
      ``ExtendibilityPaper.SectionNine.GapSector.pair_sector_empty_of_facing,
      ``ExtendibilityPaper.SectionNine.GapSector.facing_gap_refutes,
      ``ExtendibilityPaper.SectionNine.GapSector.labeled_filling_gap_refutes,
      ``ExtendibilityPaper.SectionNine.GapSector.labeled_filling_gap_refutes_of_image_eq,
      ``ExtendibilityPaper.SectionNine.GapSector.charted_endpoint_gap_refutes,
      ``ExtendibilityPaper.SectionNine.GapSector.unmarked_endpoint_gap_refutes] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
