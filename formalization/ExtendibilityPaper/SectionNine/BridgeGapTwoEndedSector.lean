import ExtendibilityPaper.SectionNine.BridgeGapHostHairpin
import ExtendibilityPaper.SectionNine.BridgeGapSectorExampleDisk

/-! The physical sector on the planar hairpin bridge with a lobe filling.

The host is the realized hairpin bridge on the round disk with two round
holes. Its two labeled ends are the hole circles, with their face labels
on the round source. One outer filling is the lobe with exterior gap at
most `2 δ`. The bridge and both fillings are tame at one radius `Q`, in the
sense of a curvature bound and an inward collar, for every `δ`.

The radius `Q` is fixed first. For every data radius `r` with
`128 * r ≤ Q` and every thickness `micro`, a bridge of the family and a
two-qubit reference on it satisfy the microscopic hypothesis and the unit
dimension bound, while the separate and the joint sector on the labeled
half-collars are empty. The bridge and the reference depend on `r` and
`micro` through the gap, which is chosen last.

Consequently the charted form of Theorem 9.11 in the plane does not hold
without its exterior tube hypotheses. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold Real
namespace ExtendibilityPaper.SectionNine.GapSector
open _root_.ExtendibilityPaper.Geometry ExteriorGap BridgeFrame TameParameterSpace BridgeSpine
  Hairpin HairpinJoin HairpinSeedGeometry.Shoulder GeometricCollar GapHost

private theorem outer_three : (0:ℝ) < 3 := by norm_num

section General
variable (u v : Geometry.Ambient 2) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (sep : 2 ≤ dist u v) {ρ : ℝ}
  (hρ : 0 < ρ) (small : ρ < 1/2)
local notation "hg" => holeFunction_smooth u v ρ
local notation "hL" => outer_three
local notation "hhole" => holeFunction_hole hu hv sep small hρ
local notation "hreg" => holeFunction_regular sep small hρ
local notation "X" => SmoothHoledBall.Source (holeFunction u v ρ) 0 (0:Geometry.Ambient 2) 3
local notation "j" => SmoothHoledBall.immersedRegion hg hL hhole hreg

include hu hv sep hρ small in
/-- The hairpin bridge on the round source with centers `u`, `v` and hole
radius `ρ`. One radius `Q` and one label `i₀` are fixed first. For all
`r` and `micro` with `128 * r ≤ Q` there are a bridge `p` that is tame at
`Q`, fillings `F` that are tame at `Q` as regions, face labels `a` on the
two hole circles, and two sites, such that the two-qubit reference
satisfies the microscopic hypothesis and the unit dimension bound and both
sectors on the labeled half-collars are empty. -/
theorem hairpin_gap_sector_empty :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
    haveI := SmoothHoledBall.source_isManifold hg hL hhole hreg
    haveI := SmoothHoledBall.boundary_isManifold hg hL hhole hreg
    haveI : CompactSpace X :=
      isCompact_iff_compactSpace.mp (SmoothHoledBall.isCompact_source hg hL hhole)
    ∃ (Q : ℝ) (i₀ : Bool), 0 < Q ∧ ∀ r micro : ℝ, 0 < r → 0 < micro → 128 * r ≤ Q →
      ∃ (p : Point (j).boundary Q) (F : Bool → SmoothDiskEmbedding 2)
        (a : OuterFaceLabels j p u v ρ F) (x y : Geometry.Ambient 2),
        (∀ i, (F i).toImmersedRegion.IsTame Q) ∧
        (∀ i, range (a.label i) = {n | n.val ∈ sphere (if i then v else u) ρ}) ∧
        (∀ e : ℝ, (F i₀).IsTameBoundary e → e < r) ∧
        MicroExtendible (ExteriorDimer.system x y) (ExteriorDimer.state x y) micro r ∧
        (∀ c, Fintype.card
          ((ExteriorDimer.system x y).RegionBasis (ball c 1) isBounded_ball) ≤ 4) ∧
        ∀ (hr : 0 < r) (ha : 0 ≤ 8 * r) (haR : 8 * r < Q) (hrR : r ≤ Q),
          ¬GlobalSeparateSectorNonempty (ExteriorDimer.state x y) p ha haR hr hrR
            (fun i => range (a.label i)) ∧
          ¬GlobalJointSectorNonempty (ExteriorDimer.state x y) p ha haR hr hrR
            (fun i => range (a.label i)) := by
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
  have := SmoothHoledBall.source_isManifold hg hL hhole hreg
  have := SmoothHoledBall.boundary_isManifold hg hL hhole hreg
  have : CompactSpace X :=
    isCompact_iff_compactSpace.mp (SmoothHoledBall.isCompact_source hg hL hhole)
  obtain ⟨Q, i₀, _, hQ, -, host⟩ := exists_hairpin_gap_host u v hu hv sep hρ small
  refine ⟨Q, i₀, hQ, fun r micro hr hm hscale => ?_⟩
  have hη : 0 < min (r/2) (2*micro/3) := lt_min (by positivity) (by positivity)
  have h₀ : 0 < min (1/4) (min (r/2) (2*micro/3) / 4) := lt_min (by norm_num) (by positivity)
  have h₁ : min (1/4) (min (r/2) (2*micro/3) / 4) ≤ 1/4 := min_le_left _ _
  obtain ⟨p, F, -, lobeEq, tame, -, ⟨a, ranges⟩, exterior⟩ := host h₀ h₁
  have angle := min_le_right (1/4) (min (r/2) (2*micro/3) / 4)
  have width := gap_le h₀ h₁
  have narrow : 2 * gap (min (1/4) (min (r/2) (2*micro/3) / 4)) < r := by
    linarith [min_le_left (r/2) (2*micro/3)]
  have short : 3 * gap (min (1/4) (min (r/2) (2*micro/3) / 4)) < 2 * micro := by
    linarith [min_le_right (r/2) (2*micro/3)]
  obtain ⟨_, ν, _, ⟨w⟩⟩ := tame i₀
  have facing : ∀ D : SmoothDiskEmbedding 2, D = lobe h₀ h₁ →
      ∀ (ν : D.toImmersedRegion.UnitNormal) (_ : D.toImmersedRegion.InnerNormalCollar ν Q),
        Nonempty (FacingPair D ν (gap (min (1/4) (min (r/2) (2*micro/3) / 4)))) := by
    rintro D rfl ν w
    exact ⟨facingPair h₀ h₁ w hQ⟩
  obtain ⟨pair⟩ := facing (F i₀) lobeEq ν w
  obtain ⟨x, y, extendible, dimension, separate, joint⟩ :=
    charted_endpoint_gap_refutes p a hr (by positivity) (by linarith) (by linarith) hscale i₀ w hQ
      pair (micro := micro) narrow short
  refine ⟨p, F, a, x, y, tame, ranges, fun e he => ?_, extendible, dimension,
    fun _ _ _ _ => ⟨separate, joint⟩⟩
  have bound := exterior e he
  linarith [min_le_left (r/2) (2*micro/3)]

end General

/-! ### Explicit centers and the statement refuted -/

/-- The charted form of Theorem 9.11 in the plane for the separate sector,
with the exterior tube of the fillings and its lower bound `8 * r` removed.
All other hypotheses are kept: a round source, tame fillings, face labels,
the numerical hypotheses, the microscopic hypothesis and a unit dimension
bound. The separation of the fillings is not listed, since it enters only
the joint conclusion. -/
def InwardOnlyChartedStatement : Prop :=
  ∀ (Y B : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
    [TopologicalSpace B] [ChartedSpace (Geometry.Ambient (2 - 1)) B]
    [IsManifold (𝓡∂ 2) ∞ Y] [IsManifold (𝓡 (2 - 1)) ∞ B] [CompactSpace Y] [T2Space Y]
    (b : SmoothBoundary 2 Y B) (Q : ℝ) (q : Point b Q) (u v : Geometry.Ambient 2)
    (_ : ‖u‖ ≤ 1) (_ : ‖v‖ ≤ 1) (_ : 2 ≤ dist u v) (ρ : ℝ) (_ : 0 < ρ) (_ : ρ < 1/2)
    (k : ImmersedRegion 2 Y B) (_ : Injective k.map) (_ : range k.map = roundSource u v ρ)
    (G : Bool → SmoothDiskEmbedding 2) (_ : ∀ i, (G i).toImmersedRegion.IsTame Q)
    (c : OuterFaceLabels k q u v ρ G) (r micro : ℝ) (_ : PlanarScales Q r micro)
    (H : AmbientSpinSystem.{0,0} (Geometry.Ambient 2)) (σ : GlobalState H.siteBasis)
    (_ : MicroExtendible H σ micro r) (D : ℕ)
    (_ : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D)
    (hr : 0 < r) (ha : 0 ≤ 8 * r) (haR : 8 * r < Q) (hrR : r ≤ Q),
    GlobalSeparateSectorNonempty σ q ha haR hr hrR (fun i => range (c.label i))

section Explicit

private theorem center_le : ‖RoundBall.e0 2‖ ≤ 1 := (RoundBall.norm_e0 2).le

private theorem center_le' : ‖-RoundBall.e0 2‖ ≤ 1 := by rw [norm_neg]; exact center_le

private theorem centers_apart : 2 ≤ dist (RoundBall.e0 2) (-RoundBall.e0 2) := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ (RoundBall.e0 2), norm_smul, RoundBall.norm_e0]
  norm_num

private theorem quarter_pos : (0:ℝ) < 1/4 := by norm_num

private theorem quarter_small : (1/4:ℝ) < 1/2 := by norm_num

local notation "u₀" => RoundBall.e0 2
local notation "v₀" => -RoundBall.e0 2
local notation "hg₀" => holeFunction_smooth u₀ v₀ (1/4)
local notation "hhole₀" => holeFunction_hole center_le center_le' centers_apart quarter_small quarter_pos
local notation "hreg₀" => holeFunction_regular centers_apart quarter_small quarter_pos
local notation "X₀" => SmoothHoledBall.Source (holeFunction u₀ v₀ (1/4)) 0 (0:Geometry.Ambient 2) 3
local notation "j₀" => SmoothHoledBall.immersedRegion hg₀ outer_three hhole₀ hreg₀

/-- The two-ended statement with explicit centers `e₀`, `-e₀` and hole
radius `1/4`, at the numerical hypotheses of Theorem 9.11. The radius `Q`
is fixed first, the numerical hypotheses can be met, and for every `r`
and `micro` meeting them some bridge of the family has a reference with
the microscopic hypothesis for which both sectors on the two labeled hole
circles are empty. -/
theorem explicit_hairpin_gap_sector_empty :
    letI := SmoothHoledBall.sourceChartedSpace hg₀ outer_three hhole₀ hreg₀
    letI := SmoothHoledBall.boundaryChartedSpace hg₀ outer_three hhole₀ hreg₀
    haveI := SmoothHoledBall.source_isManifold hg₀ outer_three hhole₀ hreg₀
    haveI := SmoothHoledBall.boundary_isManifold hg₀ outer_three hhole₀ hreg₀
    haveI : CompactSpace X₀ :=
      isCompact_iff_compactSpace.mp (SmoothHoledBall.isCompact_source hg₀ outer_three hhole₀)
    ∃ Q : ℝ, 0 < Q ∧ (∃ r micro, PlanarScales Q r micro) ∧
      ∀ r micro : ℝ, PlanarScales Q r micro →
        ∃ (p : Point (j₀).boundary Q) (F : Bool → SmoothDiskEmbedding 2)
          (a : OuterFaceLabels j₀ p u₀ v₀ (1/4) F) (x y : Geometry.Ambient 2),
          (∀ i, (F i).toImmersedRegion.IsTame Q) ∧
          (∀ i, range (a.label i) = {n | n.val ∈ sphere (if i then v₀ else u₀) (1/4)}) ∧
          MicroExtendible (ExteriorDimer.system x y) (ExteriorDimer.state x y) micro r ∧
          (∀ c, Fintype.card
            ((ExteriorDimer.system x y).RegionBasis (ball c 1) isBounded_ball) ≤ 4) ∧
          ∀ (hr : 0 < r) (ha : 0 ≤ 8 * r) (haR : 8 * r < Q) (hrR : r ≤ Q),
            ¬GlobalSeparateSectorNonempty (ExteriorDimer.state x y) p ha haR hr hrR
              (fun i => range (a.label i)) ∧
            ¬GlobalJointSectorNonempty (ExteriorDimer.state x y) p ha haR hr hrR
              (fun i => range (a.label i)) := by
  obtain ⟨Q, _, hQ, bridges⟩ := hairpin_gap_sector_empty u₀ v₀ center_le center_le' centers_apart
    quarter_pos quarter_small
  refine ⟨Q, hQ, exists_planarScales hQ, fun r micro scales => ?_⟩
  obtain ⟨p, F, a, x, y, tame, ranges, -, rest⟩ :=
    bridges r micro scales.1 scales.2.1 scales.working.1
  exact ⟨p, F, a, x, y, tame, ranges, rest⟩

/-- The charted form of Theorem 9.11 in the plane fails for the separate
sector once the exterior tube hypotheses are removed. -/
theorem not_inwardOnlyChartedStatement : ¬InwardOnlyChartedStatement := by
  intro all
  let := SmoothHoledBall.sourceChartedSpace hg₀ outer_three hhole₀ hreg₀
  let := SmoothHoledBall.boundaryChartedSpace hg₀ outer_three hhole₀ hreg₀
  have := SmoothHoledBall.source_isManifold hg₀ outer_three hhole₀ hreg₀
  have := SmoothHoledBall.boundary_isManifold hg₀ outer_three hhole₀ hreg₀
  have : CompactSpace X₀ :=
    isCompact_iff_compactSpace.mp (SmoothHoledBall.isCompact_source hg₀ outer_three hhole₀)
  obtain ⟨Q, hQ, ⟨r, micro, scales⟩, bridges⟩ := explicit_hairpin_gap_sector_empty
  obtain ⟨p, F, a, x, y, tame, -, extendible, dimension, empty⟩ := bridges r micro scales
  obtain ⟨ij, model⟩ := roundChart_spec center_le center_le' centers_apart quarter_small quarter_pos
  have ha : 0 ≤ 8 * r := mul_nonneg (by norm_num) scales.1.le
  exact (empty scales.1 ha scales.working.2.1 scales.working.2.2).1
    (all X₀ _ _ Q p u₀ v₀ center_le center_le' centers_apart (1/4) quarter_pos quarter_small j₀ ij
      model F tame a r micro scales _ _ extendible 4 dimension scales.1 ha scales.working.2.1
      scales.working.2.2)

end Explicit

end ExtendibilityPaper.SectionNine.GapSector

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.GapSector.hairpin_gap_sector_empty,
      ``ExtendibilityPaper.SectionNine.GapSector.explicit_hairpin_gap_sector_empty,
      ``ExtendibilityPaper.SectionNine.GapSector.not_inwardOnlyChartedStatement] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
