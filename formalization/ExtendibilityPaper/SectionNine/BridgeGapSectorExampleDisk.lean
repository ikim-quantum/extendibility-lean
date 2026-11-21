import ExtendibilityPaper.SectionNine.BridgeGapSectorExample
import ExtendibilityPaper.SectionNine.BridgeInwardExteriorGapDisk
import ExtendibilityPaper.SectionNine.CapCircuits
import ExtendibilityPaper.MainScaleConstants

/-! A disk example. The host below is one planar smooth filled disk with
its whole boundary as the label. It is not a bridge: it has one boundary
component, no tube and no second end.

The disk is tame at a radius `R` fixed before every other choice, in the
one-sided sense of a curvature bound and an inward collar. At all scales
`r` and `micro` meeting the numerical hypotheses of Theorem 9.11 for this
`R`, a disk of the family with a small enough exterior gap carries a
two-qubit reference that satisfies the microscopic hypothesis and the unit
dimension bound, while no consistent state has the physical marginal of the
reference on the inward half-collar. The gap is chosen after the scales. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SectionNine.GapSector
open _root_.ExtendibilityPaper.Geometry TameParameterSpace GeometricCollar ExteriorGap

/-- The numerical hypotheses of Theorem 9.11 in the plane, at tame radius
`R`, data radius `r` and thickness `micro`. -/
def PlanarScales (R r micro : ℝ) : Prop :=
  0 < r ∧ 0 < micro ∧ r ≤ (MainScales.constants 2).macroscopic*(R/8) ∧
    micro ≤ (MainScales.constants 2).microscopic*r ∧
    micro ≤ r*(1/(294912*((2*Hairpin.depth 0 : ℕ):ℝ)^2))

/-- The numerical hypotheses can be met at every positive tame radius. -/
theorem exists_planarScales {R : ℝ} (hR : 0 < R) : ∃ r micro, PlanarScales R r micro := by
  have coarse := (MainScales.constants 2).macroscopic_pos
  have fine := (MainScales.constants 2).microscopic_pos
  have depth : (0:ℝ) < ((2*Hairpin.depth 0 : ℕ):ℝ) := by
    have h := Geometry.TameGrowth.one_le_packingBound_thirtyTwo (0+2)
    exact_mod_cast (by unfold Hairpin.depth; omega : 0 < 2*Hairpin.depth 0)
  have hr : 0 < (MainScales.constants 2).macroscopic*(R/8) := by positivity
  have step : 0 < (MainScales.constants 2).macroscopic*(R/8) *
      (1/(294912*((2*Hairpin.depth 0 : ℕ):ℝ)^2)) := by positivity
  exact ⟨_, _, hr, lt_min (mul_pos fine hr) step, le_rfl, min_le_left _ _, min_le_right _ _⟩

/-- These hypotheses give the three relations between `r` and `R` used by
the working completion and by the tested ball. -/
theorem PlanarScales.working {R r micro : ℝ} (h : PlanarScales R r micro) :
    128*r ≤ R ∧ 8*r < R ∧ r ≤ R := by
  obtain ⟨hr, _, sq, _, _⟩ := h
  have bound := MainScales.reconstruction_bound hr (MainScales.constants_transport_bound hr sq)
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Disk example. One radius `R` serves all scales. For every `r` and
`micro` meeting the numerical hypotheses, some planar filled disk `F` that
is tame at `R` in the one-sided sense, with the whole boundary as its
label, has a two-qubit reference with the microscopic hypothesis and the
unit dimension bound for which the separate and the joint sector on the
inward half-collar are both empty. -/
theorem disk_example :
    ∃ R : ℝ, 0 < R ∧ ∀ r micro : ℝ, PlanarScales R r micro →
      ∃ (F : SmoothDiskEmbedding 2) (p : Point F.toImmersedRegion.boundary R) (x y : Ambient 2),
        p.f = F.toImmersedRegion ∧
        MicroExtendible (ExteriorDimer.system x y) (ExteriorDimer.state x y) micro r ∧
        (∀ c, Fintype.card
          ((ExteriorDimer.system x y).RegionBasis (ball c 1) isBounded_ball) ≤ 4) ∧
        ∀ (hr : 0 < r) (ha : 0 ≤ 8*r) (haR : 8*r < R) (hrR : r ≤ R),
          ¬GlobalSeparateSectorNonempty (ExteriorDimer.state x y) p ha haR hr hrR
            (fun _ => univ) ∧
          ¬GlobalJointSectorNonempty (ExteriorDimer.state x y) p ha haR hr hrR
            (fun _ => univ) := by
  obtain ⟨R, hR, family⟩ := exists_inward_tame_disk_small_exterior_gap
  refine ⟨R, hR, fun r micro scales => ?_⟩
  obtain ⟨hscale, haR, hrR⟩ := scales.working
  obtain ⟨hr, hm, _, _, _⟩ := scales
  obtain ⟨F, ν, g, curv, ⟨v⟩, small, ⟨pair⟩, _⟩ :=
    family (min (r/2) (2*micro/3)) (lt_min (by positivity) (by positivity))
  have narrow : 2*g < r := by linarith [small.trans_le (min_le_left (r/2) (2*micro/3))]
  have short : 3*g < 2*micro := by linarith [small.trans_le (min_le_right (r/2) (2*micro/3))]
  let p : Point F.toImmersedRegion.boundary R := ⟨F.toImmersedRegion, rfl, ν, hR, curv, ⟨v⟩⟩
  obtain ⟨x, y, extendible, dimension, separate, joint⟩ :=
    facing_gap_refutes p hr (by positivity) haR hrR (fun _ => univ) hscale true
      (mem_univ pair.first) (mem_univ pair.second) pair.positive pair.opposite pair.across
      (micro := micro) narrow short
  exact ⟨F, p, x, y, rfl, extendible, dimension, fun _ _ _ _ => ⟨separate, joint⟩⟩

/-- Disk example with the scales chosen. There are a tame radius, a data
radius and a thickness meeting the numerical hypotheses of Theorem 9.11,
and a planar filled disk with the whole boundary as its label, for which
the sector on the inward half-collar is empty. -/
theorem exists_disk_example :
    ∃ (R r micro : ℝ) (_ : 0 < R) (scales : PlanarScales R r micro)
      (F : SmoothDiskEmbedding 2) (p : Point F.toImmersedRegion.boundary R) (x y : Ambient 2),
        p.f = F.toImmersedRegion ∧
        MicroExtendible (ExteriorDimer.system x y) (ExteriorDimer.state x y) micro r ∧
        (∀ c, Fintype.card
          ((ExteriorDimer.system x y).RegionBasis (ball c 1) isBounded_ball) ≤ 4) ∧
        ¬GlobalSeparateSectorNonempty (ExteriorDimer.state x y) p
          (mul_nonneg (by norm_num) scales.1.le) scales.working.2.1 scales.1 scales.working.2.2
          (fun _ => univ) := by
  obtain ⟨R, hR, disks⟩ := disk_example
  obtain ⟨r, micro, scales⟩ := exists_planarScales hR
  obtain ⟨F, p, x, y, host, extendible, dimension, empty⟩ := disks r micro scales
  exact ⟨R, r, micro, hR, scales, F, p, x, y, host, extendible, dimension,
    (empty scales.1 _ scales.working.2.1 scales.working.2.2).1⟩

end ExtendibilityPaper.SectionNine.GapSector

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.GapSector.exists_planarScales,
      ``ExtendibilityPaper.SectionNine.GapSector.PlanarScales.working,
      ``ExtendibilityPaper.SectionNine.GapSector.disk_example,
      ``ExtendibilityPaper.SectionNine.GapSector.exists_disk_example] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
