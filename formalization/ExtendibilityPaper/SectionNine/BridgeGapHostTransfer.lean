import ExtendibilityPaper.SectionNine.BridgeGapHostHairpin
import ExtendibilityPaper.SectionNine.BridgeInwardSectorTransfer

/-! The planar lobe bridge and the one-sided form of Theorem 9.11.

The planar bridge whose first filling is the lobe satisfies every
hypothesis of the one-sided theorem on a round source, with one tame
radius `Q` for all angles `δ`, except the exterior normal tube of the
fillings. The theorem asks for a tube radius `e` above eight data radii.
On this bridge every such `e` is at most `2 δ`. So the theorem applies
exactly to the data radii below `δ / 4`, and gives no conclusion at a
data radius chosen from `Q` alone.

Nothing is asserted here about the sectors at larger data radii. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold Real
namespace ExtendibilityPaper.SectionNine.GapHost
open ExtendibilityPaper.Geometry ExteriorGap BridgeFrame TameParameterSpace BridgeSpine Hairpin
  HairpinJoin HairpinSeedGeometry.Shoulder Geometry.MicroRecipe ImmersedConstraints GeometricCollar
universe w

variable (u v : Geometry.Ambient 2) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r)
  (small : r<1/2)
local notation "hg" => holeFunction_smooth u v r
private theorem outer_three' : (0:ℝ)<3 := by norm_num
local notation "hL" => outer_three'
local notation "hhole" => holeFunction_hole hu hv sep small hr
local notation "hreg" => holeFunction_regular sep small hr
local notation "X" => SmoothHoledBall.Source (holeFunction u v r) 0 (0:Geometry.Ambient 2) 3
local notation "j" => SmoothHoledBall.immersedRegion hg hL hhole hreg

include hu hv sep hr small in
/-- The one-sided theorem on the lobe bridge. The radius `Q` is fixed
first. For every angle `δ` the bridge and its fillings are tame at `Q`.
Any exterior tube radius `e` of the fillings is at most `2 δ`, and for
`8 data < e` the separate sector on the labeled half-collars is nonempty.
The last hypothesis forces `data < δ / 4`. -/
theorem hairpin_gap_host_transfer :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
    letI := SmoothHoledBall.source_isManifold hg hL hhole hreg
    letI := SmoothHoledBall.boundary_isManifold hg hL hhole hreg
    letI : CompactSpace X := isCompact_iff_compactSpace.mp (SmoothHoledBall.isCompact_source hg hL hhole)
    ∃ (Q : ℝ) (i₀ : Bool), 0<Q ∧ ∀ {δ : ℝ} (h₀ : 0<δ) (h₁ : δ≤1/4),
      ∃ (p : Point (j).boundary Q) (F : Bool → SmoothDiskEmbedding 2)
        (a : OuterFaceLabels j p u v r F),
        F i₀=lobe h₀ h₁ ∧ (∀ i, (F i).toImmersedRegion.IsTame Q) ∧
        ∀ {e data micro : ℝ} (_ : ∀ i, (F i).IsTameBoundary e) (hd : 0<data) (_ : 0 < micro)
          (_ : 8*data<e) (sq : data≤(MainScales.constants 2).macroscopic*(Q/8))
          (H : AmbientSpinSystem.{0,w} (Geometry.Ambient 2)) (g : GlobalState H.siteBasis)
          (_ : MicroExtendible H g micro data)
          (_ : micro ≤ (MainScales.constants 2).microscopic*data)
          (_ : micro ≤ data*(1/(294912*((2*depth 0 : ℕ):ℝ)^2)))
          (D : ℕ) (_ : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D),
          data<δ/4 ∧
            let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith only [p.positive] : Q/8≤Q)
              (MainScales.constants 2).macroscopic_pos.le)
            let hw := MainScales.constants_working_width_lt hd sr
            let ref := MainScales.constants_reference_le_data hd sr
            let ha : 0≤8*data := by positivity
            GlobalSeparateSectorNonempty (H:=H) g p ha hw hd ref (fun i => range (a.label i)) := by
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
  have := SmoothHoledBall.source_isManifold hg hL hhole hreg
  have := SmoothHoledBall.boundary_isManifold hg hL hhole hreg
  have : CompactSpace X := isCompact_iff_compactSpace.mp (SmoothHoledBall.isCompact_source hg hL hhole)
  obtain ⟨Q,i₀,base,hQ,-,host⟩ := exists_hairpin_gap_host u v hu hv sep hr small
  obtain ⟨ij,model⟩ := roundChart_spec hu hv sep small hr
  refine ⟨Q,i₀,hQ,fun {δ} h₀ h₁ => ?_⟩
  obtain ⟨p,F,-,first,tame,-,⟨a,-⟩,narrow⟩ := host h₀ h₁
  refine ⟨p,F,a,first,tame,fun {e data micro} ge hd hm he sq H g ext hsmall hstep D dim => ?_⟩
  refine ⟨by linarith [narrow e (ge i₀)],?_⟩
  exact (inward_charted_bridge_physical_nonempty (d:=0) p u v hu hv sep hr small j ij model F tame ge a
    le_rfl (fun _ _ _ _ => dist_nonneg) hd hm he sq H g ext hsmall hstep D dim).1

end ExtendibilityPaper.SectionNine.GapHost

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.GapHost.hairpin_gap_host_transfer] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
