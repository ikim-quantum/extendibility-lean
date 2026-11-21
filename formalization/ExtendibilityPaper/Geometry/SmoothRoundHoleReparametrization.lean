import ExtendibilityPaper.Geometry.RoundHoledBallReparametrization
import ExtendibilityPaper.Geometry.SmoothLevelRoundSublevel
import ExtendibilityPaper.Geometry.RoundAnnulusSelectedRegions

/-! A regular defining function with a literal round hole has the genuine
native round-annulus smooth source and boundary parameters. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothRoundHoleReparametrization
variable {d : ℕ} [NeZero d] {g : Ambient d→ℝ} {a ρ L : ℝ} {c : Ambient d}
variable (hg : ContDiff ℝ ∞ g) (hρ : 0<ρ) (hρL : ρ<L)
  (hreg : ∀z, g z=a → 0<‖fderiv ℝ g z‖)
  (hball : {z | g z≤a}=closedBall c ρ)

include hg hρ hreg hball in
omit [NeZero d] in
theorem strict_sublevel_eq : {z | g z<a}=ball c ρ := by
  rw [←SmoothLevel.interior_closedSublevel hg.continuous
    (fun z hz => norm_pos_iff.mp (hreg z hz)),hball,interior_closedBall _ hρ.ne']

include hρL hball in
omit [NeZero d] in
theorem hole_subset_ball : {z | g z≤a}⊆ball c L := by
  rw [hball]
  exact closedBall_subset_ball hρL

include hg hρ hρL hreg hball in
omit [NeZero d] in
theorem source_eq_round_source :
    {z | SmoothHoledBall.definingFunction g a c L z≤0}=
      {z | SmoothHoledBall.definingFunction (RoundHoledBallReparametrization.holeFunction c) (ρ^2) c L z≤0} := by
  rw [SmoothHoledBall.sublevel_eq (hρ.trans hρL) (hole_subset_ball hρL hball),
    strict_sublevel_eq hg hρ hreg hball,
    RoundHoledBallReparametrization.sublevel_eq_shell c hρ hρL]
  ext z
  change (dist z c≤L ∧ ¬dist z c<ρ) ↔ L-(L-ρ)≤dist z c ∧ dist z c≤L
  simp only [not_lt,sub_sub_cancel,and_comm]

include hg hρ hρL hreg hball in
theorem level_eq_round_level :
    {z | SmoothHoledBall.definingFunction g a c L z=0}=
      {z | SmoothHoledBall.definingFunction (RoundHoledBallReparametrization.holeFunction c) (ρ^2) c L z=0} := by
  rw [←SmoothLevel.frontier_closedSublevel
    (SmoothHoledBall.contDiff_definingFunction hg a c L).continuous
    (fun z hz => norm_pos_iff.mp (SmoothHoledBall.norm_fderiv_pos_zero hg (hρ.trans hρL)
      (hole_subset_ball hρL hball) (fun z => hreg z.1 z.2) ⟨z,hz⟩)),
    source_eq_round_source hg hρ hρL hreg hball,
    SmoothLevel.frontier_closedSublevel
      (SmoothHoledBall.contDiff_definingFunction (RoundHoledBallReparametrization.contDiff_holeFunction c) (ρ^2) c L).continuous
      (fun z hz => norm_pos_iff.mp (SmoothHoledBall.norm_fderiv_pos_zero
        (RoundHoledBallReparametrization.contDiff_holeFunction c) (hρ.trans hρL)
        (RoundHoledBallReparametrization.hole_subset_ball c hρ hρL)
        (RoundHoledBallReparametrization.hole_regular c hρ) ⟨z,hz⟩))]

local notation "hL" => hρ.trans hρL
local notation "hhole" => hole_subset_ball hρL hball

def boundaryReparametrization :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z : {z:Ambient d | g z=a} => hreg z.val z.property)
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z : {z:Ambient d | g z=a} => hreg z.val z.property)
    SmoothBoundaryReparametrization (RoundAnnulus.boundary d)
      (SmoothHoledBall.immersedRegion hg hL hhole (fun z : {z:Ambient d | g z=a} => hreg z.val z.property)).boundary := by
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z : {z:Ambient d | g z=a} => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z : {z:Ambient d | g z=a} => hreg z.val z.property)
  letI := SmoothHoledBall.sourceChartedSpace (RoundHoledBallReparametrization.contDiff_holeFunction c) hL (RoundHoledBallReparametrization.hole_subset_ball c hρ hρL) (RoundHoledBallReparametrization.hole_regular c hρ)
  letI := SmoothHoledBall.boundaryChartedSpace (RoundHoledBallReparametrization.contDiff_holeFunction c) hL (RoundHoledBallReparametrization.hole_subset_ball c hρ hρL) (RoundHoledBallReparametrization.hole_regular c hρ)
  let e₀ := RoundHoledBallReparametrization.boundaryReparametrization c hρ hρL
  let e₁ := SmoothSublevelAmbientDiffeomorph.boundaryReparametrization
    (Diffeomorph.refl (𝓡 d) (Ambient d) ∞)
    (SmoothHoledBall.contDiff_definingFunction (RoundHoledBallReparametrization.contDiff_holeFunction c) (ρ^2) c L)
    (SmoothHoledBall.norm_fderiv_pos_zero (RoundHoledBallReparametrization.contDiff_holeFunction c) hL
      (RoundHoledBallReparametrization.hole_subset_ball c hρ hρL) (RoundHoledBallReparametrization.hole_regular c hρ))
    (SmoothHoledBall.contDiff_definingFunction hg a c L)
    (SmoothHoledBall.norm_fderiv_pos_zero hg hL hhole (fun z : {z:Ambient d | g z=a} => hreg z.val z.property))
    (by simpa using (source_eq_round_source hg hρ hρL hreg hball).symm)
    (by simpa using (level_eq_round_level hg hρ hρL hreg hball).symm)
  exact {
    source := e₀.source.trans e₁.source
    boundary := e₀.boundary.trans e₁.boundary
    commute := fun n => (congrArg e₁.source (e₀.commute n)).trans (e₁.commute (e₀.boundary n)) }

@[simp] theorem source_val (x : RoundAnnulus.Source d) :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z : {z:Ambient d | g z=a} => hreg z.val z.property)
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z : {z:Ambient d | g z=a} => hreg z.val z.property)
    ((boundaryReparametrization hg hρ hρL hreg hball).source x).val=
      RoundAnnulus.physicalMap d c L (L-ρ) x := by
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z : {z:Ambient d | g z=a} => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z : {z:Ambient d | g z=a} => hreg z.val z.property)
  rfl

@[simp] theorem boundary_val (n : RoundAnnulus.Boundary d) :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z : {z:Ambient d | g z=a} => hreg z.val z.property)
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z : {z:Ambient d | g z=a} => hreg z.val z.property)
    ((boundaryReparametrization hg hρ hρL hreg hball).boundary n).val=
      RoundAnnulus.radialBoundaryMap d c L (L-ρ) n := by
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z : {z:Ambient d | g z=a} => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z : {z:Ambient d | g z=a} => hreg z.val z.property)
  rfl

theorem outer_preimage :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z : {z:Ambient d | g z=a} => hreg z.val z.property)
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z : {z:Ambient d | g z=a} => hreg z.val z.property)
    (boundaryReparametrization hg hρ hρL hreg hball).boundary ⁻¹'
      SmoothHoledBall.outerBoundary g a c L=RoundAnnulus.fixedOuter d := by
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z : {z:Ambient d | g z=a} => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z : {z:Ambient d | g z=a} => hreg z.val z.property)
  change (RoundHoledBallReparametrization.boundaryDiffeomorph c hρ hρL) ⁻¹'
    SmoothHoledBall.outerBoundary (RoundHoledBallReparametrization.holeFunction c) (ρ^2) c L=_
  exact RoundHoledBallReparametrization.boundaryDiffeomorph_outer_preimage c hρ hρL

end ExtendibilityPaper.Geometry.SmoothRoundHoleReparametrization
open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothRoundHoleReparametrization.strict_sublevel_eq,
    ``ExtendibilityPaper.Geometry.SmoothRoundHoleReparametrization.hole_subset_ball,
    ``ExtendibilityPaper.Geometry.SmoothRoundHoleReparametrization.source_eq_round_source,
    ``ExtendibilityPaper.Geometry.SmoothRoundHoleReparametrization.level_eq_round_level,
    ``ExtendibilityPaper.Geometry.SmoothRoundHoleReparametrization.boundaryReparametrization,
    ``ExtendibilityPaper.Geometry.SmoothRoundHoleReparametrization.source_val,
    ``ExtendibilityPaper.Geometry.SmoothRoundHoleReparametrization.boundary_val,
    ``ExtendibilityPaper.Geometry.SmoothRoundHoleReparametrization.outer_preimage] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
