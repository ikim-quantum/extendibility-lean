import ExtendibilityPaper.Geometry.SmoothRoundHoleReparametrization
import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallReference
import ExtendibilityPaper.Geometry.TamePointMapExt
import ExtendibilityPaper.Geometry.RoundAnnulusTame

/-! Native round-annulus coordinates for an actual ambiently transported round hole. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothRoundTerminalReparametrization
open SmoothDiffeomorphTransportedLevel SmoothDiffeomorphMovingHoledBall
variable {d : ℕ} [NeZero d] {P : Type*}
variable (H : P → Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
variable (g : Ambient d→ℝ) (hg : ContDiff ℝ ∞ g)
variable {a L ρ : ℝ} {c : Ambient d} (hL : 0<L)
variable (hhole : {z | g z≤a}⊆ball c L)
variable (hreg : ∀z, g z=a → 0<‖fderiv ℝ g z‖)
variable {K : Set P} (hfix : ∀t∈K, ∀z, z∉ball c L → H t z=z)
variable (t : P) (ht : t∈K) (hρ : 0<ρ) (hρL : ρ<L)
variable (hround : H t '' {z | g z≤a}=closedBall c ρ)

def boundaryReparametrization :
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  SmoothBoundaryReparametrization (RoundAnnulus.boundary d) (SmoothHoledBall.immersedRegion hg hL hhole (fun z => hreg z.val z.property)).boundary := by
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  let e := sourceReparametrization H g hg hL hhole hreg hfix t ht
  let r := SmoothRoundHoleReparametrization.boundaryReparametrization
    (contDiff_function H g hg t) hρ hρL
    (fun z hz => level_regular H g hg hreg t ⟨z,hz⟩)
    ((sublevel_eq_image H g t a).trans hround)
  exact {
    source := r.source.trans e.source.symm
    boundary := r.boundary.trans e.boundary.symm
    commute := fun n => by
      apply e.source.injective
      change e.source (e.source.symm (r.source ((RoundAnnulus.boundary d).inclusion n))) =
        e.source ((SmoothHoledBall.immersedRegion hg hL hhole (fun z => hreg z.val z.property)).boundary.inclusion
          (e.boundary.symm (r.boundary n)))
      rw [Diffeomorph.apply_symm_apply, e.commute, Diffeomorph.apply_symm_apply]
      exact r.commute n }

@[simp] theorem source_physical (x : RoundAnnulus.Source d) :
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  H t ((boundaryReparametrization H g hg hL hhole hreg hfix t ht hρ hρL hround).source x).val =
    RoundAnnulus.physicalMap d c L (L-ρ) x := by
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  exact (H t).apply_symm_apply _

@[simp] theorem boundary_physical (x : RoundAnnulus.Boundary d) :
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  H t ((boundaryReparametrization H g hg hL hhole hreg hfix t ht hρ hρL hround).boundary x).val =
    RoundAnnulus.radialBoundaryMap d c L (L-ρ) x := by
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  exact (H t).apply_symm_apply _

theorem outer_preimage :
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  (boundaryReparametrization H g hg hL hhole hreg hfix t ht hρ hρL hround).boundary ⁻¹'
    SmoothHoledBall.outerBoundary g a c L = RoundAnnulus.fixedOuter d := by
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  let e := sourceReparametrization H g hg hL hhole hreg hfix t ht
  let r := SmoothRoundHoleReparametrization.boundaryReparametrization
    (contDiff_function H g hg t) hρ hρL
    (fun z hz => level_regular H g hg hreg t ⟨z,hz⟩)
    ((sublevel_eq_image H g t a).trans hround)
  ext n
  change e.boundary.symm (r.boundary n) ∈ SmoothHoledBall.outerBoundary g a c L ↔ _
  rw [←sourceReparametrization_preimage_outerBoundary H g hg hL hhole hreg hfix t ht]
  change e.boundary (e.boundary.symm (r.boundary n)) ∈ SmoothHoledBall.outerBoundary (function H g t) a c L ↔ n ∈ RoundAnnulus.fixedOuter d
  rw [Diffeomorph.apply_symm_apply]
  exact Set.ext_iff.mp (SmoothRoundHoleReparametrization.outer_preimage
    (contDiff_function H g hg t) hρ hρL
    (fun z hz => level_regular H g hg hreg t ⟨z,hz⟩)
    ((sublevel_eq_image H g t a).trans hround)) n

theorem boundary_outer_val (x : RoundAnnulus.Boundary d) (hx : x∈RoundAnnulus.fixedOuter d) :
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  ((boundaryReparametrization H g hg hL hhole hreg hfix t ht hρ hρL hround).boundary x).val =
    RoundAnnulus.radialBoundaryMap d c L (L-ρ) x := by
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  have ho := Set.ext_iff.mp (outer_preimage H g hg hL hhole hreg hfix t ht hρ hρL hround) x
  have hd : dist ((boundaryReparametrization H g hg hL hhole hreg hfix t ht hρ hρL hround).boundary x).val c = L := ho.mpr hx
  have hf := hfix t ht _ (fun hz => (ne_of_lt hz) hd)
  exact hf.symm.trans (boundary_physical H g hg hL hhole hreg hfix t ht hρ hρL hround x)

theorem point_eq {Q : ℝ} (hQ : 0<Q) (hQw : Q≤(L-ρ)/2) (hQρ : Q≤ρ) :
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  ∀ p : TameParameterSpace.Point (SmoothHoledBall.immersedRegion hg hL hhole (fun z => hreg z.val z.property)).boundary Q,
    (∀x, p.f.map x=H t x.val) →
    (boundaryReparametrization H g hg hL hhole hreg hfix t ht hρ hρL hround).point p =
      RoundAnnulus.point d c L (L-ρ) Q (sub_pos.mpr hρL) (by linarith) hQ hQw (by simpa using hQρ) := by
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  intro p hp
  apply TameParameterSpace.Point.eq_of_map_eq
  intro x
  change p.f.map ((boundaryReparametrization H g hg hL hhole hreg hfix t ht hρ hρL hround).source x) = _
  rw [hp]
  exact source_physical H g hg hL hhole hreg hfix t ht hρ hρL hround x

end ExtendibilityPaper.Geometry.SmoothRoundTerminalReparametrization
open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothRoundTerminalReparametrization.boundaryReparametrization,
    ``ExtendibilityPaper.Geometry.SmoothRoundTerminalReparametrization.source_physical,
    ``ExtendibilityPaper.Geometry.SmoothRoundTerminalReparametrization.boundary_physical,
    ``ExtendibilityPaper.Geometry.SmoothRoundTerminalReparametrization.outer_preimage,
    ``ExtendibilityPaper.Geometry.SmoothRoundTerminalReparametrization.boundary_outer_val,
    ``ExtendibilityPaper.Geometry.SmoothRoundTerminalReparametrization.point_eq] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
