import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallTameness
import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallImages
import ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph
import ExtendibilityPaper.Geometry.ImmersedRegionAmbientDiffeomorph
import ExtendibilityPaper.Geometry.TamePointReparametrization

/-! # Common tameness on one original holed-ball source

The actual ambient family is postcomposed with the original inclusion. The
genuine moving-domain collars are pulled back along the proved smooth source
and boundary diffeomorphisms. Thus every family member has exactly the same
original source and boundary, without assuming tameness of the family.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization

variable {d : ℕ} [NeZero d]
variable {M M' N N' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (EuclideanHalfSpace d) M']
  [ChartedSpace (Ambient (d-1)) N] [ChartedSpace (Ambient (d-1)) N']
variable {b' : SmoothBoundary d M' N'} {b : SmoothBoundary d M N}

/-- Actual source reparametrization preserves the entire tame-radius statement. -/
theorem isTame_immersedRegion (e : SmoothBoundaryReparametrization b' b)
    (f : ImmersedRegion d M N) (hf : f.boundary=b) {r : ℝ} (h : f.IsTame r) :
    (e.immersedRegion f).IsTame r := by
  rcases h with ⟨hr,n,hcurv,⟨u⟩⟩
  exact ⟨hr,e.unitNormal f hf n,e.curvatureBound f hf n hcurv,
    ⟨e.innerNormalCollar f hf n r u⟩⟩

end ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization

namespace ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall
open SmoothDiffeomorphTransportedLevel
variable {d : ℕ} [NeZero d] {P : Type*}
variable (H : P → Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
variable (g : Ambient d→ℝ) (hg : ContDiff ℝ ∞ g)
variable {w L : ℝ} {c : Ambient d} (hL : 0<L)
variable (hhole : {z | g z≤w} ⊆ ball c L)
variable (hreg : ∀z, g z=w → 0<‖fderiv ℝ g z‖)

/-- The raw physical family on one original source; no moving-domain choice
or parameter-dependent source atlas is part of this definition. -/
def familyImmersion (t : P) :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
    ImmersedRegion d (SmoothHoledBall.Source g w c L) (SmoothHoledBall.Boundary g w c L) := by
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  exact (SmoothHoledBall.immersedRegion hg hL hhole
    (fun z => hreg z.val z.property)).postcompose (H t)

@[simp] theorem familyImmersion_map (t : P) (x : SmoothHoledBall.Source g w c L) :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
    (familyImmersion H g hg hL hhole hreg t).map x=H t x.val := rfl

@[simp] theorem familyImmersion_boundary (t : P) :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
    (familyImmersion H g hg hL hhole hreg t).boundary =
      (SmoothHoledBall.immersedRegion hg hL hhole (fun z => hreg z.val z.property)).boundary := rfl

variable {K : Set P} (hfix : ∀t∈K, ∀z, z∉ball c L → H t z=z)

/-- The original-to-moving source and boundary maps are the actual ambient
motion restricted to the literal sublevel and zero level. -/
def sourceReparametrization (t : P) (ht : t∈K) :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
    letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
      (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
    letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
      (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
    SmoothBoundaryReparametrization
      (SmoothHoledBall.immersedRegion hg hL hhole (fun z => hreg z.val z.property)).boundary
      (SmoothHoledBall.immersedRegion (contDiff_function H g hg t) hL
        (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)).boundary := by
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  exact SmoothSublevelAmbientDiffeomorph.boundaryReparametrization (H t)
    (SmoothHoledBall.contDiff_definingFunction hg w c L)
    (SmoothHoledBall.norm_fderiv_pos_zero hg hL hhole (fun z => hreg z.val z.property))
    (SmoothHoledBall.contDiff_definingFunction (contDiff_function H g hg t) w c L)
    (SmoothHoledBall.norm_fderiv_pos_zero (contDiff_function H g hg t) hL
      (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t))
    (SmoothDiffeomorphMovingHoledBallImages.image_sublevel H t c L (hfix t ht) g w hL hhole)
    (SmoothDiffeomorphMovingHoledBallImages.image_zero_level H t c L (hfix t ht) g w hL)

/-- Pulling back the actual moving inclusion gives exactly the raw ambient
postcomposition on the original source, including its boundary structure. -/
theorem sourceReparametrization_immersedRegion (t : P) (ht : t∈K) :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
    letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
      (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
    letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
      (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
    (sourceReparametrization H g hg hL hhole hreg hfix t ht).immersedRegion
      (SmoothHoledBall.immersedRegion (contDiff_function H g hg t) hL
        (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)) =
      familyImmersion H g hg hL hhole hreg t := by
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  let := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  let := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  rfl

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable (hH : ContDiff ℝ ∞ (fun p : P×Ambient d => H p.1 p.2)) (hK : IsCompact K)

include hH hK hfix in
/-- Common tameness is derived on one original source for the actual physical
family, with no supplied family normal, collar, or tameness certificate. -/
theorem exists_uniform_fixedSource_tame_radius :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
    ∃r : ℝ, 0<r ∧ r≤L ∧ ∀t∈K, (familyImmersion H g hg hL hhole hreg t).IsTame r := by
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  obtain ⟨r,hr,hrL,htame⟩ := exists_uniform_tame_radius H g hH hg hK hL hhole hreg hfix
  refine ⟨r,hr,hrL,?_⟩
  intro t ht
  let := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  let := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  have hpull := (sourceReparametrization H g hg hL hhole hreg hfix t ht).isTame_immersedRegion
    (SmoothHoledBall.immersedRegion (contDiff_function H g hg t) hL
      (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)) rfl (htame t ht)
  rw [sourceReparametrization_immersedRegion H g hg hL hhole hreg hfix t ht] at hpull
  exact hpull

end ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.isTame_immersedRegion,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.familyImmersion_map,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.familyImmersion_boundary,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.sourceReparametrization,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.sourceReparametrization_immersedRegion,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.exists_uniform_fixedSource_tame_radius] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
