import ExtendibilityPaper.Geometry.TameReferenceReparametrization
import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallFixedSource
import ExtendibilityPaper.Geometry.SmoothHoledBallRelativeReference

/-! Pullback of an actual moving holed-ball relative reference to the original
source, retaining its entire closed collar and the literal outer-boundary labels. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall
open SmoothDiffeomorphTransportedLevel TameRelative
variable {d : ℕ} [NeZero d] {P : Type*}
variable (H : P→Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
    (g : Ambient d→ℝ) (hg : ContDiff ℝ ∞ g)
    {w L : ℝ} {c : Ambient d} (hL : 0<L)
    (hhole : {z | g z≤w} ⊆ ball c L)
    (hreg : ∀z, g z=w → 0<‖fderiv ℝ g z‖)
    {K : Set P} (hfix : ∀t∈K, ∀z, z∉ball c L → H t z=z)
    (t : P) (ht : t∈K)

theorem sourceReparametrization_preimage_outerBoundary :
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  (sourceReparametrization H g hg hL hhole hreg hfix t ht).boundary ⁻¹'
      SmoothHoledBall.outerBoundary (function H g t) w c L =
    SmoothHoledBall.outerBoundary g w c L := by
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  ext n
  change dist (H t n.val) c=L ↔ dist n.val c=L
  constructor
  · intro hn
    have hh : H t (H t n.val)=H t n.val :=
      hfix t ht _ (fun hz => (ne_of_lt hz) hn)
    have he : H t n.val=n.val := (H t).injective hh
    simpa only [he] using hn
  · intro hn
    rw [hfix t ht _ (fun hz => (ne_of_lt hz) hn)]
    exact hn

/-- A genuine reference on the moving source gives a genuine reference on
the original source at the same prescribed radius. Its full physical collar
image is unchanged, including the endpoint depth. -/
theorem exists_reference_on_original {Q : ℝ} :
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  ∀ ref : Reference
      (SmoothHoledBall.immersedRegion (contDiff_function H g hg t) hL
        (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)).boundary Q
      (SmoothHoledBall.outerBoundary (function H g t) w c L),
    ref.base.f=SmoothHoledBall.immersedRegion (contDiff_function H g hg t) hL
      (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t) →
    ∃ ref' : Reference
        (SmoothHoledBall.immersedRegion hg hL hhole (fun z => hreg z.val z.property)).boundary Q
        (SmoothHoledBall.outerBoundary g w c L),
      ref'.base.f=familyImmersion H g hg hL hhole hreg t ∧
      ref'.base.f.map '' ref'.collar.region=ref.base.f.map '' ref.collar.region := by
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  intro ref href
  let e := sourceReparametrization H g hg hL hhole hreg hfix t ht
  have hfixed := sourceReparametrization_preimage_outerBoundary H g hg hL hhole hreg hfix t ht
  have hpull : ∃ ref' : Reference
      (SmoothHoledBall.immersedRegion hg hL hhole (fun z => hreg z.val z.property)).boundary Q
      (e.boundary ⁻¹' SmoothHoledBall.outerBoundary (function H g t) w c L),
      ref'.base.f=familyImmersion H g hg hL hhole hreg t ∧
      ref'.base.f.map '' ref'.collar.region=ref.base.f.map '' ref.collar.region := by
    refine ⟨e.reference ref,?_,?_⟩
    · change e.immersedRegion ref.base.f=_
      rw [href]
      exact sourceReparametrization_immersedRegion H g hg hL hhole hreg hfix t ht
    · rw [e.reference_collar_region,Set.image_image]
      apply congrArg (fun F => F '' ref.collar.region)
      funext x
      change ref.base.f.map (e.source (e.source.symm x))=ref.base.f.map x
      rw [e.source.apply_symm_apply]
  have hfixed' : e.boundary ⁻¹' SmoothHoledBall.outerBoundary (function H g t) w c L=
      SmoothHoledBall.outerBoundary g w c L := hfixed
  rw [←hfixed']
  exact hpull

include hfix ht in
/-- Instantiate the literal moving-level reference at a prescribed radius,
then transport it to the original source with its exact closed outer shell. -/
theorem exists_reference_at_radius {Q : ℝ} (hQ : 0<Q) (hQL : Q<L)
    (hdepth : {z | function H g t z=w} ⊆ closedBall c (L-2*Q))
    (htube : InjOn (NormalTube.normalMap Subtype.val
      (fun z : {z:Ambient d // function H g t z=w} => SmoothLevel.normal (function H g t) z.val))
      (univ ×ˢ Ioo (-Q) Q))
    (hshape : ∀z, function H g t z=w → Q*‖fderiv ℝ (SmoothLevel.normal (function H g t)) z‖≤1) :
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  ∃ref : Reference
      (SmoothHoledBall.immersedRegion hg hL hhole (fun z => hreg z.val z.property)).boundary Q
      (SmoothHoledBall.outerBoundary g w c L),
    ref.base.f=familyImmersion H g hg hL hhole hreg t ∧
    ref.base.f.map '' ref.collar.region={z : Ambient d | L-Q≤dist z c ∧ dist z c≤L} := by
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole (fun z => hreg z.val z.property)
  letI := SmoothHoledBall.sourceChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  letI := SmoothHoledBall.boundaryChartedSpace (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
  have hs : ∀z : Ambient d, function H g t z=w → ∀v : Ambient d,
      fderiv ℝ (function H g t) z v=0 →
      Q*‖fderiv ℝ (SmoothLevel.normal (function H g t)) z v‖≤‖v‖ := by
    intro z hz v _hv
    calc
      Q*‖fderiv ℝ (SmoothLevel.normal (function H g t)) z v‖ ≤
          Q*(‖fderiv ℝ (SmoothLevel.normal (function H g t)) z‖*‖v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hQ.le
      _ ≤ ‖v‖ := by
        rw [←mul_assoc]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hshape z hz) (norm_nonneg v)
  let ref := SmoothHoledBall.relativeReference (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
    hQ hQL hdepth htube hs
  obtain ⟨ref',hbase,himage⟩ := exists_reference_on_original H g hg hL hhole hreg hfix t ht ref rfl
  refine ⟨ref',hbase,himage.trans ?_⟩
  exact SmoothHoledBall.relativeReference_region_image (contDiff_function H g hg t) hL
    (hole_subset_ball H g hhole hfix t ht) (level_regular H g hg hreg t)
    hQ hQL hdepth htube hs

end ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.sourceReparametrization_preimage_outerBoundary,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.exists_reference_on_original,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.exists_reference_at_radius] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
