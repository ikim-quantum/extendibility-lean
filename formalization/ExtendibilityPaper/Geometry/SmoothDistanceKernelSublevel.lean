import ExtendibilityPaper.Geometry.SmoothDistanceKernelIsotopy
import ExtendibilityPaper.Geometry.SmoothDistanceReferenceSublevel
import ExtendibilityPaper.Geometry.SmoothRoundIsotopyTransfer

/-! # Exact closed and open holes under the kernel-change isotopy

Actual whole-tube order and off-tube side agreement determine both entire
sublevels under the constructed physical diffeomorphism. Roundification
therefore transfers to the prescribed target kernel without changing it.
-/
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDistanceKernel
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume:Measure E)]
variable {S:Set E} (hS:IsCompact S) (hne:S.Nonempty) (R:ℝ)
  (hreach:∀z∈thickening R S,∃!p:E,p∈S ∧ dist z p=infDist z S)
  {w σ η:ℝ} (hw:0<w) (hwR:w≤R/8)
  (hσ:0<σ) (hσw:σ≤w/1024) (hη:0<η) (hησ:η≤σ/32)

include hS hreach hw hwR hσw hησ in
/-- The reference sublevel is the nonpositive side of its actual normal coordinate. -/
theorem reference_sublevel_ray_iff (x:{x:E|smoothDistance S η hη x=w})
    {t:ℝ} (ht:|t|<w/128) :
    (smoothDistance S η hη (x.val+t • SmoothLevel.normal (smoothDistance S η hη) x.val)≤w↔t≤0) ∧
    (smoothDistance S η hη (x.val+t • SmoothLevel.normal (smoothDistance S η hη) x.val)<w↔t<0) :=
  SmoothDistanceReference.reference_sublevel_ray_iff hS R hreach hw hwR
    (ρ:=w/16384) le_rfl hη (by linarith) x ht

/-- The actual final ambient map uses the strictly increasing scalar
reparametrization on every normal fiber. -/
theorem isotopy_one_offset (x:{x:E|smoothDistance S η hη x=w})
    {t:ℝ} (ht:|t|<w/128) :
    isotopy hS hne R hreach hw hwR hσ hσw hη hησ 1
      (x.val+t • SmoothLevel.normal (smoothDistance S η hη) x.val)=
    x.val+SmoothNormalReparametrization.reparametrize
      (half_pos (by positivity : 0<w/128))
      (height hS R hreach hw hwR hσ hσw hη hησ x).val t •
        SmoothLevel.normal (smoothDistance S η hη) x.val := by
  unfold isotopy
  rw [SmoothLevel.graphIsotopy_apply,SmoothLevel.graphMotion_apply_offset _ _ _ _ _ _ _ _ x t ht]
  simp only [Real.smoothTransition.one,one_mul]

/-- Both closed and strict sublevels are respected pointwise by the one
constructed physical diffeomorphism. -/
theorem isotopy_one_sublevel_iff (z:E) :
    (smoothDistance S σ hσ (isotopy hS hne R hreach hw hwR hσ hσw hη hησ 1 z)≤w ↔
      smoothDistance S η hη z≤w) ∧
    (smoothDistance S σ hσ (isotopy hS hne R hreach hw hwR hσ hσw hη hησ 1 z)<w ↔
      smoothDistance S η hη z<w) := by
  by_cases hz:z∈thickening (w/128) {x:E|smoothDistance S η hη x=w}
  · let e:=smoothDistanceNormalHomeomorph hS hne R hreach hw hwR η hη (by linarith)
    let p:=e.symm ⟨z,hz⟩
    have he:z=p.1.val+p.2.val • SmoothLevel.normal (smoothDistance S η hη) p.1.val :=
      (congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)).symm
    have ht:|p.2.val|<w/128:=abs_lt.mpr p.2.property
    let v:ℝ:=(height hS R hreach hw hwR hσ hσw hη hησ p.1).val
    have hv:|v|≤(w/128)/4:=by
      have hb:=abs_le.mpr (height hS R hreach hw hwR hσ hσw hη hησ p.1).property
      change |v|≤(w/128)/4
      linarith
    let hb:0<(w/128)/2:=by positivity
    have hv':|v|≤((w/128)/2)/2:=by linarith
    have ht':|SmoothNormalReparametrization.reparametrize hb v p.2.val|<w/128:=
      (SmoothNormalReparametrization.abs_reparametrize_lt_iff_of_support_le hb v hv'
        (by linarith : 5*((w/128)/2)/4≤w/128) _).mpr ht
    rw [he,isotopy_one_offset hS hne R hreach hw hwR hσ hσw hη hησ p.1 ht]
    have hs:=sublevel_ray_iff hS R hreach hw hwR hσ hσw hη hησ p.1 ht'
    have hg:=reference_sublevel_ray_iff hS R hreach hw hwR hσw hη hησ p.1 ht
    have hle:=SmoothNormalReparametrization.reparametrize_le_height_iff hb v hv' p.2.val
    have hlt:= (SmoothNormalReparametrization.strictMono_reparametrize hb v hv').lt_iff_lt
      (a:=p.2.val) (b:=0)
    simp only [SmoothNormalReparametrization.reparametrize_zero] at hlt
    exact ⟨hs.1.trans (hle.trans hg.1.symm),hs.2.trans (hlt.trans hg.2.symm)⟩
  · rw [isotopy_fixed hS hne R hreach hw hwR hσ hσw hη hησ 1
      (fun h=>hz (cthickening_subset_thickening' (by positivity : 0<w/128)
        (by linarith : 5*(w/128)/8<w/128) _ h))]
    exact sublevel_iff_outside_tube hS R hreach hw hwR hσ hσw hη hησ hz

/-- Exact image of the complete closed hole, with its original defining function. -/
theorem isotopy_one_image_sublevel :
    isotopy hS hne R hreach hw hwR hσ hσw hη hησ 1 ''
      {z:E|smoothDistance S η hη z≤w}={z:E|smoothDistance S σ hσ z≤w} := by
  let H:=isotopy hS hne R hreach hw hwR hσ hσw hη hησ 1
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (isotopy_one_sublevel_iff hS hne R hreach hw hwR hσ hσw hη hησ x).1.mpr hx
  · intro hz
    refine ⟨H.symm z,?_,H.apply_symm_apply z⟩
    apply (isotopy_one_sublevel_iff hS hne R hreach hw hwR hσ hσw hη hησ (H.symm z)).1.mp
    simpa only [mem_ofPred_eq,show isotopy hS hne R hreach hw hwR hσ hσw hη hησ 1=H from rfl,
      H.apply_symm_apply] using hz

/-- Exact image of the strict hole is proved by the same physical map. -/
theorem isotopy_one_image_strictSublevel :
    isotopy hS hne R hreach hw hwR hσ hσw hη hησ 1 ''
      {z:E|smoothDistance S η hη z<w}={z:E|smoothDistance S σ hσ z<w} := by
  let H:=isotopy hS hne R hreach hw hwR hσ hσw hη hησ 1
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (isotopy_one_sublevel_iff hS hne R hreach hw hwR hσ hσw hη hησ x).2.mpr hx
  · intro hz
    refine ⟨H.symm z,?_,H.apply_symm_apply z⟩
    apply (isotopy_one_sublevel_iff hS hne R hreach hw hwR hσ hσw hη hησ (H.symm z)).2.mp
    simpa only [mem_ofPred_eq,show isotopy hS hne R hreach hw hwR hσ hσw hη hησ 1=H from rfl,
      H.apply_symm_apply] using hz

include hS hne hreach hw hwR hσw hησ in
/-- Exact roundification transfers from the small reference kernel to the
unchanged prescribed target kernel, through a constructed smooth isotopy. -/
theorem roundifiable {c:E}
    (href:SmoothRoundIsotopy.Roundifiable {z:E|smoothDistance S η hη z≤w}
      {z:E|smoothDistance S η hη z<w} c) :
    SmoothRoundIsotopy.Roundifiable {z:E|smoothDistance S σ hσ z≤w}
      {z:E|smoothDistance S σ hσ z<w} c :=
  SmoothRoundIsotopy.of_image href (isotopy hS hne R hreach hw hwR hσ hσw hη hησ)
    (contDiff_isotopy hS hne R hreach hw hwR hσ hσw hη hησ)
    (isotopy_zero hS hne R hreach hw hwR hσ hσw hη hησ)
    (hS.cthickening (r:=2*w))
    (fun u _z hz=>isotopy_fixed_outside_patch hS hne R hreach hw hwR hσ hσw hη hησ u hz)
    (isotopy_one_image_sublevel hS hne R hreach hw hwR hσ hσw hη hησ)
    (isotopy_one_image_strictSublevel hS hne R hreach hw hwR hσ hσw hη hησ)

end ExtendibilityPaper.Geometry.SmoothDistanceKernel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.reference_sublevel_ray_iff,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.isotopy_one_offset,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.isotopy_one_sublevel_iff,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.isotopy_one_image_sublevel,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.isotopy_one_image_strictSublevel,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.roundifiable] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
