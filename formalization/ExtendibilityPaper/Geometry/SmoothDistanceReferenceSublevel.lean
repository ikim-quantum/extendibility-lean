import ExtendibilityPaper.Geometry.SmoothDistanceReferenceCoverage
import ExtendibilityPaper.Geometry.SmoothDistanceReferenceIsotopy

/-! # Exact sides of the smooth-reference graph

Coverage and the actual positive crossing determine the entire sublevel,
including points outside the supported normal tube.
-/
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDistanceReference

private theorem sides_of_unique_level {q:ℝ→ℝ} {a b l u v w:ℝ}
    (hq:Continuous q) (hl:l∈Ioo a b) (hu:u∈Ioo a b)
    (hlv:l<v) (hvu:v<u) (hql:q l<w) (hqu:w<q u) (hqv:q v=w)
    (hunique:∀t∈Ioo a b,q t=w→t=v) {t:ℝ} (ht:t∈Ioo a b) :
    (q t≤w↔t≤v) ∧ (q t<w↔t<v) := by
  have hleft : t<v→q t<w := by
    intro htv
    by_contra hn
    have hwt : w≤q t := le_of_not_gt hn
    by_cases hlt:l≤t
    · obtain ⟨z,hz,hez⟩ := intermediate_value_Icc hlt hq.continuousOn ⟨hql.le,hwt⟩
      have he := hunique z ⟨hl.1.trans_le hz.1,hz.2.trans_lt ht.2⟩ hez
      linarith [hz.2]
    · obtain ⟨z,hz,hez⟩ := intermediate_value_Icc' (le_of_not_ge hlt) hq.continuousOn ⟨hql.le,hwt⟩
      have he := hunique z ⟨ht.1.trans_le hz.1,hz.2.trans_lt hl.2⟩ hez
      linarith [hz.2]
  have hright : v<t→w<q t := by
    intro hvt
    by_contra hn
    have htw : q t≤w := le_of_not_gt hn
    by_cases htu:t≤u
    · obtain ⟨z,hz,hez⟩ := intermediate_value_Icc htu hq.continuousOn ⟨htw,hqu.le⟩
      have he := hunique z ⟨ht.1.trans_le hz.1,hz.2.trans_lt hu.2⟩ hez
      linarith [hz.1]
    · obtain ⟨z,hz,hez⟩ := intermediate_value_Icc' (le_of_not_ge htu) hq.continuousOn ⟨htw,hqu.le⟩
      have he := hunique z ⟨hu.1.trans_le hz.1,hz.2.trans_lt ht.2⟩ hez
      linarith [hz.1]
  constructor
  · constructor
    · intro h; exact le_of_not_gt (fun hn=>(not_lt_of_ge h) (hright hn))
    · intro h
      rcases h.eq_or_lt with he|hh
      · simp only [he,hqv,le_refl]
      · exact (hleft hh).le
  · constructor
    · intro h
      rcases lt_trichotomy t v with hh|he|hh
      · exact hh
      · rw [he,hqv] at h; exact (lt_irrefl _ h).elim
      · exact (not_lt_of_ge (hright hh).le h).elim
    · exact hleft

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume:Measure E)]
variable {S:Set E} (hS:IsCompact S) (hne:S.Nonempty) (R:ℝ)
  (hreach:∀z∈thickening R S,∃!p:E,p∈S ∧ dist z p=infDist z S)
  {w ρ η:ℝ} (hw:0<w) (hwR:w≤R/8)
  (hρ:0<ρ) (hρsmall:ρ≤w/16384) (hη:0<η) (hηρ:η≤ρ)
  {f:E→ℝ} (hf:ContDiff ℝ ∞ f)
  (hvalue:∀z,|f z-infDist z S|≤11*ρ)
  (hder:∀z,f z=w→‖fderiv ℝ f z-fderiv ℝ (smoothDistance S ρ hρ) z‖≤(5/16:ℝ))

include hS hreach hw hwR hρ hρsmall hηρ hvalue in
/-- Any sign disagreement forces the raw distance into the covered narrow band. -/
theorem sublevel_iff_outside_tube {z:E}
    (hz:z∉thickening (w/128) {x:E|smoothDistance S η hη x=w}) :
    (f z≤w↔smoothDistance S η hη z≤w) ∧
    (f z<w↔smoothDistance S η hη z<w) := by
  have hv := abs_le.mp (hvalue z)
  have he := abs_le.mp (smoothDistance_error_le S η hη z)
  have hnot : ¬|infDist z S-w|≤11*ρ := fun h=>hz
    (mem_reference_tube hS R hreach hw hwR hρ (by linarith) hη hηρ h)
  constructor <;> constructor <;> intro h <;> by_contra hn
  all_goals apply hnot; apply abs_le.mpr; constructor <;> push Not at hn <;> linarith

include hne in
/-- Uniqueness extends from the short crossing interval to the full genuine
normal tube, because every corrected-level point has small normal height. -/
theorem height_unique_in_tube (x:{x:E|smoothDistance S η hη x=w}) {t:ℝ}
    (ht:|t|<w/128)
    (he:f (x.val+t • SmoothLevel.normal (smoothDistance S η hη) x.val)=w) :
    (height hS R hreach hw hwR hρ (by linarith) hη hηρ hf hvalue hder x).val=t := by
  let z:=x.val+t • SmoothLevel.normal (smoothDistance S η hη) x.val
  have hz : |infDist z S-w|≤11*ρ := by
    have hev : f z=w := he
    simpa only [hev,abs_sub_comm] using hvalue z
  obtain ⟨y,v,hv,hzv⟩ := exists_reference_normal_coordinates hS R hreach hw hwR hρ
    (by linarith) hη hηρ hne hz
  have heq : (x,t)=(y,v) := smoothDistanceLevel_normalMap_injOn hS R hreach hw hwR η hη
    (by linarith) ⟨mem_univ _,abs_lt.mp ht⟩ ⟨mem_univ _,abs_lt.mp (by linarith : |v|<w/128)⟩ hzv
  have htv : t=v := congrArg Prod.snd heq
  exact height_unique hS R hreach hw hwR hρ (by linarith) hη hηρ hf hvalue hder x
    (abs_le.mp (by rw [htv]; linarith : |t|≤32*ρ)) he

include hne in
/-- Closed and strict corrected sublevel membership are the literal order
of the normal coordinate relative to the constructed graph height. -/
theorem sublevel_ray_iff (x:{x:E|smoothDistance S η hη x=w}) {t:ℝ} (ht:|t|<w/128) :
    (f (x.val+t • SmoothLevel.normal (smoothDistance S η hη) x.val)≤w ↔
      t≤(height hS R hreach hw hwR hρ (by linarith) hη hηρ hf hvalue hder x).val) ∧
    (f (x.val+t • SmoothLevel.normal (smoothDistance S η hη) x.val)<w ↔
      t<(height hS R hreach hw hwR hρ (by linarith) hη hηρ hf hvalue hder x).val) := by
  have hends := endpoint_signs hS R hreach hw hwR hρ (by linarith) hη hηρ hvalue x.property
  have hheight := height_mem_Ioo hS R hreach hw hwR hρ (by linarith) hη hηρ hf hvalue hder x
  apply sides_of_unique_level
    (hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
    (show -(32*ρ)∈Ioo (-(w/128)) (w/128) by constructor <;> linarith)
    (show 32*ρ∈Ioo (-(w/128)) (w/128) by constructor <;> linarith)
    hheight.1 hheight.2 hends.1 hends.2
    (height_spec hS R hreach hw hwR hρ (by linarith) hη hηρ hf hvalue hder x)
    (fun u hu he=>(height_unique_in_tube hS hne R hreach hw hwR hρ hρsmall hη hηρ
      hf hvalue hder x (abs_lt.mpr hu) he).symm) (abs_lt.mp ht)

include hS hreach hw hwR hρsmall hηρ in
/-- The reference side itself is exactly the sign of its genuine normal
coordinate throughout the full normal tube. -/
theorem reference_sublevel_ray_iff (x:{x:E|smoothDistance S η hη x=w})
    {t:ℝ} (ht:|t|<w/128) :
    (smoothDistance S η hη (x.val+t • SmoothLevel.normal (smoothDistance S η hη) x.val)≤w↔t≤0) ∧
    (smoothDistance S η hη (x.val+t • SmoothLevel.normal (smoothDistance S η hη) x.val)<w↔t<0) := by
  let q:ℝ→ℝ:=fun u=>smoothDistance S η hη
    (x.val+u • SmoothLevel.normal (smoothDistance S η hη) x.val)
  have hmon : StrictMonoOn q (Icc (-(w/128)) (w/128)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((contDiff_smoothDistance S η hη).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    intro u hu
    change 0 < deriv (fun s:ℝ=>smoothDistance S η hη
      (x.val+s • SmoothLevel.normal (smoothDistance S η hη) x.val)) u
    rw [(hasDerivAt_ray _ (contDiff_smoothDistance S η hη) x.val _ u).deriv]
    have hub : |u|≤32*(w/4096) := by
      have hb:=abs_le.mpr (show u∈Icc (-(w/128)) (w/128) from interior_subset hu)
      linarith
    have hh:=ray_derivative_ge hS R hreach hw hwR (ρ:=w/4096) le_rfl hη
      (by linarith) x.property hub
    linarith
  have h0:(0:ℝ)∈Icc (-(w/128)) (w/128) := by constructor <;> linarith
  have ht':t∈Icc (-(w/128)) (w/128):=Ioo_subset_Icc_self (abs_lt.mp ht)
  have hq0:q 0=w := by simpa only [q,zero_smul,add_zero] using (show smoothDistance S η hη x.val=w from x.property)
  exact ⟨by simpa only [hq0] using hmon.le_iff_le ht' h0,
    by simpa only [hq0] using hmon.lt_iff_lt ht' h0⟩

/-- The actual final ambient map uses the strictly increasing scalar
reparametrization on every normal fiber. -/
theorem isotopy_one_offset (x:{x:E|smoothDistance S η hη x=w})
    {t:ℝ} (ht:|t|<w/128) :
    isotopy hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder 1
      (x.val+t • SmoothLevel.normal (smoothDistance S η hη) x.val)=
    x.val+SmoothNormalReparametrization.reparametrize
      (half_pos (by positivity : 0<w/128))
      (height hS R hreach hw hwR hρ (by linarith) hη hηρ hf hvalue hder x).val t •
        SmoothLevel.normal (smoothDistance S η hη) x.val := by
  unfold isotopy
  rw [SmoothLevel.graphIsotopy_apply,SmoothLevel.graphMotion_apply_offset _ _ _ _ _ _ _ _ x t ht]
  simp only [Real.smoothTransition.one,one_mul]

/-- Both closed and strict sublevels are respected pointwise by the one
constructed physical diffeomorphism. -/
theorem isotopy_one_sublevel_iff (z:E) :
    (f (isotopy hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder 1 z)≤w ↔
      smoothDistance S η hη z≤w) ∧
    (f (isotopy hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder 1 z)<w ↔
      smoothDistance S η hη z<w) := by
  by_cases hz:z∈thickening (w/128) {x:E|smoothDistance S η hη x=w}
  · let e:=smoothDistanceNormalHomeomorph hS hne R hreach hw hwR η hη (by linarith)
    let p:=e.symm ⟨z,hz⟩
    have he:z=p.1.val+p.2.val • SmoothLevel.normal (smoothDistance S η hη) p.1.val :=
      (congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)).symm
    have ht:|p.2.val|<w/128:=abs_lt.mpr p.2.property
    let v:ℝ:=(height hS R hreach hw hwR hρ (by linarith) hη hηρ hf hvalue hder p.1).val
    have hv:|v|≤(w/128)/4:=by
      have hb:=abs_le.mpr (height hS R hreach hw hwR hρ (by linarith)
        hη hηρ hf hvalue hder p.1).property
      change |v|≤(w/128)/4
      linarith
    let hb:0<(w/128)/2:=by positivity
    have hv':|v|≤((w/128)/2)/2:=by linarith
    have ht':|SmoothNormalReparametrization.reparametrize hb v p.2.val|<w/128:=
      (SmoothNormalReparametrization.abs_reparametrize_lt_iff_of_support_le hb v hv'
        (by linarith : 5*((w/128)/2)/4≤w/128) _).mpr ht
    rw [he,isotopy_one_offset hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder p.1 ht]
    have hs:=sublevel_ray_iff hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder p.1 ht'
    have hg:=reference_sublevel_ray_iff hS R hreach hw hwR hρsmall hη hηρ p.1 ht
    have hle:=SmoothNormalReparametrization.reparametrize_le_height_iff hb v hv' p.2.val
    have hlt:= (SmoothNormalReparametrization.strictMono_reparametrize hb v hv').lt_iff_lt
      (a:=p.2.val) (b:=0)
    simp only [SmoothNormalReparametrization.reparametrize_zero] at hlt
    exact ⟨hs.1.trans (hle.trans hg.1.symm),hs.2.trans (hlt.trans hg.2.symm)⟩
  · rw [isotopy_fixed hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder 1
      (fun h=>hz (cthickening_subset_thickening' (by positivity : 0<w/128)
        (by linarith : 5*(w/128)/8<w/128) _ h))]
    exact sublevel_iff_outside_tube hS R hreach hw hwR hρ hρsmall hη hηρ hvalue hz

/-- Exact image of the complete closed hole, with its original defining function. -/
theorem isotopy_one_image_sublevel :
    isotopy hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder 1 ''
      {z:E|smoothDistance S η hη z≤w}={z:E|f z≤w} := by
  let H:=isotopy hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder 1
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (isotopy_one_sublevel_iff hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder x).1.mpr hx
  · intro hz
    refine ⟨H.symm z,?_,H.apply_symm_apply z⟩
    apply (isotopy_one_sublevel_iff hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder (H.symm z)).1.mp
    simpa only [mem_ofPred_eq,show isotopy hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder 1=H from rfl,
      H.apply_symm_apply] using hz

/-- Exact image of the strict hole is proved by the same physical map. -/
theorem isotopy_one_image_strictSublevel :
    isotopy hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder 1 ''
      {z:E|smoothDistance S η hη z<w}={z:E|f z<w} := by
  let H:=isotopy hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder 1
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (isotopy_one_sublevel_iff hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder x).2.mpr hx
  · intro hz
    refine ⟨H.symm z,?_,H.apply_symm_apply z⟩
    apply (isotopy_one_sublevel_iff hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder (H.symm z)).2.mp
    simpa only [mem_ofPred_eq,show isotopy hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder 1=H from rfl,
      H.apply_symm_apply] using hz

end ExtendibilityPaper.Geometry.SmoothDistanceReference

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.sublevel_iff_outside_tube,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.height_unique_in_tube,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.sublevel_ray_iff,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.reference_sublevel_ray_iff,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.isotopy_one_offset,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.isotopy_one_sublevel_iff,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.isotopy_one_image_sublevel,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.isotopy_one_image_strictSublevel] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
