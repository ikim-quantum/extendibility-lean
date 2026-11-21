import ExtendibilityPaper.Geometry.NormalGraphReparametrization
import ExtendibilityPaper.Geometry.NearestPointLevelCoordinates

/-!
# Actual ambient homeomorphisms realizing continuous normal graphs

A scalar tent reparametrization acts in the proved nearest-point normal
coordinates. Its support has a closed buffer inside the positive-distance
tube. Extending by the identity therefore produces an actual ambient
homeomorphism, with an explicit normal graph image and displacement bound.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
open Set Metric Topology
open scoped InnerProductSpace

namespace ExtendibilityPaper.Geometry.NormalGraph

section Extension
variable {X : Type*} [TopologicalSpace X] {U K : Set X}

private def extendMap (e : U ≃ₜ U) (x : X) : X :=
  if hx : x ∈ U then (e ⟨x,hx⟩).val else x

private theorem continuous_extendMap (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) (e : U ≃ₜ U) (hfix : ∀ x : U, x.val ∉ K → e x = x) :
    Continuous (extendMap e) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · have hc : ContinuousOn (extendMap e) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert continuous_subtype_val.comp e.continuous using 1
      ext y
      exact dite_eq_left y.property
    exact hc.continuousAt (hU.mem_nhds hx)
  · have hxK : x ∉ K := fun hxK => hx (hKU hxK)
    apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
    change extendMap e y = y
    unfold extendMap
    split_ifs with hyU
    · exact congrArg Subtype.val (hfix ⟨y,hyU⟩ hy)
    · rfl

/-- Extend a homeomorphism of an open set by the identity when its possible
support is contained in a closed subset strictly inside that open set. -/
def extendByIdentityHomeomorph (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (e : U ≃ₜ U) (hfix : ∀ x : U, x.val ∉ K → e x = x) : X ≃ₜ X where
  toFun := extendMap e
  invFun := extendMap e.symm
  left_inv x := by
    by_cases hx : x ∈ U
    · simp only [extendMap,dite_eq_left hx,dite_eq_left (e ⟨x,hx⟩).property]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)
    · simp only [extendMap,dite_eq_right hx]
  right_inv x := by
    by_cases hx : x ∈ U
    · simp only [extendMap,dite_eq_left hx,dite_eq_left (e.symm ⟨x,hx⟩).property]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
    · simp only [extendMap,dite_eq_right hx]
  continuous_toFun := continuous_extendMap hU hK hKU e hfix
  continuous_invFun := continuous_extendMap hU hK hKU e.symm (by
    intro x hx
    apply e.injective
    simpa only [Homeomorph.apply_symm_apply] using (hfix x hx).symm)

theorem extendByIdentityHomeomorph_apply_mem (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) (e : U ≃ₜ U) (hfix : ∀ x : U, x.val ∉ K → e x = x)
    {x : X} (hx : x ∈ U) :
    extendByIdentityHomeomorph hU hK hKU e hfix x = (e ⟨x,hx⟩).val :=
  dite_eq_left hx

theorem extendByIdentityHomeomorph_apply_not_mem (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) (e : U ≃ₜ U) (hfix : ∀ x : U, x.val ∉ K → e x = x)
    {x : X} (hx : x ∉ U) :
    extendByIdentityHomeomorph hU hK hKU e hfix x = x := dite_eq_right hx

end Extension

section Fiber
open NormalGraphReparametrization
variable {L : Type*} [TopologicalSpace L]

private theorem reparametrize_mem_Ioo_iff {b a c : ℝ} (hb : 0 < b)
    (ha : a ≤ -b) (hc : b ≤ c) {h : ℝ} (hh : |h| < b) (t : ℝ) :
    reparametrize b h t ∈ Ioo a c ↔ t ∈ Ioo a c := by
  have hfa : reparametrize b h a = a :=
    reparametrize_eq_self hb h (by rw [abs_of_neg (by linarith : a < 0)]; linarith)
  have hfc : reparametrize b h c = c :=
    reparametrize_eq_self hb h (by rw [abs_of_pos (by linarith : 0 < c)]; exact hc)
  have hl := (strictMono_reparametrize hb hh).lt_iff_lt (a := a) (b := t)
  have hr := (strictMono_reparametrize hb hh).lt_iff_lt (a := t) (b := c)
  rw [hfa] at hl
  rw [hfc] at hr
  exact and_congr hl hr

/-- Continuous fiberwise graph heights give an actual product-strip
homeomorphism, including joint continuity of its inverse. -/
def fiberHomeomorph {b a c : ℝ} (hb : 0 < b) (ha : a ≤ -b) (hc : b ≤ c)
    (h : L → ℝ) (hh : Continuous h) (hbound : ∀ x, |h x| < b) :
    (L × Ioo a c) ≃ₜ (L × Ioo a c) where
  toFun p := (p.1,⟨reparametrize b (h p.1) p.2.val,
    (reparametrize_mem_Ioo_iff hb ha hc (hbound p.1) p.2.val).mpr p.2.property⟩)
  invFun p := (p.1,⟨(homeomorph hb (h p.1) (hbound p.1)).symm p.2.val,by
    apply (reparametrize_mem_Ioo_iff hb ha hc (hbound p.1) _).mp
    change homeomorph hb (h p.1) (hbound p.1)
      ((homeomorph hb (h p.1) (hbound p.1)).symm p.2.val) ∈ Ioo a c
    rw [Homeomorph.apply_symm_apply]
    exact p.2.property⟩)
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact (homeomorph hb (h p.1) (hbound p.1)).symm_apply_apply p.2.val
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact (homeomorph hb (h p.1) (hbound p.1)).apply_symm_apply p.2.val
  continuous_toFun := by
    apply Continuous.prodMk continuous_fst
    apply Continuous.subtype_mk
    exact (continuous_reparametrize b).comp
      ((hh.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := by
    apply Continuous.prodMk continuous_fst
    apply Continuous.subtype_mk
    have hp : Continuous (fun p : L × Ioo a c =>
        (⟨h p.1,hbound p.1⟩ : {v : ℝ // |v| < b})) :=
      (hh.comp continuous_fst).subtype_mk _
    exact (continuous_inverse hb).comp
      (hp.prodMk (continuous_subtype_val.comp continuous_snd))

theorem fiberHomeomorph_eq_self {b a c : ℝ} (hb : 0 < b) (ha : a ≤ -b) (hc : b ≤ c)
    (h : L → ℝ) (hh : Continuous h) (hbound : ∀ x, |h x| < b)
    (p : L × Ioo a c) (hp : b ≤ |p.2.val|) :
    fiberHomeomorph hb ha hc h hh hbound p = p := by
  apply Prod.ext
  · rfl
  · exact Subtype.ext (reparametrize_eq_self hb (h p.1) hp)

end Fiber

section Ambient
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {S : Set E}

/-- The positive part of the original reach tube. -/
def positiveTube (S : Set E) (R : ℝ) : Set E :=
  {z | 0 < infDist z S ∧ z ∈ thickening R S}

/-- A closed buffer containing the possible support of the graph motion. -/
def closedGraphBand (S : Set E) (w : ℝ) : Set E := {z | |infDist z S-w| ≤ w/2}

omit [InnerProductSpace ℝ E] [ProperSpace E] in
theorem isOpen_positiveTube (S : Set E) (R : ℝ) : IsOpen (positiveTube S R) :=
  (isOpen_lt continuous_const (continuous_infDist_pt S)).inter isOpen_thickening

omit [InnerProductSpace ℝ E] [ProperSpace E] in
theorem isClosed_closedGraphBand (S : Set E) (w : ℝ) : IsClosed (closedGraphBand S w) :=
  isClosed_le (((continuous_infDist_pt S).sub continuous_const).abs) continuous_const

omit [InnerProductSpace ℝ E] [ProperSpace E] in
theorem closedGraphBand_subset_positiveTube {R w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) :
    closedGraphBand S w ⊆ positiveTube S R := by
  intro z hz
  change |infDist z S-w| ≤ w/2 at hz
  have hd := abs_le.mp hz
  have hpos : 0 < infDist z S := by linarith
  have hlt : infDist z S < R := by linarith
  refine ⟨hpos,?_⟩
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp only [hS,infDist_empty] at hpos
    exact (lt_irrefl _ hpos).elim
  · exact (mem_thickening_iff_infDist_lt hS).mpr hlt

/-- The concrete homeomorphism of the original positive tube. -/
def tubeHomeomorph (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4)
    (h : {x : E // infDist x S = w} → ℝ) (hh : Continuous h)
    (hbound : ∀ x, |h x| < w/2) : positiveTube S R ≃ₜ positiveTube S R :=
  let e := NearestPoint.levelTubeHomeomorph hS R hreach hw (by linarith : w < R)
  e.symm.trans ((fiberHomeomorph (by linarith : 0 < w/2)
    (by linarith : -w ≤ -(w/2)) (by linarith : w/2 ≤ R-w) h hh hbound).trans e)

private theorem tubeHomeomorph_fix (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4)
    (h : {x : E // infDist x S = w} → ℝ) (hh : Continuous h)
    (hbound : ∀ x, |h x| < w/2)
    (z : positiveTube S R) (hz : w/2 ≤ |infDist z.val S-w|) :
    tubeHomeomorph hS R hreach hw hwR h hh hbound z = z := by
  let e := NearestPoint.levelTubeHomeomorph hS R hreach hw (by linarith : w < R)
  change e (fiberHomeomorph _ _ _ h hh hbound (e.symm z)) = z
  rw [fiberHomeomorph_eq_self _ _ _ h hh hbound (e.symm z) hz]
  exact e.apply_symm_apply z

/-- An actual ambient homeomorphism realizing any bounded continuous normal
graph over the positive distance level. -/
def ambientHomeomorph (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w ρ : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    (h : {x : E // infDist x S = w} → ℝ) (hh : Continuous h)
    (hbound : ∀ x, |h x| ≤ ρ) : E ≃ₜ E :=
  extendByIdentityHomeomorph (isOpen_positiveTube S R) (isClosed_closedGraphBand S w)
    (closedGraphBand_subset_positiveTube hw hwR)
    (tubeHomeomorph hS R hreach hw hwR h hh (fun x => by linarith [hbound x]))
    (fun z hz => tubeHomeomorph_fix hS R hreach hw hwR h hh
      (fun x => by linarith [hbound x]) z (le_of_lt (lt_of_not_ge hz)))

theorem ambientHomeomorph_apply_mem (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w ρ : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    (h : {x : E // infDist x S = w} → ℝ) (hh : Continuous h)
    (hbound : ∀ x, |h x| ≤ ρ) {z : E} (hz : z ∈ positiveTube S R) :
    ambientHomeomorph hS R hreach hw hwR hρ hρw h hh hbound z =
      (tubeHomeomorph hS R hreach hw hwR h hh
        (fun x => by linarith [hbound x]) ⟨z,hz⟩).val :=
  extendByIdentityHomeomorph_apply_mem _ _ _ _ _ hz

/-- Outside the smaller open distance band the ambient map is exactly the
identity, including both band endpoints. -/
theorem ambientHomeomorph_eq_self (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w ρ : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    (h : {x : E // infDist x S = w} → ℝ) (hh : Continuous h)
    (hbound : ∀ x, |h x| ≤ ρ) {z : E} (hz : w/2 ≤ |infDist z S-w|) :
    ambientHomeomorph hS R hreach hw hwR hρ hρw h hh hbound z = z := by
  by_cases hzU : z ∈ positiveTube S R
  · rw [ambientHomeomorph_apply_mem hS R hreach hw hwR hρ hρw h hh hbound hzU]
    exact congrArg Subtype.val (tubeHomeomorph_fix hS R hreach hw hwR h hh
      (fun x => by linarith [hbound x]) ⟨z,hzU⟩ hz)
  · exact extendByIdentityHomeomorph_apply_not_mem _ _ _ _ _ hzU

/-- Exact action along every normal line in the original reach tube. -/
theorem ambientHomeomorph_apply_offset (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w ρ : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    (h : {x : E // infDist x S = w} → ℝ) (hh : Continuous h)
    (hbound : ∀ x, |h x| ≤ ρ)
    (x : {x : E // infDist x S = w}) (t : ℝ) (ht : t ∈ Ioo (-w) (R-w)) :
    ambientHomeomorph hS R hreach hw hwR hρ hρw h hh hbound
      (x.val+t • NearestPoint.levelNormal hS R w x.val) =
    x.val+NormalGraphReparametrization.reparametrize (w/2) (h x) t •
      NearestPoint.levelNormal hS R w x.val := by
  let e := NearestPoint.levelTubeHomeomorph hS R hreach hw (by linarith : w < R)
  let p : {x : E // infDist x S = w} × Ioo (-w) (R-w) := (x,⟨t,ht⟩)
  change ambientHomeomorph hS R hreach hw hwR hρ hρw h hh hbound (e p).val = _
  rw [ambientHomeomorph_apply_mem hS R hreach hw hwR hρ hρw h hh hbound (e p).property]
  change (e (fiberHomeomorph _ _ _ h hh (fun x => by linarith [hbound x])
    (e.symm (e p)))).val = _
  rw [e.symm_apply_apply]
  rfl

/-- The old level is carried to its prescribed continuous normal graph. -/
theorem ambientHomeomorph_apply_level (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w ρ : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    (h : {x : E // infDist x S = w} → ℝ) (hh : Continuous h)
    (hbound : ∀ x, |h x| ≤ ρ) (x : {x : E // infDist x S = w}) :
    ambientHomeomorph hS R hreach hw hwR hρ hρw h hh hbound x.val =
      x.val+h x • NearestPoint.levelNormal hS R w x.val := by
  simpa only [zero_smul,add_zero,NormalGraphReparametrization.reparametrize_zero] using
    ambientHomeomorph_apply_offset hS R hreach hw hwR hρ hρw h hh hbound x 0
      ⟨by linarith,by linarith⟩

/-- The ambient displacement never exceeds the prescribed height budget. -/
theorem ambientHomeomorph_dist_le (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w ρ : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    (h : {x : E // infDist x S = w} → ℝ) (hh : Continuous h)
    (hbound : ∀ x, |h x| ≤ ρ) (z : E) :
    dist (ambientHomeomorph hS R hreach hw hwR hρ hρw h hh hbound z) z ≤ ρ := by
  by_cases hz : z ∈ positiveTube S R
  · let e := NearestPoint.levelTubeHomeomorph hS R hreach hw (by linarith : w < R)
    let p := e.symm ⟨z,hz⟩
    have he : p.1.val+p.2.val • NearestPoint.levelNormal hS R w p.1.val = z :=
      congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
    rw [← he,ambientHomeomorph_apply_offset hS R hreach hw hwR hρ hρw h hh hbound
      p.1 p.2.val p.2.property]
    rw [dist_eq_norm,show (p.1.val+NormalGraphReparametrization.reparametrize (w/2) (h p.1)
      p.2.val • NearestPoint.levelNormal hS R w p.1.val)-
      (p.1.val+p.2.val • NearestPoint.levelNormal hS R w p.1.val) =
      (NormalGraphReparametrization.reparametrize (w/2) (h p.1) p.2.val-p.2.val) •
      NearestPoint.levelNormal hS R w p.1.val by rw [sub_smul]; abel,
      norm_smul,NearestPoint.norm_levelNormal hS R hw (by linarith : w < R) p.1.property,
      mul_one,Real.norm_eq_abs]
    exact (NormalGraphReparametrization.abs_displacement_le (by linarith : 0 < w/2)
      (h p.1) p.2.val).trans (hbound p.1)
  · have hf : ambientHomeomorph hS R hreach hw hwR hρ hρw h hh hbound z = z :=
      extendByIdentityHomeomorph_apply_not_mem _ _ _ _ _ hz
    rw [hf,dist_self]
    exact hρ.le

/-- The image equality uses the literal old distance level and the actual
normal graph, with no abstract graph-image premise. -/
theorem ambientHomeomorph_image_level (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w ρ : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    (h : {x : E // infDist x S = w} → ℝ) (hh : Continuous h)
    (hbound : ∀ x, |h x| ≤ ρ) :
    ambientHomeomorph hS R hreach hw hwR hρ hρw h hh hbound '' {x : E | infDist x S = w} =
      range (fun x : {x : E // infDist x S = w} =>
        x.val+h x • NearestPoint.levelNormal hS R w x.val) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,(ambientHomeomorph_apply_level hS R hreach hw hwR hρ hρw h hh hbound
      ⟨x,hx⟩).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property,ambientHomeomorph_apply_level hS R hreach hw hwR hρ hρw h hh hbound x⟩

end Ambient

open Lean Elab Command in
run_cmd do
  for decl in #[``extendByIdentityHomeomorph, ``extendByIdentityHomeomorph_apply_mem,
      ``extendByIdentityHomeomorph_apply_not_mem, ``fiberHomeomorph,
      ``fiberHomeomorph_eq_self, ``closedGraphBand_subset_positiveTube,
      ``tubeHomeomorph, ``ambientHomeomorph, ``ambientHomeomorph_apply_mem,
      ``ambientHomeomorph_eq_self, ``ambientHomeomorph_apply_offset,
      ``ambientHomeomorph_apply_level, ``ambientHomeomorph_dist_le,
      ``ambientHomeomorph_image_level] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.NormalGraph
