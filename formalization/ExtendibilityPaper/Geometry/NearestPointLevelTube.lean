import ExtendibilityPaper.Geometry.NearestPointNormal
import ExtendibilityPaper.Geometry.NearestPointRay

/-!
# The actual normal tube of a positive distance level

The signed normal map is injective for the entire height interval
`(-w, R-w)`. Its distance and nearest-point equations follow from the proved
normal-ray prolongation, so no normal-tube injectivity is assumed.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {S : Set E}

/-- The signed normal offset of the ambient distance level. -/
def levelNormalMap (hS : IsCompact S) (R w : ℝ) (z : E × ℝ) : E :=
  z.1+z.2 • levelNormal hS R w z.1

/-- At every allowed signed height, the offset has distance `w+t` and the
same nearest point as the original level point. -/
theorem level_offset_spec (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w < R) {x : E} (hx : infDist x S = w)
    {t : ℝ} (ht : t ∈ Ioo (-w) (R-w)) :
    infDist (x+t • levelNormal hS R w x) S = w+t ∧
      extension hS R (x+t • levelNormal hS R w x) = extension hS R x ∧
      x+t • levelNormal hS R w x ∈ thickening R S := by
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with he | hne
    · simp only [he,infDist_empty] at hx
      linarith
    · exact hne
  have hxR : x ∈ thickening R S :=
    (mem_thickening_iff_infDist_lt hne).mpr (hx.trans_lt hwR)
  let p := extension hS R x
  let u := levelNormal hS R w x
  have hp : p ∈ S := by
    dsimp only [p]
    rw [extension_of_mem hS hxR]
    exact (map hS R ⟨x,hxR⟩).property
  have hu : ‖u‖ = 1 := norm_levelNormal hS R hw hwR hx
  have hstart : p+w • u = x := by
    dsimp only [p,u,levelNormal]
    rw [smul_smul,mul_inv_cancel₀ hw.ne',one_smul]
    abel
  have hstep : x+t • u = p+(w+t) • u := by
    rw [← hstart]
    module
  have hparam : w+t ∈ Ioo 0 R := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hd : infDist (x+t • u) S = w+t := by
    rw [hstep]
    exact infDist_unit_ray hS R hreach hp hu hw hwR (by rwa [hstart]) _ hparam
  have hzR : x+t • u ∈ thickening R S :=
    (mem_thickening_iff_infDist_lt hne).mpr (hd.trans_lt hparam.2)
  have hdist : dist (x+t • u) p = w+t := by
    rw [hstep]
    simp only [dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg hparam.1.le,hu,mul_one]
  have hproj : extension hS R (x+t • u) = p := by
    rw [extension_of_mem hS hzR]
    exact (hreach _ hzR).unique
      ⟨(map hS R ⟨_,hzR⟩).property,map_dist hS R ⟨_,hzR⟩⟩ ⟨hp,hdist.trans hd.symm⟩
  exact ⟨hd,hproj,hzR⟩

/-- Explicit reconstruction of the level point from its signed normal image.
This formula also keeps the inward endpoint exclusion visible. -/
theorem level_offset_reconstruction (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w < R) {x : E} (hx : infDist x S = w)
    {t : ℝ} (ht : t ∈ Ioo (-w) (R-w)) :
    x = extension hS R (x+t • levelNormal hS R w x) +
      (w/(w+t)) • ((x+t • levelNormal hS R w x)-
        extension hS R (x+t • levelNormal hS R w x)) := by
  rw [(level_offset_spec hS R hreach hw hwR hx ht).2.1]
  have he : (x+t • levelNormal hS R w x)-extension hS R x =
      (1+t*w⁻¹) • (x-extension hS R x) := by
    rw [levelNormal,smul_smul,add_smul,one_smul]
    abel
  have hwt : 0 < w+t := by linarith [ht.1]
  have hc : (w/(w+t))*(1+t*w⁻¹) = 1 := by
    field_simp
  rw [he,smul_smul,hc,one_smul]
  abel

/-- Equality of two normal offsets forces equality of both the original
level points and the signed heights. -/
theorem level_offset_injective (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w < R) {x y : E}
    (hx : infDist x S = w) (hy : infDist y S = w)
    {t s : ℝ} (ht : t ∈ Ioo (-w) (R-w)) (hs : s ∈ Ioo (-w) (R-w))
    (he : x+t • levelNormal hS R w x = y+s • levelNormal hS R w y) :
    x = y ∧ t = s := by
  have hxt := level_offset_spec hS R hreach hw hwR hx ht
  have hys := level_offset_spec hS R hreach hw hwR hy hs
  have hts : t = s := by
    have hh := congrArg (fun z => infDist z S) he
    rw [hxt.1,hys.1] at hh
    linarith
  refine ⟨?_,hts⟩
  have hrecx := level_offset_reconstruction hS R hreach hw hwR hx ht
  have hrecy := level_offset_reconstruction hS R hreach hw hwR hy hs
  rw [he,hts] at hrecx
  exact hrecx.trans hrecy.symm

/-- The actual signed normal tube is globally injective on the whole level
set, including distinct components, for heights strictly between `-w` and
`R-w`. -/
theorem levelNormalMap_injOn (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w < R) :
    InjOn (levelNormalMap hS R w)
      ({x : E | infDist x S = w} ×ˢ Ioo (-w) (R-w)) := by
  intro a ha b hb hab
  obtain ⟨hxy,hts⟩ := level_offset_injective hS R hreach hw hwR ha.1 hb.1 ha.2 hb.2 hab
  exact Prod.ext hxy hts

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.level_offset_spec,
      ``ExtendibilityPaper.Geometry.NearestPoint.level_offset_reconstruction,
      ``ExtendibilityPaper.Geometry.NearestPoint.level_offset_injective,
      ``ExtendibilityPaper.Geometry.NearestPoint.levelNormalMap_injOn] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
