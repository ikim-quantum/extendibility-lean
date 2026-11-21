import ExtendibilityPaper.Geometry.NormalGraphAmbientHomeomorph
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Algebra.Support

/-!
# Compactly supported motions in an actual smooth chart

A smooth ambient motion supported in a compact subset of a chart source
preserves that source. Conjugating inside the chart and extending by the
identity gives an actual global smooth diffeomorphism, with the same compact
support carried to the chart target. Both inverse formulas are proved.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.SmoothChartSupportedMotion
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F]
variable (e : OpenPartialHomeomorph E F) (h : E ≃ₘ[ℝ] E)
variable {K : Set E} (hK : IsCompact K) (hKU : K ⊆ e.source)
variable (hfix : ∀ x, x ∉ K → h x = x)

include hKU hfix in
/-- A motion fixed outside K preserves any chart source containing K. -/
theorem source_mem_iff (x : E) : h x ∈ e.source ↔ x ∈ e.source := by
  constructor
  · intro hh
    by_contra hx
    rw [hfix x (fun hxK => hx (hKU hxK))] at hh
    exact hx hh
  · intro hx
    by_contra hh
    have heq : h (h x) = h x := hfix (h x) (fun hhK => hh (hKU hhK))
    have heq' : h x = x := h.injective heq
    exact hh (heq'.symm ▸ hx)

include hKU hfix in
theorem source_symm_mem_iff (x : E) : h.symm x ∈ e.source ↔ x ∈ e.source := by
  simpa only [h.apply_symm_apply] using (source_mem_iff e h hKU hfix (h.symm x)).symm

/-- The restriction of the original motion, with source invariance derived. -/
def sourceHomeomorph : e.source ≃ₜ e.source :=
  h.toHomeomorph.subtype (fun x => (source_mem_iff e h hKU hfix x).symm)

/-- Conjugation on the actual open chart target. -/
def targetHomeomorph : e.target ≃ₜ e.target :=
  e.toHomeomorphSourceTarget.symm.trans
    ((sourceHomeomorph e h hKU hfix).trans e.toHomeomorphSourceTarget)

@[simp] theorem targetHomeomorph_apply (y : e.target) :
    (targetHomeomorph e h hKU hfix y).val = e (h (e.symm y.val)) := rfl

include hKU hfix in
theorem targetHomeomorph_fixed (y : e.target) (hy : y.val ∉ e '' K) :
    targetHomeomorph e h hKU hfix y = y := by
  have hxK : e.symm y.val ∉ K := fun hx => hy ⟨e.symm y.val,hx,e.right_inv y.property⟩
  apply Subtype.ext
  rw [targetHomeomorph_apply,hfix _ hxK,e.right_inv y.property]

include hK hKU in
omit [NormedSpace ℝ E] in
theorem isCompact_chartSupport : IsCompact (e '' K) :=
  hK.image_of_continuousOn (e.continuousOn.mono hKU)

include hKU in
omit [NormedSpace ℝ E] in
theorem chartSupport_subset_target : e '' K ⊆ e.target := by
  rintro _ ⟨x,hx,rfl⟩
  exact e.map_source (hKU hx)

/-- The same target conjugation extended by identity to the whole ambient space. -/
def ambientHomeomorph : F ≃ₜ F :=
  NormalGraph.extendByIdentityHomeomorph e.open_target
    (isCompact_chartSupport e hK hKU).isClosed (chartSupport_subset_target e hKU)
    (targetHomeomorph e h hKU hfix) (targetHomeomorph_fixed e h hKU hfix)

theorem ambientHomeomorph_apply_mem {y : F} (hy : y ∈ e.target) :
    ambientHomeomorph e h hK hKU hfix y = e (h (e.symm y)) :=
  NormalGraph.extendByIdentityHomeomorph_apply_mem _ _ _ _ _ hy

theorem ambientHomeomorph_fixed {y : F} (hy : y ∉ e '' K) :
    ambientHomeomorph e h hK hKU hfix y = y := by
  by_cases hyU : y ∈ e.target
  · rw [show ambientHomeomorph e h hK hKU hfix y =
      (targetHomeomorph e h hKU hfix ⟨y,hyU⟩).val from
        NormalGraph.extendByIdentityHomeomorph_apply_mem _ _ _ _ _ hyU,
      targetHomeomorph_fixed e h hKU hfix _ hy]
  · exact NormalGraph.extendByIdentityHomeomorph_apply_not_mem _ _ _ _ _ hyU

theorem ambientHomeomorph_symm_fixed {y : F} (hy : y ∉ e '' K) :
    (ambientHomeomorph e h hK hKU hfix).symm y = y := by
  apply (ambientHomeomorph e h hK hKU hfix).injective
  rw [Homeomorph.apply_symm_apply,ambientHomeomorph_fixed e h hK hKU hfix hy]

theorem ambientHomeomorph_symm_apply_mem {y : F} (hy : y ∈ e.target) :
    (ambientHomeomorph e h hK hKU hfix).symm y = e (h.symm (e.symm y)) := by
  have hx : h.symm (e.symm y) ∈ e.source :=
    (source_symm_mem_iff e h hKU hfix _).mpr (e.map_target hy)
  apply (ambientHomeomorph e h hK hKU hfix).injective
  rw [Homeomorph.apply_symm_apply,
    ambientHomeomorph_apply_mem e h hK hKU hfix (e.map_source hx),
    e.left_inv hx,h.apply_symm_apply,e.right_inv hy]

theorem ambientHomeomorph_apply_chart {x : E} (hx : x ∈ e.source) :
    ambientHomeomorph e h hK hKU hfix (e x) = e (h x) := by
  rw [ambientHomeomorph_apply_mem e h hK hKU hfix (e.map_source hx),e.left_inv hx]

theorem ambientHomeomorph_symm_apply_chart {x : E} (hx : x ∈ e.source) :
    (ambientHomeomorph e h hK hKU hfix).symm (e x) = e (h.symm x) := by
  rw [ambientHomeomorph_symm_apply_mem e h hK hKU hfix (e.map_source hx),e.left_inv hx]

variable [NormedSpace ℝ F]
variable (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)

include he hei in
/-- Smoothness across the edge of the chart follows from exact identity
on the open complement of the compact chart support. -/
theorem contDiff_ambientHomeomorph : ContDiff ℝ ∞ (ambientHomeomorph e h hK hKU hfix) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ e.target
  · have hx : h (e.symm y) ∈ e.source :=
      (source_mem_iff e h hKU hfix _).mpr (e.map_target hy)
    have hc := (he.contDiffAt (e.open_source.mem_nhds hx)).comp y
      (h.contDiff.contDiffAt.comp y (hei.contDiffAt (e.open_target.mem_nhds hy)))
    apply hc.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact ambientHomeomorph_apply_mem e h hK hKU hfix hz
  · have hyK : y ∉ e '' K := fun hyK => hy (chartSupport_subset_target e hKU hyK)
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [(isCompact_chartSupport e hK hKU).isClosed.isOpen_compl.mem_nhds hyK] with z hz
    exact ambientHomeomorph_fixed e h hK hKU hfix hz

include he hei in
theorem contDiff_ambientHomeomorph_symm :
    ContDiff ℝ ∞ (ambientHomeomorph e h hK hKU hfix).symm := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ e.target
  · have hx : h.symm (e.symm y) ∈ e.source :=
      (source_symm_mem_iff e h hKU hfix _).mpr (e.map_target hy)
    have hc := (he.contDiffAt (e.open_source.mem_nhds hx)).comp y
      (h.symm.contDiff.contDiffAt.comp y (hei.contDiffAt (e.open_target.mem_nhds hy)))
    apply hc.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact ambientHomeomorph_symm_apply_mem e h hK hKU hfix hz
  · have hyK : y ∉ e '' K := fun hyK => hy (chartSupport_subset_target e hKU hyK)
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [(isCompact_chartSupport e hK hKU).isClosed.isOpen_compl.mem_nhds hyK] with z hz
    exact ambientHomeomorph_symm_fixed e h hK hKU hfix hz

/-- An actual global C∞ diffeomorphism constructed from the local chart
and the compactly supported motion, with no global extension assumed. -/
def ambientDiffeomorph : F ≃ₘ[ℝ] F where
  toEquiv := (ambientHomeomorph e h hK hKU hfix).toEquiv
  contMDiff_toFun := (contDiff_ambientHomeomorph e h hK hKU hfix he hei).contMDiff
  contMDiff_invFun := (contDiff_ambientHomeomorph_symm e h hK hKU hfix he hei).contMDiff

@[simp] theorem ambientDiffeomorph_apply {x : E} (hx : x ∈ e.source) :
    ambientDiffeomorph e h hK hKU hfix he hei (e x) = e (h x) :=
  ambientHomeomorph_apply_chart e h hK hKU hfix hx

theorem ambientDiffeomorph_fixed {y : F} (hy : y ∉ e '' K) :
    ambientDiffeomorph e h hK hKU hfix he hei y = y :=
  ambientHomeomorph_fixed e h hK hKU hfix hy

theorem ambientDiffeomorph_symm_apply {x : E} (hx : x ∈ e.source) :
    (ambientDiffeomorph e h hK hKU hfix he hei).symm (e x) = e (h.symm x) :=
  ambientHomeomorph_symm_apply_chart e h hK hKU hfix hx

theorem ambientDiffeomorph_symm_fixed {y : F} (hy : y ∉ e '' K) :
    (ambientDiffeomorph e h hK hKU hfix he hei).symm y = y :=
  ambientHomeomorph_symm_fixed e h hK hKU hfix hy

/-- Every moved point lies in the actual chart image of the supplied K. -/
theorem ambientDiffeomorph_moved_subset :
    {y | ambientDiffeomorph e h hK hKU hfix he hei y ≠ y} ⊆ e '' K := by
  intro y hy
  by_contra hyK
  exact hy (ambientDiffeomorph_fixed e h hK hKU hfix he hei hyK)

/-- The closed support of the displacement is contained in the same compact image. -/
theorem ambientDiffeomorph_tsupport_subset :
    tsupport (fun y => ambientDiffeomorph e h hK hKU hfix he hei y - y) ⊆ e '' K := by
  apply closure_minimal _ (isCompact_chartSupport e hK hKU).isClosed
  intro y hy
  apply ambientDiffeomorph_moved_subset e h hK hKU hfix he hei
  change ambientDiffeomorph e h hK hKU hfix he hei y ≠ y
  simpa only [Function.mem_support, sub_ne_zero] using hy

/-- A family supported in the same compact chart set has a jointly smooth
global extension. Only the given motions, rather than a family of extensions,
are assumed smooth. -/
theorem contDiff_ambientDiffeomorph_family
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (H : P → E ≃ₘ[ℝ] E)
    (hHfix : ∀ s x, x ∉ K → H s x = x)
    (hH : ContDiff ℝ ∞ (fun sx : P × E => H sx.1 sx.2)) :
    ContDiff ℝ ∞ (fun sy : P × F =>
      ambientDiffeomorph e (H sy.1) hK hKU (hHfix sy.1) he hei sy.2) := by
  rw [contDiff_iff_contDiffAt]
  intro sy
  by_cases hy : sy.2 ∈ e.target
  · have hx : H sy.1 (e.symm sy.2) ∈ e.source :=
      (source_mem_iff e (H sy.1) hKU (hHfix sy.1) _).mpr (e.map_target hy)
    have hcoord : ContDiffAt ℝ ∞ (fun sz : P × F => (sz.1, e.symm sz.2)) sy :=
      contDiffAt_fst.prodMk
        ((hei.contDiffAt (e.open_target.mem_nhds hy)).comp sy contDiffAt_snd)
    have hc := (he.contDiffAt (e.open_source.mem_nhds hx)).comp sy
      (hH.contDiffAt.comp sy hcoord)
    apply hc.congr_of_eventuallyEq
    filter_upwards [(e.open_target.preimage continuous_snd).mem_nhds hy] with sz hsz
    exact ambientHomeomorph_apply_mem e (H sz.1) hK hKU (hHfix sz.1) hsz
  · have hyK : sy.2 ∉ e '' K := fun hyK => hy (chartSupport_subset_target e hKU hyK)
    apply contDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [((isCompact_chartSupport e hK hKU).isClosed.isOpen_compl.preimage
      continuous_snd).mem_nhds hyK] with sz hsz
    exact ambientDiffeomorph_fixed e (H sz.1) hK hKU (hHfix sz.1) he hei hsz

end ExtendibilityPaper.Geometry.SmoothChartSupportedMotion

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothChartSupportedMotion.source_mem_iff,
      ``ExtendibilityPaper.Geometry.SmoothChartSupportedMotion.source_symm_mem_iff,
      ``ExtendibilityPaper.Geometry.SmoothChartSupportedMotion.sourceHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothChartSupportedMotion.targetHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothChartSupportedMotion.isCompact_chartSupport,
      ``ExtendibilityPaper.Geometry.SmoothChartSupportedMotion.ambientHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothChartSupportedMotion.ambientHomeomorph_apply_chart,
      ``ExtendibilityPaper.Geometry.SmoothChartSupportedMotion.ambientHomeomorph_symm_apply_chart,
      ``ExtendibilityPaper.Geometry.SmoothChartSupportedMotion.contDiff_ambientHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothChartSupportedMotion.contDiff_ambientHomeomorph_symm,
      ``ExtendibilityPaper.Geometry.SmoothChartSupportedMotion.ambientDiffeomorph,
      ``ExtendibilityPaper.Geometry.SmoothChartSupportedMotion.ambientDiffeomorph_apply,
      ``ExtendibilityPaper.Geometry.SmoothChartSupportedMotion.ambientDiffeomorph_symm_apply,
      ``ExtendibilityPaper.Geometry.SmoothChartSupportedMotion.ambientDiffeomorph_fixed,
      ``ExtendibilityPaper.Geometry.SmoothChartSupportedMotion.ambientDiffeomorph_symm_fixed,
      ``ExtendibilityPaper.Geometry.SmoothChartSupportedMotion.ambientDiffeomorph_moved_subset,
      ``ExtendibilityPaper.Geometry.SmoothChartSupportedMotion.ambientDiffeomorph_tsupport_subset,
      ``ExtendibilityPaper.Geometry.SmoothChartSupportedMotion.contDiff_ambientDiffeomorph_family] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
