import ExtendibilityPaper.Geometry.SmoothDiskEquatorCoordinates
import ExtendibilityPaper.Geometry.NearestPointReach
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Local Lipschitz bounds for the actual equator coordinate inverse

The total ambient readout first takes the canonical nearest rim point. Its
remaining operations are smooth near that actual foot: the inverse normal
chart, the normal/conormal frame, and inner products with the residual.
Reach gives a genuine local Lipschitz estimate for the nearest projection;
composition gives a local Lipschitz estimate for the complete readout. No
smoothness of nearest projection or inverse derivative is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped ContDiff Manifold InnerProductSpace NNReal

namespace ExtendibilityPaper.Geometry
namespace NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  {S : Set E}

/-- The genuine nearest projection is Lipschitz on an ambient neighborhood
of each point of its open reach tube. The neighborhood stays inside that tube. -/
theorem exists_lipschitzOnWith_extension_nhds (hS : IsCompact S) (R : ℝ) (hR : 0 < R)
    (hreach : HasReach S R) {z : E} (hz : z ∈ thickening R S) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 z, U ⊆ thickening R S ∧ LipschitzOnWith K (extension hS R) U := by
  obtain ⟨q,hq,hzq⟩ := mem_thickening_iff.mp hz
  have hd : infDist z S < R := (infDist_le_dist_of_mem hq).trans_lt hzq
  obtain ⟨r,hdr,hrR⟩ := exists_between hd
  have hzr : z ∈ thickening r S := (mem_thickening_iff_infDist_lt ⟨q,hq⟩).mpr hdr
  exact ⟨_,thickening r S,isOpen_thickening.mem_nhds hzr,thickening_mono hrR.le S,
    lipschitzOnWith_extension_of_reach hS R hR hreach hrR⟩

end NearestPoint

private theorem lipschitz_nhds_comp_of_contDiffAt
    {E A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {g : E → A} {f : A → B} {z : E} {K : ℝ≥0} {U : Set E}
    (hg : LipschitzOnWith K g U) (hU : U ∈ 𝓝 z) (hf : ContDiffAt ℝ ∞ f (g z)) :
    ∃ C : ℝ≥0, ∃ V ∈ 𝓝 z, V ⊆ U ∧ LipschitzOnWith C (f ∘ g) V := by
  obtain ⟨C,W,hW,hfW⟩ := (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  have hgc : ContinuousAt g z := hg.continuousOn.continuousAt hU
  refine ⟨C*K,U ∩ g ⁻¹' W,inter_mem hU (hgc hW),inter_subset_left,?_⟩
  exact hfW.comp (hg.mono inter_subset_left)
    ((mapsTo_preimage g W).mono_left inter_subset_right)

namespace SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
  (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖ = 1)
  {R : ℝ} (hc : F.toImmersedRegion.CurvatureBound normal R)
  (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal) (univ ×ˢ Ioo (-R) R))

/-- Smooth algebra of a physical point and its actual rim foot. -/
def equatorCoordinateKernel (q : Ambient d × Ambient d) : normalHyperplane n × ℝ × ℝ :=
  let v := ((F.stereographicNormalChart normal n hn hc hTube).symm q.2).1
  (v,⟪F.stereographicNormal normal n hn v,q.1-q.2⟫_ℝ,
    ⟪F.patchConormal normal n hn v,q.1-q.2⟫_ℝ)

/-- Total ambient coordinate readout. Its restriction to the metric tube is
the actual rim foot and the two signed normal coefficients. -/
def equatorCoordinateExtension (z : Ambient d) : normalHyperplane n × ℝ × ℝ :=
  F.equatorCoordinateKernel normal n hn hc hTube
    (z,NearestPoint.extension (F.isCompact_stereographicRim n hn) R z)

/-- Open Euclidean coordinates obtained by absorbing the conormal coefficient
into the horizontal radius. -/
def equatorOpenCoordinateExtension (z : Ambient d) : normalHyperplane n × ℝ :=
  let p := F.equatorCoordinateExtension normal n hn hc hTube z
  ((1+p.2.2/R) • p.1,p.2.1)

variable (hR : 0 < R)

include hR in
/-- The readout kernel is actually smooth near every pair with a rim foot. -/
theorem contDiffAt_equatorCoordinateKernel {q : Ambient d × Ambient d}
    (hq : q.2 ∈ F.stereographicRim n hn) :
    ContDiffAt ℝ ∞ (F.equatorCoordinateKernel normal n hn hc hTube) q := by
  obtain ⟨v,hv,hvp⟩ := hq
  let e := F.stereographicNormalChart normal n hn hc hTube
  have hs : (v,0) ∈ e.source := ⟨mem_univ _,by constructor <;> linarith⟩
  have he : e (v,0) = q.2 := by
    change F.stereographicBoundaryParam n hn v + 0 • F.stereographicNormal normal n hn v = _
    simpa only [zero_smul,add_zero] using hvp
  have ht : q.2 ∈ e.target := he ▸ e.map_source hs
  have hi : e.symm q.2 = (v,0) := by rw [← he,e.left_inv hs]
  have hinv : ContDiffAt ℝ ∞ e.symm q.2 :=
    (F.contDiffOn_stereographicNormalChart_symm normal n hn hc hTube q.2 ht).contDiffAt
      (e.open_target.mem_nhds ht)
  have hξ := contDiffAt_fst.comp q (hinv.comp q contDiffAt_snd)
  have hvne : (e.symm q.2).1 ≠ 0 := by
    rw [hi]
    have hv' := mem_sphere_zero_iff_norm.mp hv
    intro heq
    change v = 0 at heq
    simp [heq] at hv'
  have hN := (F.contDiff_stereographicNormal normal n hn).contDiffAt.comp q hξ
  have hν := (F.contDiffAt_patchConormal normal n hn hc hR hvne).comp q hξ
  have hw : ContDiffAt ℝ ∞ (fun p : Ambient d × Ambient d => p.1-p.2) q :=
    contDiffAt_fst.sub contDiffAt_snd
  exact hξ.prodMk ((hN.inner ℝ hw).prodMk (hν.inner ℝ hw))

variable (hreach : HasReach (F.stereographicRim n hn) R)

include hR hreach in
/-- A true ambient neighborhood estimate for the complete signed coordinate readout. -/
theorem exists_lipschitzOnWith_equatorCoordinateExtension_nhds {z : Ambient d}
    (hz : z ∈ thickening R (F.stereographicRim n hn)) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 z, U ⊆ thickening R (F.stereographicRim n hn) ∧
      LipschitzOnWith K (F.equatorCoordinateExtension normal n hn hc hTube) U := by
  let π := NearestPoint.extension (F.isCompact_stereographicRim n hn) R
  obtain ⟨K,U,hU,hUR,hπ⟩ := NearestPoint.exists_lipschitzOnWith_extension_nhds
    (F.isCompact_stereographicRim n hn) R hR hreach hz
  have hp : π z ∈ F.stereographicRim n hn := by
    rw [show π z = (NearestPoint.map (F.isCompact_stereographicRim n hn) R ⟨z,hz⟩).val from
      NearestPoint.extension_of_mem _ hz]
    exact (NearestPoint.map (F.isCompact_stereographicRim n hn) R ⟨z,hz⟩).property
  have hg : LipschitzOnWith (max 1 K) (fun x => (x,π x)) U :=
    LipschitzWith.id.lipschitzOnWith.prodMk hπ
  obtain ⟨C,V,hV,hVU,hcomp⟩ := lipschitz_nhds_comp_of_contDiffAt hg hU
    (F.contDiffAt_equatorCoordinateKernel normal n hn hc hTube hR (q := (z,π z)) hp)
  exact ⟨C,V,hV,hVU.trans hUR,hcomp⟩

include hR hreach in
/-- The actual open-coordinate readout has an ambient Lipschitz neighborhood
at every point of the whole open reach tube. -/
theorem exists_lipschitzOnWith_equatorOpenCoordinateExtension_nhds {z : Ambient d}
    (hz : z ∈ thickening R (F.stereographicRim n hn)) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 z, U ⊆ thickening R (F.stereographicRim n hn) ∧
      LipschitzOnWith K (F.equatorOpenCoordinateExtension normal n hn hc hTube) U := by
  obtain ⟨K,U,hU,hUR,hLip⟩ :=
    F.exists_lipschitzOnWith_equatorCoordinateExtension_nhds normal n hn hc hTube hR hreach hz
  let encode : normalHyperplane n × ℝ × ℝ → normalHyperplane n × ℝ :=
    fun p => ((1+p.2.2/R) • p.1,p.2.1)
  have he : ContDiff ℝ ∞ encode :=
    ((contDiff_const.add ((contDiff_snd.comp contDiff_snd).div_const R)).smul contDiff_fst).prodMk
      (contDiff_fst.comp contDiff_snd)
  obtain ⟨C,V,hV,hVU,hcomp⟩ := lipschitz_nhds_comp_of_contDiffAt hLip hU he.contDiffAt
  exact ⟨C,V,hV,hVU.trans hUR,hcomp⟩

include hR hreach in
theorem locallyLipschitzOn_equatorCoordinateExtension :
    LocallyLipschitzOn (thickening R (F.stereographicRim n hn))
      (F.equatorCoordinateExtension normal n hn hc hTube) := by
  intro z hz
  obtain ⟨K,U,hU,_,hLip⟩ :=
    F.exists_lipschitzOnWith_equatorCoordinateExtension_nhds normal n hn hc hTube hR hreach hz
  exact ⟨K,U,nhdsWithin_le_nhds hU,hLip⟩

include hR hreach in
theorem locallyLipschitzOn_equatorOpenCoordinateExtension :
    LocallyLipschitzOn (thickening R (F.stereographicRim n hn))
      (F.equatorOpenCoordinateExtension normal n hn hc hTube) := by
  intro z hz
  obtain ⟨K,U,hU,_,hLip⟩ :=
    F.exists_lipschitzOnWith_equatorOpenCoordinateExtension_nhds normal n hn hc hTube hR hreach hz
  exact ⟨K,U,nhdsWithin_le_nhds hU,hLip⟩


include hR in
/-- The topological rim inverse and the actual smooth ambient chart read the
same source foot. No inverse regularity is assumed in this identity. -/
theorem equatorFootParameter_eq_chart (z : thickening R (F.stereographicRim n hn)) :
    (F.equatorFootParameter n hn R z).val =
      ((F.stereographicNormalChart normal n hn hc hTube).symm
        (NearestPoint.extension (F.isCompact_stereographicRim n hn) R z.val)).1 := by
  let v := (F.equatorFootParameter n hn R z).val
  let e := F.stereographicNormalChart normal n hn hc hTube
  have hs : (v,0) ∈ e.source := ⟨mem_univ _,by constructor <;> linarith⟩
  have he : e (v,0) = NearestPoint.extension (F.isCompact_stereographicRim n hn) R z.val := by
    rw [NearestPoint.extension_of_mem _ z.property]
    change F.stereographicBoundaryParam n hn v + 0 • F.stereographicNormal normal n hn v = _
    simpa only [zero_smul,add_zero] using F.equatorFootParameter_physical n hn R z
  change v = (e.symm _).1
  rw [← he,e.left_inv hs]

include hR in
/-- On the actual tube, the ambient extension equals the literal three-coordinate
inverse used by the proved tube homeomorphism. -/
theorem equatorCoordinateExtension_eq_readout (z : thickening R (F.stereographicRim n hn)) :
    F.equatorCoordinateExtension normal n hn hc hTube z.val =
      F.equatorCoordinateReadout normal n hn R z := by
  unfold equatorCoordinateExtension equatorCoordinateKernel equatorCoordinateReadout
  dsimp only
  rw [← F.equatorFootParameter_eq_chart normal n hn hc hTube hR z]
  rw [NearestPoint.extension_of_mem _ z.property,
    ← F.equatorFootParameter_physical n hn R z]

include hR in
/-- Exact open-coordinate encoding of the actual tube inverse. -/
theorem equatorOpenCoordinateExtension_eq_readout (z : thickening R (F.stereographicRim n hn)) :
    F.equatorOpenCoordinateExtension normal n hn hc hTube z.val =
      let p := F.equatorCoordinateReadout normal n hn R z
      ((1+p.2.2/R) • p.1,p.2.1) := by
  unfold equatorOpenCoordinateExtension
  rw [F.equatorCoordinateExtension_eq_readout normal n hn hc hTube hR z]

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.NearestPoint.exists_lipschitzOnWith_extension_nhds,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorCoordinateKernel,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorCoordinateExtension,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorOpenCoordinateExtension,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffAt_equatorCoordinateKernel,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_lipschitzOnWith_equatorCoordinateExtension_nhds,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_lipschitzOnWith_equatorOpenCoordinateExtension_nhds,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.locallyLipschitzOn_equatorCoordinateExtension,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.locallyLipschitzOn_equatorOpenCoordinateExtension,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorFootParameter_eq_chart,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorCoordinateExtension_eq_readout,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorOpenCoordinateExtension_eq_readout] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
