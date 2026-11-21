import ExtendibilityPaper.SectionNine.MergingTrenchSupport
import ExtendibilityPaper.SectionNine.MergingRoundedTrench
import ExtendibilityPaper.SectionNine.MergingSmoothRimDistance
import ExtendibilityPaper.SectionNine.BridgeFrameOneSidedLevel
import ExtendibilityPaper.Geometry.SmoothLevelManifold
import ExtendibilityPaper.Geometry.SmoothLevelGerm

/-!
# The rounded trench patch of a latitude rim is a smooth hypersurface

For the physical latitude rim with reach `s`, the trench function and the
rounded trench function are `C∞` on the open tube of radius `s` about the
rim. The closed rounded patch is compact and lies inside that tube, so the
rounded function agrees near it with one globally `C∞` function. That
function vanishes on the patch with gradient at least one third, every point
of the patch has a flattening chart with `C∞` inverse in which the patch is a
coordinate hyperplane, and its normal offset is injective to depth `c·a/400`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology
open scoped InnerProductSpace ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (ν : F.toImmersedRegion.UnitNormal)
variable {s : ℝ} (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

/-- The rounded patch together with its edge at distance `3a/4` from the rim. -/
def roundedTrenchClosedPatch (rim : Set (Ambient d)) (a c : ℝ) : Set (Ambient d) :=
  cthickening (3*a/4) rim ∩ roundedTrench F ν tube rim a c ⁻¹' {0}

theorem roundedTrenchPatch_subset_closed {rim : Set (Ambient d)} (hne : rim.Nonempty) (a c : ℝ) :
    roundedTrenchPatch F ν tube rim a c ⊆ roundedTrenchClosedPatch F ν tube rim a c :=
  fun _ hx => ⟨thickening_subset_cthickening _ _ ((mem_thickening_iff_infDist_lt hne).mpr hx.2),
    hx.1⟩

theorem isCompact_roundedTrenchClosedPatch {rim : Set (Ambient d)} (hc : IsCompact rim)
    {a c : ℝ} (hcont : ContinuousOn (roundedTrench F ν tube rim a c) (cthickening (3*a/4) rim)) :
    IsCompact (roundedTrenchClosedPatch F ν tube rim a c) :=
  hc.cthickening.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_cthickening isClosed_singleton) inter_subset_left

/-! ### Smoothness on the tube of the physical rim -/

variable (i : Fin d) (u : Bool) (curv : F.toImmersedRegion.CurvatureBound ν s)

include curv in
/-- The trench function of a latitude rim is `C∞` on the open tube of radius
equal to the reach. -/
theorem contDiffOn_trenchFunction_rim (hs : 0 < s)
    (hΓ : HasReach (F.boundaryMap '' rim i u) s) (a : ℝ) :
    ContDiffOn ℝ ∞ (trenchFunction F ν tube (F.boundaryMap '' rim i u) a)
      (thickening s (F.boundaryMap '' rim i u)) := by
  have hheight : ContDiffOn ℝ ∞ (F.signedNormalHeight ν tube)
      (thickening s (F.boundaryMap '' rim i u)) := fun x hx =>
    (F.contDiffAt_signedNormalHeight ν tube curv
      (thickening_subset_of_subset s (image_subset_range _ _) hx)).contDiffWithinAt
  exact ((contDiffOn_rim_infDist_sq F i u ν tube curv hs hΓ).sub
    (contDiffOn_const.mul hheight)).add contDiffOn_const

include curv in
/-- The rounded trench function of a latitude rim is `C∞` on the same tube. -/
theorem contDiffOn_roundedTrench_rim (hs : 0 < s)
    (hΓ : HasReach (F.boundaryMap '' rim i u) s) (a c : ℝ) :
    ContDiffOn ℝ ∞ (roundedTrench F ν tube (F.boundaryMap '' rim i u) a c)
      (thickening s (F.boundaryMap '' rim i u)) := by
  have hheight : ContDiffOn ℝ ∞ (F.signedNormalHeight ν tube)
      (thickening s (F.boundaryMap '' rim i u)) := fun x hx =>
    (F.contDiffAt_signedNormalHeight ν tube curv
      (thickening_subset_of_subset s (image_subset_range _ _) hx)).contDiffWithinAt
  have htop : ContDiffOn ℝ ∞ (seamTop F ν tube a) (thickening s (F.boundaryMap '' rim i u)) :=
    hheight.sub contDiffOn_const
  have hwall : ContDiffOn ℝ ∞ (seamWall F ν tube (F.boundaryMap '' rim i u) a)
      (thickening s (F.boundaryMap '' rim i u)) :=
    (contDiffOn_const.sub (contDiffOn_trenchFunction_rim F ν tube i u curv hs hΓ a)).div_const a
  exact (contDiff_smoothMax (c*a)).comp_contDiffOn (htop.prodMk hwall)

include curv in
/-- A single globally `C∞` function agrees with the rounded trench function
on a neighborhood of the compact closed patch. -/
theorem exists_smooth_roundedTrench {a : ℝ} (ha : 0 < a) (has : a ≤ s/4)
    (hΓ : HasReach (F.boundaryMap '' rim i u) s) (c : ℝ) :
    ∃ G : Ambient d → ℝ, ContDiff ℝ ∞ G ∧
      G =ᶠ[𝓝ˢ (roundedTrenchClosedPatch F ν tube (F.boundaryMap '' rim i u) a c)]
        roundedTrench F ν tube (F.boundaryMap '' rim i u) a c := by
  have hs : 0 < s := by linarith
  have hsmooth := contDiffOn_roundedTrench_rim F ν tube i u curv hs hΓ a c
  have hsub : cthickening (3*a/4) (F.boundaryMap '' rim i u) ⊆
      thickening s (F.boundaryMap '' rim i u) :=
    cthickening_subset_thickening' hs (by linarith) _
  exact BridgeFrame.compact_extension_on_open isOpen_thickening
    (isCompact_roundedTrenchClosedPatch F ν tube (isCompact_rimImage F i u)
      (hsmooth.continuousOn.mono hsub))
    (inter_subset_left.trans hsub) hsmooth

/-! ### The hypersurface structure of the patch -/

section Defining

variable {rim : Set (Ambient d)} {a c : ℝ} {G : Ambient d → ℝ}

/-- A function agreeing with the rounded function near the closed patch has
the same germ at every point of the patch. -/
theorem roundedTrench_germ (hne : rim.Nonempty)
    (hG : G =ᶠ[𝓝ˢ (roundedTrenchClosedPatch F ν tube rim a c)] roundedTrench F ν tube rim a c)
    {x : Ambient d} (hx : x ∈ roundedTrenchPatch F ν tube rim a c) :
    G =ᶠ[𝓝 x] roundedTrench F ν tube rim a c :=
  hG.filter_mono (nhds_le_nhdsSet (roundedTrenchPatch_subset_closed F ν tube hne a c hx))

/-- The defining function vanishes on the patch with gradient at least one
third. -/
theorem roundedTrench_defining_gradient (hcompact : IsCompact rim) (hne : rim.Nonempty)
    (hsub : rim ⊆ range F.boundaryMap) (reach : HasReach rim s)
    (curv : F.toImmersedRegion.CurvatureBound ν s) (ha : 0 < a) (hs : a ≤ s/4)
    (hc0 : 0 < c) (hc1 : c ≤ 1/32)
    (hG : G =ᶠ[𝓝ˢ (roundedTrenchClosedPatch F ν tube rim a c)] roundedTrench F ν tube rim a c)
    {x : Ambient d} (hx : x ∈ roundedTrenchPatch F ν tube rim a c) :
    G x = 0 ∧ 1/3 ≤ ‖fderiv ℝ G x‖ := by
  have hgerm := roundedTrench_germ F ν tube hne hG hx
  refine ⟨hgerm.self_of_nhds.trans hx.1,?_⟩
  rw [hgerm.fderiv_eq]
  exact rounded_trench_gradient F ν tube hcompact hne hsub reach curv ha hs hc0 hc1 hx

/-- Each point of the patch has an ambient flattening chart, `C∞` with `C∞`
inverse on its open target, in which the patch is the hyperplane where the
last coordinate vanishes. -/
theorem roundedTrenchPatch_flattening (hcompact : IsCompact rim) (hne : rim.Nonempty)
    (hsub : rim ⊆ range F.boundaryMap) (reach : HasReach rim s)
    (curv : F.toImmersedRegion.CurvatureBound ν s) (ha : 0 < a) (hs : a ≤ s/4)
    (hc0 : 0 < c) (hc1 : c ≤ 1/32) (hGs : ContDiff ℝ ∞ G)
    (hG : G =ᶠ[𝓝ˢ (roundedTrenchClosedPatch F ν tube rim a c)] roundedTrench F ν tube rim a c)
    {x : Ambient d} (hx : x ∈ roundedTrenchPatch F ν tube rim a c) :
    ∃ e : OpenPartialHomeomorph (Ambient d) (normalHyperplane (SmoothLevel.normal G x) × ℝ),
      x ∈ e.source ∧ e x = 0 ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ z ∈ e.source, (z ∈ roundedTrenchPatch F ν tube rim a c ↔ (e z).2 = 0) := by
  obtain ⟨hzero,hgrad⟩ := roundedTrench_defining_gradient F ν tube hcompact hne hsub reach curv
    ha hs hc0 hc1 hG hx
  have hpos : 0 < ‖fderiv ℝ G x‖ := lt_of_lt_of_le (by norm_num) hgrad
  obtain ⟨e,hxe,hex,hform,hsmooth,hinv⟩ := SmoothLevel.exists_smooth_level_flattening hGs hpos
  have hnear : ∀ᶠ z in 𝓝 x, G z = roundedTrench F ν tube rim a c z ∧ infDist z rim < 3*a/4 :=
    (roundedTrench_germ F ν tube hne hG hx).and
      ((continuous_infDist_pt rim).continuousAt.eventually (eventually_lt_nhds hx.2))
  obtain ⟨W,hW,hWopen,hxW⟩ := _root_.eventually_nhds_iff.mp hnear
  have hsource : (e.restr W).source = e.source ∩ W := e.restr_source' W hWopen
  have htarget : (e.restr W).target ⊆ e.target := by
    intro y hy
    have hmem := (e.restr W).map_target hy
    rw [hsource] at hmem
    have hright : e (e.symm y) = y := (e.restr W).right_inv hy
    exact hright ▸ e.map_source hmem.1
  refine ⟨e.restr W,?_,hex,hsmooth.contDiffOn,hinv.mono htarget,?_⟩
  · rw [hsource]
    exact ⟨hxe,hxW⟩
  · intro z hz
    rw [hsource] at hz
    obtain ⟨hGz,hclose⟩ := hW z hz.2
    have hlast : ((e.restr W) z).2 = (G z - G x)/‖fderiv ℝ G x‖ := by
      change (e z).2 = _
      rw [hform z]
    rw [hlast,hzero,sub_zero,div_eq_zero_iff]
    constructor
    · intro hzp
      exact Or.inl (hGz.trans hzp.1)
    · rintro (h | h)
      · exact ⟨hGz.symm.trans h,hclose⟩
      · exact absurd h hpos.ne'

/-- The normal offset of the smooth defining function is injective on the
patch through depth `c·a/400`. -/
theorem roundedTrench_defining_tube_injective (hcompact : IsCompact rim) (hne : rim.Nonempty)
    (hsub : rim ⊆ range F.boundaryMap) (reach : HasReach rim s)
    (curv : F.toImmersedRegion.CurvatureBound ν s) (ha : 0 < a) (hs : a ≤ s/4)
    (hc0 : 0 < c) (hc1 : c ≤ 1/32)
    (hG : G =ᶠ[𝓝ˢ (roundedTrenchClosedPatch F ν tube rim a c)] roundedTrench F ν tube rim a c) :
    InjOn (fun v : Ambient d × ℝ => v.1 + v.2 • SmoothLevel.normal G v.1)
      (roundedTrenchPatch F ν tube rim a c ×ˢ Ioo (-(c*a/400)) (c*a/400)) := by
  apply (rounded_trench_tube_injective F ν tube hcompact hne hsub reach curv ha hs hc0 hc1).congr
  intro v hv
  change v.1 + v.2 • SmoothLevel.normal (roundedTrench F ν tube rim a c) v.1 =
    v.1 + v.2 • SmoothLevel.normal G v.1
  rw [SmoothLevel.normal_eq_of_eventuallyEq (roundedTrench_germ F ν tube hne hG hv.1)]

end Defining

include curv in
/-- The physical rounded patch of a latitude rim is a smooth hypersurface:
it is cut out, near its compact closure, by one globally `C∞` function with
gradient at least one third; it has `C∞` flattening charts; and its normal
offset is injective through depth `c·a/400`. -/
theorem roundedTrenchPatch_smooth_hypersurface {a c : ℝ} (ha : 0 < a) (has : a ≤ s/4)
    (hc0 : 0 < c) (hc1 : c ≤ 1/32) (hne : (F.boundaryMap '' rim i u).Nonempty)
    (hΓ : HasReach (F.boundaryMap '' rim i u) s) :
    ∃ G : Ambient d → ℝ, ContDiff ℝ ∞ G ∧
      G =ᶠ[𝓝ˢ (roundedTrenchClosedPatch F ν tube (F.boundaryMap '' rim i u) a c)]
        roundedTrench F ν tube (F.boundaryMap '' rim i u) a c ∧
      (∀ x ∈ roundedTrenchPatch F ν tube (F.boundaryMap '' rim i u) a c,
        G x = 0 ∧ 1/3 ≤ ‖fderiv ℝ G x‖ ∧
        ∃ e : OpenPartialHomeomorph (Ambient d) (normalHyperplane (SmoothLevel.normal G x) × ℝ),
          x ∈ e.source ∧ e x = 0 ∧ ContDiffOn ℝ ∞ e e.source ∧
          ContDiffOn ℝ ∞ e.symm e.target ∧
          ∀ z ∈ e.source,
            (z ∈ roundedTrenchPatch F ν tube (F.boundaryMap '' rim i u) a c ↔ (e z).2 = 0)) ∧
      InjOn (fun v : Ambient d × ℝ => v.1 + v.2 • SmoothLevel.normal G v.1)
        (roundedTrenchPatch F ν tube (F.boundaryMap '' rim i u) a c ×ˢ
          Ioo (-(c*a/400)) (c*a/400)) := by
  obtain ⟨G,hGs,hG⟩ := exists_smooth_roundedTrench F ν tube i u curv ha has hΓ c
  have hK := isCompact_rimImage F i u
  have hsub : F.boundaryMap '' rim i u ⊆ range F.boundaryMap := image_subset_range _ _
  refine ⟨G,hGs,hG,fun x hx => ?_,
    roundedTrench_defining_tube_injective F ν tube hK hne hsub hΓ curv ha has hc0 hc1 hG⟩
  obtain ⟨hzero,hgrad⟩ := roundedTrench_defining_gradient F ν tube hK hne hsub hΓ curv ha has
    hc0 hc1 hG hx
  exact ⟨hzero,hgrad,
    roundedTrenchPatch_flattening F ν tube hK hne hsub hΓ curv ha has hc0 hc1 hGs hG hx⟩

/-- In dimension at least two each latitude rim is nonempty. -/
theorem rimImage_nonempty (hd : 2 ≤ d) : (F.boundaryMap '' rim i u).Nonempty :=
  physical_rim_nonempty F i hd u

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.contDiffOn_trenchFunction_rim,
      ``ExtendibilityPaper.SectionNine.StandardMerging.contDiffOn_roundedTrench_rim,
      ``ExtendibilityPaper.SectionNine.StandardMerging.exists_smooth_roundedTrench,
      ``ExtendibilityPaper.SectionNine.StandardMerging.roundedTrench_defining_gradient,
      ``ExtendibilityPaper.SectionNine.StandardMerging.roundedTrenchPatch_flattening,
      ``ExtendibilityPaper.SectionNine.StandardMerging.roundedTrench_defining_tube_injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.roundedTrenchPatch_smooth_hypersurface,
      ``ExtendibilityPaper.SectionNine.StandardMerging.rimImage_nonempty] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
