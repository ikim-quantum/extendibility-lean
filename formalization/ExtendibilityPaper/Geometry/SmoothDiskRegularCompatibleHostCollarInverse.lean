import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostOffsetOpen
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostOffsetSmooth
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostBoundaryChartsSmooth

/-!
# Smooth inverse of the actual compatible-host normal collar

The inverse is locally the composition of an actual source chart, a
canonical piece collar inverse, and an actual boundary chart inverse.
The theorem applies to any global partial homeomorphism agreeing with the
already constructed source-valued inward displacement on its genuine strip.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry

/-- Smooth inverse from a genuine local collar conjugacy. -/
theorem contMDiffAt_symm_of_collar_models
    {d : ℕ} [NeZero d] {N B H S : Type*}
    [TopologicalSpace N] [TopologicalSpace B] [TopologicalSpace H] [TopologicalSpace S]
    [ChartedSpace (Ambient (d-1)) N] [ChartedSpace (Ambient (d-1)) B]
    [ChartedSpace (EuclideanHalfSpace d) H] [ChartedSpace (EuclideanHalfSpace d) S]
    (j : OpenPartialHomeomorph (N × EuclideanHalfSpace 1) H)
    (e : OpenPartialHomeomorph N B)
    (c : OpenPartialHomeomorph (B × EuclideanHalfSpace 1) S)
    (h : OpenPartialHomeomorph H S)
    (heSmooth : ContMDiffOn (𝓡 (d-1)) (𝓡 (d-1)) ∞ e.symm e.target)
    (hcSmooth : ContMDiffOn (𝓡∂ d) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞ c.symm c.target)
    (hhSmooth : ContMDiffOn (𝓡∂ d) (𝓡∂ d) ∞ h h.source)
    (z : N × EuclideanHalfSpace 1) (hz : z∈j.source)
    (he : z.1∈e.source) (hh : j z∈h.source)
    (hmodel : ∀ w∈j.source, w.1∈e.source → j w∈h.source →
      (e w.1,w.2)∈c.source ∧ h (j w)=c (e w.1,w.2)) :
    ContMDiffAt (𝓡∂ d) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞ j.symm (j z) := by
  have hc := hmodel z hz he hh
  have hct : h (j z)∈c.target := hc.2 ▸ c.map_source hc.1
  have hci : c.symm (h (j z))=(e z.1,z.2) := by rw [hc.2,c.left_inv hc.1]
  have hs := (hcSmooth _ hct).contMDiffAt (c.open_target.mem_nhds hct)
  have hs' := hs.comp (j z) ((hhSmooth _ hh).contMDiffAt (h.open_source.mem_nhds hh))
  have heT : (c.symm (h (j z))).1∈e.target := by rw [hci]; exact e.map_source he
  have hfirst := ((heSmooth _ heT).contMDiffAt (e.open_target.mem_nhds heT)).comp (j z) hs'.fst
  have hformula : ContMDiffAt (𝓡∂ d) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞
      (fun y => (e.symm (c.symm (h y)).1,(c.symm (h y)).2)) (j z) :=
    hfirst.prodMk hs'.snd
  apply hformula.congr_of_eventuallyEq
  have ht : ∀ᶠ y in 𝓝 (j z), y∈j.target := j.open_target.mem_nhds (j.map_source hz)
  have hevent : ∀ᶠ y in 𝓝 (j z), (j.symm y).1∈e.source := by
    apply (j.continuousAt_symm (j.map_source hz)).fst
    simpa only [j.left_inv hz] using e.open_source.mem_nhds he
  have hhevent : ∀ᶠ y in 𝓝 (j z), y∈h.source := h.open_source.mem_nhds hh
  filter_upwards [ht,hevent,hhevent] with y hy hey hhy
  have hm := hmodel (j.symm y) (j.map_target hy) hey (by rwa [j.right_inv hy])
  have hciy : c.symm (h y)=(e (j.symm y).1,(j.symm y).2) := by
    rw [j.right_inv hy] at hm
    rw [hm.2,c.left_inv hm.1]
  rw [hciy,e.left_inv hey]

end ExtendibilityPaper.Geometry

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)
local notation "H" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha
local notation "N" => F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb
local notation "D" => F.RegularCompatibleHostOffsetDomain i htame hΓ ha haR hL hcover hmargin hb
local notation "P" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
local notation "ν" => F.regularCompatibleHostNormalValue i htame hΓ ha haR hL hcover hmargin hb
local notation "Ψ" => F.regularCompatibleHostInwardOffset i htame hΓ ha haR hL hcover hmargin hb
local notation "Φ" => F.regularCompatibleHostInwardOffsetExtension i htame hΓ ha haR hL hcover hmargin hb
local notation "S" => F.regularCompatibleHostOffsetStrip i htame hΓ ha haR hL hcover hmargin hb

private theorem inverse_contMDiffAt_of_piece
    (j : OpenPartialHomeomorph (N × EuclideanHalfSpace 1) H)
    (hjsource : j.source=S) (hj : ∀ z∈S, j z=Φ z)
    (g : Ambient d → ℝ) (hg : ContDiff ℝ ∞ g)
    (hreg : ∀ x : {z | g z=0}, 0<‖fderiv ℝ g x.val‖)
    (e : OpenPartialHomeomorph N {x | g x=0})
    (c : OpenPartialHomeomorph ({x | g x=0} × EuclideanHalfSpace 1) {x | g x≤0})
    (h : OpenPartialHomeomorph H {x | g x≤0})
    (hephys : ∀ x∈e.source, (e x).val=P x.val)
    (hnormal : ∀ x∈e.source, ν x=SmoothLevel.normal g (P x.val))
    (hcsource : ∀ x t, t.val 0<regularCompatibleTameRadius d a → (x,t)∈c.source)
    (hcphys : ∀ p∈c.source, (c p).val=p.1.val-p.2.val 0 • SmoothLevel.normal g p.1.val)
    (hhphys : ∀ x∈h.source, (h x).val=P x)
    (heSmooth : letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
      letI := SmoothLevel.levelChartedSpace hg hreg
      ContMDiffOn (𝓡 (d-1)) (𝓡 (d-1)) ∞ e.symm e.target)
    (hcSmooth : letI := SmoothLevel.levelChartedSpace hg hreg
      letI := SmoothSublevel.sublevelChartedSpace hg hreg
      ContMDiffOn (𝓡∂ d) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞ c.symm c.target)
    (z : N × EuclideanHalfSpace 1) (hz : z∈j.source)
    (he : z.1∈e.source) (hh : j z∈h.source) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    ContMDiffAt (𝓡∂ d) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞ j.symm (j z) := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := SmoothLevel.levelChartedSpace hg hreg
  let := SmoothSublevel.sublevelChartedSpace hg hreg
  have hhSmooth : ContMDiffOn (𝓡∂ d) (𝓡∂ d) ∞ h h.source := by
    have hp : ContMDiffOn (𝓡∂ d) (𝓡 d) ∞ (fun x => (h x).val) h.source :=
      (F.contMDiff_regularCompatibleHostPhysical i htame hΓ ha haR hL hcover hmargin hb).contMDiffOn.congr hhphys
    intro x hx
    exact SmoothSublevel.contMDiffWithinAt_sublevel_of_coe hg hreg (hp x hx)
  apply contMDiffAt_symm_of_collar_models j e c h heSmooth hcSmooth hhSmooth z hz he hh
  intro w hw hwe hwh
  have hwS : w∈S := hjsource ▸ hw
  have hc := hcsource (e w.1) w.2 hwS
  refine ⟨hc,Subtype.ext ?_⟩
  rw [hhphys _ hwh,hj _ hwS,
    F.regularCompatibleHostInwardOffsetExtension_physical i htame hΓ ha haR hL hcover hmargin hb _ hwS,
    hcphys _ hc,hephys _ hwe,hnormal _ hwe]

include hcover in
private theorem collarInverse_bufferedCover :
    thickening (2*a) F.image⊆ball F.outerBallCenter ((L+b)-(depth+b)) := by
  convert hcover using 1
  congr 1
  ring

include ha hcover hmargin hb in
private theorem collarInverse_outerCover : thickening (2*a) F.image⊆ball F.outerBallCenter (L+b) :=
  hcover.trans (ball_subset_ball (by linarith))

private theorem inverse_contMDiffAt_positive
    (j : OpenPartialHomeomorph (N × EuclideanHalfSpace 1) H)
    (hjsource : j.source=S) (hj : ∀ z∈S, j z=Φ z)
    (z : N × EuclideanHalfSpace 1) (hz : z∈j.source) (hzpos : 0<(j z).val.2) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    ContMDiffAt (𝓡∂ d) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞ j.symm (j z) := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  have hzS : z∈S := hjsource ▸ hz
  have hjz : j z=Ψ ⟨z,hzS⟩ := (hj _ hzS).trans
    (F.regularCompatibleHostInwardOffsetExtension_of_mem i htame hΓ ha haR hL hcover hmargin hb _ hzS)
  have hbase : 0<z.1.val.val.2 :=
    F.regularCompatibleHostOffsetBase_positive_of_target_positive i htame hΓ ha haR hL hcover hmargin hb ⟨z,hzS⟩ (by rwa [← hjz])
  let e := F.regularCompatibleHostPositiveBoundaryChart i htame hΓ ha haR hL hcover hmargin hb z.1 hbase
  let h := F.regularCompatiblePositiveSublevelChart i htame hΓ ha haR (by linarith : 0<L+b)
    (F.collarInverse_outerCover ha hcover hmargin hb)
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb)
  let := F.regularCompatibleUpperHoledSourceChartedSpace i htame hΓ ha haR (by linarith : 0<L+b)
    (F.collarInverse_bufferedCover hcover) (by linarith : a/256≤depth+b)
  let := F.regularCompatibleUpperHoledBoundaryChartedSpace i htame hΓ ha haR (by linarith : 0<L+b)
    (F.collarInverse_bufferedCover hcover) (by linarith : a/256≤depth+b)
  let cp := F.regularCompatibleUpperHoledPoint i htame hΓ ha haR (by linarith : 0<L+b)
    (F.collarInverse_bufferedCover hcover) (by linarith : a/256≤depth+b)
  apply F.inverse_contMDiffAt_of_piece i htame hΓ ha haR hL hcover hmargin hb j hjsource hj
    (F.regularCompatibleLeftDefiningFunction i a ha (L+b))
    (F.contDiff_regularCompatibleLeftDefiningFunction i a ha (L+b))
    (F.regularCompatibleLeftDefiningFunction_regular i htame hΓ ha haR (by linarith)
      (F.collarInverse_outerCover ha hcover hmargin hb)) e cp.collar.chart h
  · exact F.regularCompatibleHostPositiveBoundaryChart_physical i htame hΓ ha haR hL hcover hmargin hb z.1 hbase
  · intro x hx
    exact F.regularCompatibleHostNormalValue_eq_left i htame hΓ ha haR hL hcover hmargin hb x hx
  · intro x t ht
    rw [cp.collar.source_eq]
    exact ht
  · exact cp.collar.normal_formula
  · exact F.regularCompatiblePositiveSublevelChart_physical i htame hΓ ha haR (by linarith : 0<L+b)
      (F.collarInverse_outerCover ha hcover hmargin hb)
      (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb)
  · exact (F.regularCompatibleHostPositiveBoundaryChart_smooth i htame hΓ ha haR hL hcover hmargin hb z.1 hbase).2
  · exact cp.collar.smooth_symm
  · exact hz
  · exact hbase
  · exact hzpos

private theorem inverse_contMDiffAt_negative
    (j : OpenPartialHomeomorph (N × EuclideanHalfSpace 1) H)
    (hjsource : j.source=S) (hj : ∀ z∈S, j z=Φ z)
    (z : N × EuclideanHalfSpace 1) (hz : z∈j.source) (hzneg : (j z).val.2<0) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    ContMDiffAt (𝓡∂ d) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞ j.symm (j z) := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  have hzS : z∈S := hjsource ▸ hz
  have hjz : j z=Ψ ⟨z,hzS⟩ := (hj _ hzS).trans
    (F.regularCompatibleHostInwardOffsetExtension_of_mem i htame hΓ ha haR hL hcover hmargin hb _ hzS)
  have hbase : z.1.val.val.2<0 :=
    F.regularCompatibleHostOffsetBase_negative_of_target_negative i htame hΓ ha haR hL hcover hmargin hb ⟨z,hzS⟩ (by rwa [← hjz])
  let e := F.regularCompatibleHostNegativeBoundaryChart i htame hΓ ha haR hL hcover hmargin hb z.1 hbase
  let h := F.regularCompatibleNegativeSublevelChart i htame hΓ ha haR (by linarith : 0<L+b)
    (F.collarInverse_outerCover ha hcover hmargin hb)
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb)
  let := F.regularCompatibleLowerHoledSourceChartedSpace i htame hΓ ha haR (by linarith : 0<L+b)
    (F.collarInverse_bufferedCover hcover) (by linarith : a/256≤depth+b)
  let := F.regularCompatibleLowerHoledBoundaryChartedSpace i htame hΓ ha haR (by linarith : 0<L+b)
    (F.collarInverse_bufferedCover hcover) (by linarith : a/256≤depth+b)
  let cp := F.regularCompatibleLowerHoledPoint i htame hΓ ha haR (by linarith : 0<L+b)
    (F.collarInverse_bufferedCover hcover) (by linarith : a/256≤depth+b)
  apply F.inverse_contMDiffAt_of_piece i htame hΓ ha haR hL hcover hmargin hb j hjsource hj
    (F.regularCompatibleRightDefiningFunction i a ha (L+b))
    (F.contDiff_regularCompatibleRightDefiningFunction i a ha (L+b))
    (F.regularCompatibleRightDefiningFunction_regular i htame hΓ ha haR (by linarith)
      (F.collarInverse_outerCover ha hcover hmargin hb)) e cp.collar.chart h
  · exact F.regularCompatibleHostNegativeBoundaryChart_physical i htame hΓ ha haR hL hcover hmargin hb z.1 hbase
  · intro x hx
    exact F.regularCompatibleHostNormalValue_eq_right i htame hΓ ha haR hL hcover hmargin hb x hx
  · intro x t ht
    rw [cp.collar.source_eq]
    exact ht
  · exact cp.collar.normal_formula
  · exact F.regularCompatibleNegativeSublevelChart_physical i htame hΓ ha haR (by linarith : 0<L+b)
      (F.collarInverse_outerCover ha hcover hmargin hb)
      (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb)
  · exact (F.regularCompatibleHostNegativeBoundaryChart_smooth i htame hΓ ha haR hL hcover hmargin hb z.1 hbase).2
  · exact cp.collar.smooth_symm
  · exact hz
  · exact hbase
  · exact hzneg

private theorem inverse_contMDiffAt_exterior
    (j : OpenPartialHomeomorph (N × EuclideanHalfSpace 1) H)
    (hjsource : j.source=S) (hj : ∀ z∈S, j z=Φ z)
    (z : N × EuclideanHalfSpace 1) (hz : z∈j.source)
    (hbase : P z.1.val∉F.image) (hzt : P (j z)∉F.image) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    ContMDiffAt (𝓡∂ d) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞ j.symm (j z) := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let e := F.regularCompatibleHostExteriorBoundaryChart i htame hΓ ha haR hL hcover hmargin hb z.1 hbase
  let h := F.regularCompatibleExteriorSublevelChart i htame hΓ ha haR (by linarith : 0<L+b)
    (F.collarInverse_outerCover ha hcover hmargin hb)
  let := F.regularCompatibleCommonHoledSourceChartedSpace i htame hΓ ha haR (by linarith : 0<L+b)
    (F.collarInverse_bufferedCover hcover) (by linarith : a/256≤depth+b)
  let := F.regularCompatibleCommonHoledBoundaryChartedSpace i htame hΓ ha haR (by linarith : 0<L+b)
    (F.collarInverse_bufferedCover hcover) (by linarith : a/256≤depth+b)
  let cp := F.regularCompatibleCommonHoledPoint i htame hΓ ha haR (by linarith : 0<L+b)
    (F.collarInverse_bufferedCover hcover) (by linarith : a/256≤depth+b)
  apply F.inverse_contMDiffAt_of_piece i htame hΓ ha haR hL hcover hmargin hb j hjsource hj
    (F.regularCompatibleCommonDefiningFunction i a ha (L+b))
    (F.contDiff_regularCompatibleCommonDefiningFunction i a ha (L+b))
    (F.regularCompatibleCommonDefiningFunction_regular i htame hΓ ha haR (by linarith)
      (F.collarInverse_outerCover ha hcover hmargin hb)) e cp.collar.chart h
  · exact F.regularCompatibleHostExteriorBoundaryChart_physical i htame hΓ ha haR hL hcover hmargin hb z.1 hbase
  · intro x hx
    exact F.regularCompatibleHostNormalValue_eq_common i htame hΓ ha haR hL hcover hmargin hb x hx
  · intro x t ht
    rw [cp.collar.source_eq]
    exact ht
  · exact cp.collar.normal_formula
  · intro x _
    exact F.regularCompatibleExteriorSublevelChart_physical i htame hΓ ha haR (by linarith : 0<L+b)
      (F.collarInverse_outerCover ha hcover hmargin hb) x
  · exact (F.regularCompatibleHostExteriorBoundaryChart_smooth i htame hΓ ha haR hL hcover hmargin hb z.1 hbase).2
  · exact cp.collar.smooth_symm
  · exact hz
  · exact hbase
  · exact hzt

/-- Every genuine global chart with the actual inward-offset formula has a
smooth inverse on its target.  Smooth inverse regularity is proved from the
three concrete canonical collars, not assumed in the global chart. -/
theorem contMDiffOn_regularCompatibleHostCollarInverse
    (j : OpenPartialHomeomorph (N × EuclideanHalfSpace 1) H)
    (hjsource : j.source=S) (hj : ∀ z∈S, j z=Φ z) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    ContMDiffOn (𝓡∂ d) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞ j.symm j.target := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  intro y hy
  have hz : j.symm y∈j.source := j.map_target hy
  suffices ContMDiffAt (𝓡∂ d) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞ j.symm (j (j.symm y)) by
    rw [j.right_inv hy] at this
    exact this.contMDiffWithinAt
  rcases lt_trichotomy 0 (j (j.symm y)).val.2 with hp | he | hn
  · exact F.inverse_contMDiffAt_positive i htame hΓ ha haR hL hcover hmargin hb j hjsource hj _ hz hp
  · have hzS : j.symm y∈S := hjsource ▸ hz
    have hjz : j (j.symm y)=Ψ ⟨j.symm y,hzS⟩ := (hj _ hzS).trans
      (F.regularCompatibleHostInwardOffsetExtension_of_mem i htame hΓ ha haR hL hcover hmargin hb _ hzS)
    have hx := F.regularCompatibleHostOffset_exterior_of_target_zero i htame hΓ ha haR hL hcover hmargin hb
      ⟨j.symm y,hzS⟩ (by rw [← hjz]; exact he.symm)
    exact F.inverse_contMDiffAt_exterior i htame hΓ ha haR hL hcover hmargin hb j hjsource hj _ hz hx.1
      (by rw [hjz]; exact hx.2)
  · exact F.inverse_contMDiffAt_negative i htame hΓ ha haR hL hcover hmargin hb j hjsource hj _ hz hn

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.contMDiffAt_symm_of_collar_models,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contMDiffOn_regularCompatibleHostCollarInverse] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
