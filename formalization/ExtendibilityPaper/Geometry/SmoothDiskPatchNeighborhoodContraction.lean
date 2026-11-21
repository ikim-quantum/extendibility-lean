import ExtendibilityPaper.Geometry.SmoothDiskPatchShrinkNeighborhood
import ExtendibilityPaper.Geometry.CompactChartBallShrink
import ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy
import ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse

/-! # Contracting a fixed neighborhood of the original hemisphere

Both signed normal and tangential coordinates contract. Consequently a single
positive metric neighborhood of the entire original closed hemisphere can be
chosen before the final desired size. The ambient motion remains supported
inside one compact part of the original normal chart.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖=1)
variable {R : ℝ} (hR : 0<R)
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

def patchContractionSupport : Set (Ambient d) :=
  F.stereographicNormalMap normal n hn ''
    CompactChartBallShrink.supportBox (E:=normalHyperplane n) R

def patchContractionDomain : Set (Ambient d) :=
  F.stereographicNormalMap normal n hn ''
    CompactChartBallShrink.shrinkNeighborhood (E:=normalHyperplane n) hR

include hR in
private theorem contractionBox_subset_source :
    CompactChartBallShrink.supportBox (E:=normalHyperplane n) R ⊆
      (F.stereographicNormalChart normal n hn hc hTube).source := by
  intro p hp
  exact ⟨mem_univ _,abs_lt.mp (CompactChartBallShrink.supportBox_subset_strip hR hp)⟩

omit [NeZero d] in
private theorem contractionNeighborhood_subset_box :
    CompactChartBallShrink.shrinkNeighborhood (E:=normalHyperplane n) hR ⊆
      CompactChartBallShrink.supportBox R := by
  intro p hp
  by_contra h
  have hl := CompactChartBallShrink.coordinate_norm_large_of_not_mem hR h
  have hs : ‖CompactChartBallShrink.coordinateEquiv hR p‖<1 := mem_ball_zero_iff.mp hp
  linarith

theorem isCompact_patchContractionSupport :
    IsCompact (F.patchContractionSupport normal n hn (R:=R)) :=
  CompactChartBallShrink.isCompact_supportBox.image
    (F.contDiff_stereographicNormalMap normal n hn).continuous

include hc hTube in
theorem isOpen_patchContractionDomain :
    IsOpen (F.patchContractionDomain normal n hn hR) :=
  (F.stereographicNormalChart normal n hn hc hTube).isOpen_image_of_subset_source
    (CompactChartBallShrink.isOpen_shrinkNeighborhood hR)
    ((contractionNeighborhood_subset_box n hR).trans
      (F.contractionBox_subset_source normal n hn hR hc hTube))

theorem hemisphere_subset_patchContractionDomain :
    F.boundaryMap '' {x : Boundary d | 0≤⟪n,x.val⟫_ℝ} ⊆
      F.patchContractionDomain normal n hn hR := by
  rw [← F.image_stereographicBoundaryParam_closedBall n hn]
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨(v,0),CompactChartBallShrink.centralDisk_subset_shrinkNeighborhood hR
    ⟨hv,rfl⟩,by simp only [stereographicNormalMap,zero_smul,add_zero]⟩

include hc hTube in
/-- The whole metric neighborhood is chosen independently of any final
shrink factor or desired final diameter. -/
theorem exists_fixed_patchContraction_neighborhood :
    ∃ δ : ℝ, 0<δ ∧
      cthickening δ (F.boundaryMap '' {x : Boundary d | 0≤⟪n,x.val⟫_ℝ}) ⊆
        F.patchContractionDomain normal n hn hR :=
  (F.isCompact_hemispherePatch n hn).exists_cthickening_subset_open
    (F.isOpen_patchContractionDomain normal n hn hR hc hTube)
    (F.hemisphere_subset_patchContractionDomain normal n hn hR)

variable {k : ℝ} (hk : 0<k) (hk1 : k≤1)

def patchContraction : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞ :=
  SmoothChartSupportedMotion.ambientDiffeomorph
    (F.stereographicNormalChart normal n hn hc hTube)
    (CompactChartBallShrink.diffeomorph (E:=normalHyperplane n) hR hk hk1)
    CompactChartBallShrink.isCompact_supportBox
    (F.contractionBox_subset_source normal n hn hR hc hTube)
    (fun _ hp => CompactChartBallShrink.diffeomorph_fixed hR hk hk1 hp)
    (F.contDiff_stereographicNormalMap normal n hn).contDiffOn
    (F.contDiffOn_stereographicNormalChart_symm normal n hn hc hTube)

theorem patchContraction_apply_normalCoordinates (p : normalHyperplane n × ℝ)
    (hp : |p.2|<R) :
    F.patchContraction normal n hn hR hc hTube hk hk1
        (F.stereographicNormalMap normal n hn p) =
      F.stereographicNormalMap normal n hn
        (CompactChartBallShrink.diffeomorph hR hk hk1 p) :=
  SmoothChartSupportedMotion.ambientDiffeomorph_apply _ _ _ _ _ _ _
    (show p∈univ ×ˢ Ioo (-R) R from ⟨mem_univ _,abs_lt.mp hp⟩)

theorem patchContraction_apply_small (p : normalHyperplane n × ℝ)
    (hp : p∈CompactChartBallShrink.shrinkNeighborhood hR) :
    F.patchContraction normal n hn hR hc hTube hk hk1
        (F.stereographicNormalMap normal n hn p) =
      F.stereographicNormalMap normal n hn (k • p) := by
  have hs := F.contractionBox_subset_source normal n hn hR hc hTube
    (contractionNeighborhood_subset_box n hR hp)
  change SmoothChartSupportedMotion.ambientDiffeomorph _ _ _ _ _ _ _
    ((F.stereographicNormalChart normal n hn hc hTube) p) = _
  rw [SmoothChartSupportedMotion.ambientDiffeomorph_apply _ _ _ _ _ _ _ hs,
    CompactChartBallShrink.diffeomorph_small hR hk hk1 (mem_ball_zero_iff.mp hp).le]
  rfl

theorem patchContraction_fixed {z : Ambient d}
    (hz : z∉F.patchContractionSupport normal n hn (R:=R)) :
    F.patchContraction normal n hn hR hc hTube hk hk1 z=z :=
  SmoothChartSupportedMotion.ambientDiffeomorph_fixed _ _ _ _ _ _ _ hz

/-- The same open physical neighborhood can be made arbitrarily small. -/
theorem exists_small_patchContraction {ε : ℝ} (hε : 0<ε) :
    ∃ (k : ℝ) (hk : 0<k) (hk1 : k≤1),
      F.patchContraction normal n hn hR hc hTube hk hk1 ''
          F.patchContractionDomain normal n hn hR ⊆
        ball (F.stereographicBoundaryParam n hn 0) ε := by
  obtain ⟨η,hη,hmap⟩ := Metric.continuousAt_iff.mp
    (F.contDiff_stereographicNormalMap normal n hn).continuous.continuousAt ε hε
  obtain ⟨k,hk,hk1,hsmall⟩ :=
    CompactChartBallShrink.exists_small_dilation (E:=normalHyperplane n) hR hη
  refine ⟨k,hk,hk1,?_⟩
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  rw [F.patchContraction_apply_small normal n hn hR hc hTube hk hk1 p hp]
  have hnear : dist (k • p) 0<η := by simpa only [dist_zero_right] using hsmall p hp
  have hm := hmap hnear
  simpa only [stereographicNormalMap,Prod.fst_zero,Prod.snd_zero,zero_smul,add_zero,mem_ball] using hm

open CompactFiberShrinkIsotopy

def patchContractionIsotopy (u : ℝ) :
    Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞ :=
  F.patchContraction normal n hn hR hc hTube (factor_pos hk hk1 u) (factor_le_one hk1 u)

theorem contDiff_patchContractionIsotopy :
    ContDiff ℝ ∞ (fun p : ℝ×Ambient d =>
      F.patchContractionIsotopy normal n hn hR hc hTube hk hk1 p.1 p.2) := by
  apply SmoothChartSupportedMotion.contDiff_ambientDiffeomorph_family
    (F.stereographicNormalChart normal n hn hc hTube)
    CompactChartBallShrink.isCompact_supportBox
    (F.contractionBox_subset_source normal n hn hR hc hTube)
    (F.contDiff_stereographicNormalMap normal n hn).contDiffOn
    (F.contDiffOn_stereographicNormalChart_symm normal n hn hc hTube)
    (fun u => CompactChartBallShrink.diffeomorph (E:=normalHyperplane n)
      hR (factor_pos hk hk1 u) (factor_le_one hk1 u))
    (fun u _ hp => CompactChartBallShrink.diffeomorph_fixed
      hR (factor_pos hk hk1 u) (factor_le_one hk1 u) hp)
  have hm := (CompactChartBallShrink.contDiff_shrinkMap_joint (E:=normalHyperplane n) hR).comp
    (((contDiff_factor k).comp contDiff_fst).prodMk contDiff_snd)
  simpa only [CompactChartBallShrink.diffeomorph_apply,Function.comp_def] using hm

theorem contDiff_patchContractionIsotopy_symm :
    ContDiff ℝ ∞ (fun p : ℝ×Ambient d =>
      (F.patchContractionIsotopy normal n hn hR hc hTube hk hk1 p.1).symm p.2) :=
  SmoothDiffeomorphFamilyInverse.contDiff_inverse_family
    (F.patchContractionIsotopy normal n hn hR hc hTube hk hk1)
    (F.contDiff_patchContractionIsotopy normal n hn hR hc hTube hk hk1)

theorem patchContractionIsotopy_fixed (u : ℝ) {z : Ambient d}
    (hz : z∉F.patchContractionSupport normal n hn (R:=R)) :
    F.patchContractionIsotopy normal n hn hR hc hTube hk hk1 u z=z :=
  F.patchContraction_fixed normal n hn hR hc hTube
    (factor_pos hk hk1 u) (factor_le_one hk1 u) hz

@[simp] theorem patchContractionIsotopy_zero (z : Ambient d) :
    F.patchContractionIsotopy normal n hn hR hc hTube hk hk1 0 z=z := by
  by_cases hz : z∈F.patchContractionSupport normal n hn (R:=R)
  · obtain ⟨p,hp,rfl⟩ := hz
    have h := F.patchContraction_apply_normalCoordinates normal n hn hR hc hTube
      (factor_pos hk hk1 0) (factor_le_one hk1 0) p
      (CompactChartBallShrink.supportBox_subset_strip hR hp)
    have hi : CompactChartBallShrink.diffeomorph hR
        (factor_pos hk hk1 0) (factor_le_one hk1 0) p=p := by
      rw [CompactChartBallShrink.diffeomorph_apply]
      simp only [factor_zero,CompactChartBallShrink.shrinkMap,CompactRadialShrink.radialMap,
        CompactRadialShrink.coefficient,sub_self,zero_mul,add_zero,one_smul,
        ContinuousLinearEquiv.symm_apply_apply]
    rw [hi] at h
    exact h
  · exact F.patchContractionIsotopy_fixed normal n hn hR hc hTube hk hk1 0 hz

@[simp] theorem patchContractionIsotopy_one (z : Ambient d) :
    F.patchContractionIsotopy normal n hn hR hc hTube hk hk1 1 z=
      F.patchContraction normal n hn hR hc hTube hk hk1 z := by
  simp only [patchContractionIsotopy,factor_one]

include hR hc hTube in
/-- Both the positive initial neighborhood width and the outer support ball
are chosen before the requested final size. -/
theorem exists_fixed_neighborhood_contraction_isotopy (c : Ambient d) :
    ∃ δ L : ℝ, 0<δ ∧ 0<L ∧ ∀ ε : ℝ, 0<ε →
      ∃ H : ℝ → Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞,
        ContDiff ℝ ∞ (fun p : ℝ×Ambient d => H p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ×Ambient d => (H p.1).symm p.2) ∧
        (∀ z, H 0 z=z) ∧
        H 1 '' cthickening δ (F.boundaryMap '' {x : Boundary d | 0≤⟪n,x.val⟫_ℝ}) ⊆
          ball (F.stereographicBoundaryParam n hn 0) ε ∧
        (∀ u z, L≤dist z c → H u z=z) := by
  obtain ⟨δ,hδ,hδV⟩ := F.exists_fixed_patchContraction_neighborhood normal n hn hR hc hTube
  obtain ⟨L,hL,hcontain⟩ :=
    (F.isCompact_patchContractionSupport normal n hn (R:=R)).isBounded.subset_ball_lt 0 c
  refine ⟨δ,L,hδ,hL,?_⟩
  intro ε hε
  obtain ⟨k,hk,hk1,hsmall⟩ := F.exists_small_patchContraction normal n hn hR hc hTube hε
  refine ⟨F.patchContractionIsotopy normal n hn hR hc hTube hk hk1,
    F.contDiff_patchContractionIsotopy normal n hn hR hc hTube hk hk1,
    F.contDiff_patchContractionIsotopy_symm normal n hn hR hc hTube hk hk1,
    F.patchContractionIsotopy_zero normal n hn hR hc hTube hk hk1,?_,?_⟩
  · simpa only [patchContractionIsotopy_one] using (image_mono hδV).trans hsmall
  · intro u z hz
    exact F.patchContractionIsotopy_fixed normal n hn hR hc hTube hk hk1 u
      (fun hs => (not_lt_of_ge hz) (hcontain hs))

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_patchContractionSupport,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isOpen_patchContractionDomain,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.hemisphere_subset_patchContractionDomain,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_fixed_patchContraction_neighborhood,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchContraction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchContraction_apply_normalCoordinates,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchContraction_apply_small,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchContraction_fixed,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_small_patchContraction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchContractionIsotopy,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_patchContractionIsotopy,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_patchContractionIsotopy_symm,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchContractionIsotopy_fixed,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchContractionIsotopy_zero,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchContractionIsotopy_one,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_fixed_neighborhood_contraction_isotopy] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
