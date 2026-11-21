import ExtendibilityPaper.Geometry.RawFamilyLocalNormalLiftSmooth
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Full-rank material immersions determine the smooth structure on each
continuously selected sheet, including at genuine material boundary points. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
section Parametric
variable {d : ℕ} [NeZero d]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- A continuous lift of an actually smooth physical map through a
full-dimensional material immersion is smooth on the original source. -/
theorem smooth_parameter_lift (g : ImmersedRegion d M N) {L : X → M} (hc : Continuous L)
    (hs : ContMDiff I (𝓡 d) ∞ (g.map ∘ L)) : ContMDiff I (𝓡∂ d) ∞ L := by
  intro x
  let e := extChartAt I x
  let b := extChartAt (𝓡∂ d) (L x)
  let T := L ⁻¹' b.source
  have hT : IsOpen T := (isOpen_extChartAt_source _).preimage hc
  let D := e.target ∩ e.symm ⁻¹' T
  have hd : UniqueDiffOn ℝ D := hT.uniqueMDiffOn.uniqueDiffOn_target_inter x
  have hem : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm D :=
    (contMDiffOn_extChartAt_symm (I:=I) (n:=∞) x).mono inter_subset_left
  have hgc : ContDiffOn ℝ ∞ (g.map ∘ b.symm) b.target :=
    (g.map.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I:=(𝓡∂ d)) (n:=∞) (L x))).contDiffOn
  have hinv (z : Ambient d) (hz : z∈b.target) :
      ∃ A : Ambient d ≃L[ℝ] Ambient d, HasFDerivWithinAt (g.map ∘ b.symm) A.toContinuousLinearMap b.target z := by
    obtain ⟨DB,hB⟩ := isInvertible_mfderivWithin_extChartAt_symm (I:=(𝓡∂ d)) hz
    let DG := (LinearEquiv.ofInjectiveEndo (mfderiv (𝓡∂ d) (𝓡 d) g.map (b.symm z)).toLinearMap
      (g.differential_injective _)).toContinuousLinearEquiv
    refine ⟨DB.trans DG,?_⟩
    have hb := (mdifferentiableWithinAt_extChartAt_symm (I:=(𝓡∂ d)) hz).hasMFDerivWithinAt
    rw [←hB] at hb
    exact ((g.map.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt z
      (hb.mono (extChartAt_target_subset_range _))).hasFDerivWithinAt
  let J := b ∘ L ∘ e.symm
  have hLc : ContinuousOn (L ∘ e.symm) D := hc.comp_continuousOn hem.continuousOn
  have hj : ContinuousOn J D := (continuousOn_extChartAt (I:=(𝓡∂ d)) (L x)).comp hLc (fun y hy => hy.2)
  have hjm : MapsTo J D b.target := fun y hy => b.map_source hy.2
  have hh := (hs.comp_contMDiffOn hem).contDiffOn
  have hJ := contDiffOn_lift_of_continuous (uniqueDiffOn_extChartAt_target (L x)) hd hgc hh hj hjm
    (fun y hy => by change g.map (b.symm (b (L (e.symm y))))=g.map (L (e.symm y)); rw [b.left_inv hy.2]) hinv
  rw [contMDiffAt_iff]
  refine ⟨hc.continuousAt,?_⟩
  have hxT : x∈T := mem_extChartAt_source _
  have hxe : e x∈D := ⟨mem_extChartAt_target _,by simpa only [mem_preimage,e,extChartAt_to_inv] using hxT⟩
  apply (hJ (e x) hxe).mono_of_mem_nhdsWithin
  apply inter_mem (extChartAt_target_mem_nhdsWithin x)
  exact mem_nhdsWithin_of_mem_nhds ((continuousAt_extChartAt_symm (I:=I) x).preimage_mem_nhds
    (by rw [extChartAt_to_inv]; exact hT.mem_nhds hxT))

end Parametric

variable {d : ℕ} [NeZero d]
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [IsManifold (𝓡∂ d) ∞ M']
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']

/-- A continuous lift of an actually smooth physical map through a
full-dimensional material immersion is smooth on the original source. -/
theorem smooth_material_lift (g : ImmersedRegion d M N) {L : M' → M} (hc : Continuous L)
    (hs : ContMDiff (𝓡∂ d) (𝓡 d) ∞ (g.map ∘ L)) : ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ L :=
  smooth_parameter_lift (𝓡∂ d) g hc hs

/-- A sheet-preserving physical homeomorphism of two genuine immersed
material regions is automatically a diffeomorphism, with smooth inverse. -/
theorem material_diffeomorph_of_homeomorph (f : ImmersedRegion d M N) (g : ImmersedRegion d M' N')
    (e : M ≃ₜ M') (he : ∀ x, g.map (e x)=f.map x) :
    ∃ A : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞, ∀ x, A x=e x := by
  have hf : (g.map ∘ e : M → Ambient d)=f.map := funext he
  have hg : (f.map ∘ e.symm : M' → Ambient d)=g.map := funext (fun x => by simpa using (he (e.symm x)).symm)
  refine ⟨{ toEquiv := e.toEquiv
            contMDiff_toFun := smooth_material_lift g e.continuous (hf ▸ f.map.contMDiff)
            contMDiff_invFun := smooth_material_lift f e.symm.continuous (hg ▸ g.map.contMDiff) }, fun _ => rfl⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
