import ExtendibilityPaper.SectionEight.GluedAtlas
import ExtendibilityPaper.Geometry.RawNormalTubeSmoothInverse
import ExtendibilityPaper.Geometry.ProductHalfSpaceModel
import ExtendibilityPaper.Geometry.WorkingCollarInwardSmooth

/-! Construct the physical halfspace charts of an arbitrary tame parent
from its smooth immersion in the interior and its genuine inward normal
coordinates along the boundary. -/
noncomputable section
set_option maxHeartbeats 900000
namespace ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.ImmersedRegion Geometry.WorkingCollar
open Geometry.ImmersedHalfSpaceAtlas Geometry.ProductHalfSpaceModel
open scoped Manifold ContDiff

variable {d : ℕ} [NeZero d] {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S] [IsManifold (𝓡 (d-1)) ∞ S]
  [CompactSpace S] [T2Space S] {f : ImmersedRegion d M S} {n : f.UnitNormal} {R : ℝ}

private def invertDepth (s : OpenPartialHomeomorph (S × ℝ) (Ambient d)) (z : Ambient d) : S × ℝ :=
  ((s.symm z).1,-(s.symm z).2)

private theorem inverseDepth_smooth (hc : f.CurvatureBound n R) (hR : 0 < R)
    (s : OpenPartialHomeomorph (S × ℝ) (Ambient d)) (he : EqOn (normalTube f n) s s.source)
    {z : Ambient d} (hz : z ∈ s.target) (hdepth : |(s.symm z).2| < R) :
    ContMDiffAt (𝓡 d) ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) ∞ (invertDepth s) z := by
  apply ContMDiffWithinAt.contMDiffAt _ (s.open_target.mem_nhds hz)
  apply contMDiffWithinAt_signedNormalTube_lift (h := id) hc hR hz
  · exact (s.continuousOn_symm z hz).fst.prodMk (s.continuousOn_symm z hz).snd.neg
  · simpa [invertDepth] using hdepth
  · exact contMDiffWithinAt_id
  · intro w hw
    change f.boundaryMap (s.symm w).1 - (-(s.symm w).2) • n.map (s.symm w).1 = w
    rw [neg_smul, sub_neg_eq_add]
    exact (he (s.map_target hw)).trans (s.right_inv hw)

private theorem model_coordinates (y : EuclideanHalfSpace d) :
    (ambientEquiv d).symm y.val = (((modelHomeomorph d).symm y).1, ((modelHomeomorph d).symm y).2.val) := by
  apply (ambientEquiv d).injective
  rw [(ambientEquiv d).apply_symm_apply]
  exact ((modelHomeomorph_forward d ((modelHomeomorph d).symm y)).symm.trans
    (congrArg (fun z : EuclideanHalfSpace d => z.val) ((modelHomeomorph d).apply_symm_apply y))).symm

private theorem model_depth (y : Ambient (d-1) × EuclideanHalfSpace 1) :
    ((modelHomeomorph d) y).val 0 = y.2.val 0 := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ _ => rfl

theorem parent_boundary_halfspace_chart (u : f.InnerNormalCollar n R) (hc : f.CurvatureBound n R)
    (hR : 0 < R) (z : S) :
    ∃ C : ChartData f.map, f.boundary.inclusion z ∈ C.chart.source ∧
      (C.chart (f.boundary.inclusion z)).val 0 = 0 := by
  let x := f.boundary.inclusion z
  let B := chartAt (Ambient (d-1)) z
  obtain ⟨s,hs,he⟩ := normalTube_physical_chart hc hR z 0 (by simpa using hR)
  let signed : S × EuclideanHalfSpace 1 → S × ℝ := fun p => (p.1,-p.2.val 0)
  have hsigned : Continuous signed := continuous_fst.prodMk
    (((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)).neg)
  let U := u.chart.target ∩ u.chart.symm ⁻¹' (signed ⁻¹' s.source)
  have hU : IsOpen U := u.chart.continuousOn_symm.isOpen_inter_preimage u.chart.open_target
    (s.open_source.preimage hsigned)
  let P := B.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))
  let m := modelHomeomorph d
  let c := (u.chart.symm.trans (P.trans m.toOpenPartialHomeomorph)).restrOpen U hU
  have hzero : (z,0) ∈ u.chart.source := by rw [u.source_eq]; exact hR
  have hux : u.chart.symm x = (z,0) := by rw [show x = u.chart (z,0) from (u.boundary_eq z).symm,u.chart.left_inv hzero]
  have hx : x ∈ c.source := by
    have ht : x ∈ u.chart.target := by rw [show x = u.chart (z,0) from (u.boundary_eq z).symm]; exact u.chart.map_source hzero
    refine ⟨⟨ht,⟨⟨?_,mem_univ _⟩,mem_univ _⟩⟩,ht,?_⟩
    · change (u.chart.symm x).1 ∈ B.source
      rw [hux]; exact mem_chart_source _ _
    · change signed (u.chart.symm x) ∈ s.source
      rw [hux]
      change (z, -(0 : ℝ)) ∈ s.source
      simpa using hs
  let V := ambientEquiv d
  let forward : Ambient d → Ambient d := fun w =>
    V (B (invertDepth s w).1, InwardSmooth.realAxis (invertDepth s w).2)
  let inv : Ambient d → Ambient d := fun w =>
    f.boundaryMap (B.symm (V.symm w).1) - (V.symm w).2 0 • n.map (B.symm (V.symm w).1)
  have physical (p : M) (hp : p ∈ c.source) :
      s (signed (u.chart.symm p)) = f.map p := by
    rw [← he hp.2.2]
    simpa only [normalTube,signed,collarParameter,neg_smul,sub_eq_add_neg,u.chart.right_inv hp.1.1] using
      (u.normal_formula _ (u.chart.map_target hp.1.1)).symm
  have coords (p : M) (hp : p ∈ c.source) :
      invertDepth s (f.map p) = ((u.chart.symm p).1,(u.chart.symm p).2.val 0) := by
    have hs' : signed (u.chart.symm p) ∈ s.source := hp.2.2
    change ((s.symm (f.map p)).1,-(s.symm (f.map p)).2) = _
    rw [←physical p hp,s.left_inv hs']
    simp [signed]
  have base (p : M) (hp : p ∈ c.source) :
      V.symm (c p).val = (B (u.chart.symm p).1,(u.chart.symm p).2.val) := by
    exact (model_coordinates (c p)).trans (by
      change (((m.symm (m (P (u.chart.symm p)))).1), ((m.symm (m (P (u.chart.symm p)))).2).val) = _
      rw [m.symm_apply_apply]; rfl)
  refine ⟨{ chart := c
            forward := forward
            inverse := inv
            forward_smooth := ?_
            inverse_smooth := ?_
            chart_eq := ?_
            symm_eq := ?_ }, hx, ?_⟩
  · intro p hp
    have h := coords p hp
    have ht : f.map p ∈ s.target := by
      have hs' : signed (u.chart.symm p) ∈ s.source := hp.2.2
      rw [← physical p hp]
      exact s.map_source hs'
    have hdepth : |(s.symm (f.map p)).2| < R := by
      have hd := congrArg Prod.snd h
      have hr' := u.chart.map_target hp.1.1
      rw [u.source_eq] at hr'
      change (u.chart.symm p).2.val 0 < R at hr'
      change -(s.symm (f.map p)).2 = (u.chart.symm p).2.val 0 at hd
      rw [← abs_neg,hd,abs_of_nonneg (u.chart.symm p).2.property]; exact hr'
    have hk := inverseDepth_smooth hc hR s he ht hdepth
    have hB : (invertDepth s (f.map p)).1 ∈ B.source := by rw [h]; exact hp.1.2.1.1
    have h₁ := ((contMDiffOn_chart (I := 𝓡 (d-1))).contMDiffAt (B.open_source.mem_nhds hB)).comp (f.map p) hk.fst
    have h₂ := InwardSmooth.realAxis.contDiff.contDiffAt.contMDiffAt.comp (f.map p) hk.snd
    exact (V.contDiff.contDiffAt.comp (f.map p) (h₁.contDiffAt.prodMk h₂.contDiffAt))
  · intro y hy
    have hh := base (c.symm y) (c.map_target hy)
    rw [c.right_inv hy] at hh
    have hB : (V.symm y.val).1 ∈ B.target := by
      rw [hh]; exact B.map_source (c.map_target hy).1.2.1.1
    have hsmooth := ((contMDiffOn_chart_symm (I := 𝓡 (d-1)) (n := ∞)).contMDiffAt (B.open_target.mem_nhds hB)).comp y.val
      (V.symm.contDiff.contDiffAt.fst.contMDiffAt)
    have h₁ := (f.boundaryMap.contMDiff.contMDiffAt.comp y.val hsmooth).contDiffAt
    have h₂ := (n.map.contMDiff.contMDiffAt.comp y.val hsmooth).contDiffAt
    let pr := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).toContinuousLinearMap
    exact h₁.sub ((pr.contDiff.contDiffAt.comp y.val V.symm.contDiff.contDiffAt.snd).smul h₂)
  · intro p hp
    apply V.symm.injective
    rw [base p hp,show V.symm (forward (f.map p)) = _ from V.symm_apply_apply _,coords p hp]
    refine Prod.ext ?_ ?_
    · rfl
    · ext i; simp [Fin.eq_zero i]
  · intro y hy
    have hp := c.map_target hy
    have h := base (c.symm y) hp
    rw [c.right_inv hy] at h
    change f.map (c.symm y) = f.boundaryMap (B.symm (V.symm y.val).1) - (V.symm y.val).2 0 • _
    rw [h]
    have hb : (u.chart.symm (c.symm y)).1 ∈ B.source := hp.1.2.1.1
    dsimp only [Prod.fst,Prod.snd]
    rw [B.left_inv hb]
    simpa only [collarParameter,u.chart.right_inv hp.1.1] using u.normal_formula _ (u.chart.map_target hp.1.1)
  · change (m (P (u.chart.symm x))).val 0 = 0
    rw [model_depth,hux]
    rfl

/-- Every point of an arbitrary tame input region admits an independent
physical chart detecting its original boundary. -/
theorem exists_parent_halfspace_chart (u : f.InnerNormalCollar n R) (hc : f.CurvatureBound n R)
    (hR : 0 < R) (x : M) : ∃ C : ChartData f.map, x ∈ C.chart.source ∧
      ((C.chart x).val 0 = 0 ↔ x ∈ range f.boundary.inclusion) := by
  by_cases hx : x ∈ range f.boundary.inclusion
  · obtain ⟨z,rfl⟩ := hx
    obtain ⟨C,hC,he⟩ := parent_boundary_halfspace_chart u hc hR z
    exact ⟨C,hC,⟨fun _ => ⟨z,rfl⟩, fun _ => he⟩⟩
  · obtain ⟨s,g,hs,hx',hg,hinv,hxg⟩ := f.exists_local_section_of_interior x hx
    obtain ⟨e,he,hF⟩ := exists_openPartialHomeomorph_of_local_section f.map.contMDiff.continuous
      (f.isLocallyInjective x) hs hx' g hg hinv hxg
    obtain ⟨C,hC,hn⟩ := halfspace_of_ambient_chart e x he (fun _ _ => congrFun hF _)
    exact ⟨C,hC,⟨fun h => (hn h).elim, fun h => (hx h).elim⟩⟩

def parentAtlas (u : f.InnerNormalCollar n R) (hc : f.CurvatureBound n R) (hR : 0 < R) :
    AtlasData f.map where
  localChart x := (exists_parent_halfspace_chart u hc hR x).choose
  mem_source x := (exists_parent_halfspace_chart u hc hR x).choose_spec.1

theorem parentAtlas_boundarySet (u : f.InnerNormalCollar n R) (hc : f.CurvatureBound n R) (hR : 0 < R) :
    (parentAtlas u hc hR).boundarySet = range f.boundary.inclusion := by
  ext x
  exact ((parentAtlas u hc hR).isBoundaryPoint_iff x).trans
    (exists_parent_halfspace_chart u hc hR x).choose_spec.2

end ExtendibilityPaper.SectionEight
