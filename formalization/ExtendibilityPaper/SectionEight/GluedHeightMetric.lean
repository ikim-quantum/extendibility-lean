import ExtendibilityPaper.SectionEight.GluedHeight
import ExtendibilityPaper.SectionEight.GluedSource
import ExtendibilityPaper.SectionEight.SeamDifferential

/-! Signed height is 1-Lipschitz on each admitted physical ball of the
glued source, even when distinct sheets overlap in physical space. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open Geometry Geometry.ImmersedRegion Geometry.WorkingCollar Set Filter Topology
open scoped Manifold ContDiff Topology RealInnerProductSpace
variable {d : ℕ} [NeZero d]
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S] [IsManifold (𝓡 (d-1)) ∞ S]
  [CompactSpace S] [T2Space S] {f : ImmersedRegion d M S} {n : f.UnitNormal} {R : ℝ}
variable {M' S' N : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace S'] [ChartedSpace (Ambient (d-1)) S'] {g : ImmersedRegion d M' S'}
  {n' : g.UnitNormal} [TopologicalSpace N] [CompactSpace N] [T2Space N] [T2Space M] [T2Space M']
variable (u : f.InnerNormalCollar n R) (v : g.InnerNormalCollar n' R)
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
variable {b a : ℝ} (ha : 0 < a) (hab : 2*a < b) (hb : 0 < b) (hbR : b < R)
variable (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
  (opposite : ∀ z, n'.map (j' z) = -n.map (j z))
local notation "c₀" => immersedCollars u v j j' hj.continuous hj'.continuous hb.le hbR
local notation "l" => boundaryMark (f := f) j
local notation "k" => boundaryMark (f := g) j'
local notation "F" => Glued.physicalMap l k f.map g.map agree

include ha hab opposite in
theorem gluedHeight_local_model (hc : f.CurvatureBound n R) (x : Glued l k) :
    ∃ (h : Ambient d → ℝ) (D : Ambient d →L[ℝ] ℝ), HasFDerivAt h D (F x) ∧ ‖D‖ ≤ 1 ∧
      ∀ᶠ z in 𝓝 x, saturatedHeight a ((c₀).height z) = h (F z) := by
  classical
  have hl : IsClosedEmbedding l := (f.boundary.inclusion.contMDiff.continuous.comp hj.continuous).isClosedEmbedding (l).injective
  have hk : IsClosedEmbedding k := (g.boundary.inclusion.contMDiff.continuous.comp hj'.continuous).isClosedEmbedding (k).injective
  by_cases hx : x ∈ (c₀).openBand
  · obtain ⟨p,hp,rfl⟩ := hx
    let T := {p : Slab N b | |p.2.val| < b}
    let e : T → Glued l k := (c₀).chart ∘ Subtype.val
    have he : IsOpenEmbedding e := by
      refine ⟨((c₀).closedEmbedding hl hk).isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
      change IsOpen (range ((c₀).chart ∘ (Subtype.val : T → _)))
      rw [range_comp,Subtype.range_coe]
      exact immersedCollars_isOpen_band u v j j' hj hj' hb.le hbR
    let P : T := ⟨p,hp⟩
    let m : T → S × ℝ := fun q => (j q.val.1,q.val.2.val)
    have hm : Continuous m := (hj.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    have phys (q : T) : F (e q) = normalTube f n (m q) :=
      immersedCollars_physical u v j j' hj.continuous hj'.continuous hb.le hbR agree opposite q.val
    obtain ⟨h,dh,hh⟩ := sheet_height_local hc (hb.trans hbR) (j p.1) p.2.val (hp.trans hbR)
    have hcomp := (saturatedHeight_derivative a (h (normalTube f n (m P)))).comp_hasFDerivAt _ dh
    refine ⟨saturatedHeight a ∘ h,seamWeight a (h (normalTube f n (m P))) • innerSL ℝ (n.map (j p.1)),?_,?_,?_⟩
    · rw [show F ((c₀).chart p) = normalTube f n (m P) from phys P]
      exact hcomp
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (seamWeight_bounds _ _).1,
        innerSL_apply_norm,n.norm_one,mul_one]
      exact (seamWeight_bounds _ _).2
    · have hw := hm.continuousAt (x := P) hh
      filter_upwards [he.isOpenMap.image_mem_nhds hw] with z hz
      obtain ⟨w,hw,rfl⟩ := hz
      change saturatedHeight a ((c₀).height ((c₀).chart w.val)) = saturatedHeight a (h (F (e w)))
      rw [(c₀).height_chart hl hk,phys,hw]
  · obtain ⟨s,hs⟩ := (c₀).locally_constant_height_outside hl hk ha hab hx
    exact ⟨fun _ => s,0,hasFDerivAt_const s _,by simp,hs⟩

end ExtendibilityPaper.SectionEight
