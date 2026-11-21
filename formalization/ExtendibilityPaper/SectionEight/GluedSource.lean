import ExtendibilityPaper.SectionEight.OpenCollar
import ExtendibilityPaper.Quantum.ImmersedConstraintsBasic

/-! The quantum site-occurrence source on the actual glued quotient.
Local injectivity at the seam follows from the curvature bound of the
original normal tube; interior points use the original immersion. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.ImmersedRegion Geometry.WorkingCollar
open scoped Manifold ContDiff

namespace Glued
variable {N M M' E : Type*} [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace M']
variable (l : N ↪ M) (k : N ↪ M') (hl : IsClosedEmbedding l) (hk : IsClosedEmbedding k)
variable (f : M → E) (g : M' → E) (h : ∀ z, f (l z) = g (k z))

include hl hk in
theorem locallyInjective_of_seam (hf : IsLocallyInjective f) (hg : IsLocallyInjective g)
    (seam : ∀ z, ∃ U, IsOpen U ∧ left l k (l z) ∈ U ∧ U.InjOn (physicalMap l k f g h)) :
    IsLocallyInjective (physicalMap l k f g h) := by
  intro p
  induction p using Quotient.inductionOn with
  | _ a =>
    rcases a with x | y
    · by_cases hx : x ∈ range l
      · obtain ⟨z,rfl⟩ := hx; exact seam z
      obtain ⟨U,hU,hxU,hi⟩ := hf x
      let V := U \ range l
      have hv : IsOpen V := hU.sdiff hl.isClosed_range
      have hv' : IsOpen (left l k '' V) := by
        rw [← isClosed_compl_iff, isClosed_iff_pieces]
        simp only [preimage_compl, isClosed_compl_iff, Set.preimage_image_eq _ (left_injective l k)]
        refine ⟨hv, ?_⟩
        have he : right l k ⁻¹' (left l k '' V) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro y ⟨x',hv₁,heq⟩
          obtain ⟨z,hlz,_⟩ := (left_eq_right_iff l k).mp heq
          exact hv₁.2 ⟨z,hlz⟩
        rw [he]; exact isOpen_empty
      refine ⟨_,hv',⟨x,⟨hxU,hx⟩,rfl⟩,?_⟩
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
      exact congrArg (left l k) (hi hu.1 hv.1 he)
    · by_cases hy : y ∈ range k
      · obtain ⟨z,rfl⟩ := hy
        obtain ⟨U,ho,hm,hi⟩ := seam z
        refine ⟨U,ho,?_,hi⟩
        change right l k (k z) ∈ U
        rwa [← (left_eq_right_iff l k).mpr ⟨z,rfl,rfl⟩]
      obtain ⟨U,hU,hyU,hi⟩ := hg y
      let V := U \ range k
      have hv : IsOpen V := hU.sdiff hk.isClosed_range
      have hv' : IsOpen (right l k '' V) := by
        rw [← isClosed_compl_iff, isClosed_iff_pieces]
        simp only [preimage_compl, isClosed_compl_iff, Set.preimage_image_eq _ (right_injective l k)]
        refine ⟨?_,hv⟩
        have he : left l k ⁻¹' (right l k '' V) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro x ⟨y',hv₁,heq⟩
          obtain ⟨z,_,hkz⟩ := (left_eq_right_iff l k).mp heq.symm
          exact hv₁.2 ⟨z,hkz⟩
        rw [he]; exact isOpen_empty
      refine ⟨_,hv',⟨y,⟨hyU,hy⟩,rfl⟩,?_⟩
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
      exact congrArg (right l k) (hi hu.1 hv.1 he)
end Glued

variable {d : ℕ} [NeZero d]
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S]
variable {f : ImmersedRegion d M S} {n : f.UnitNormal} {R : ℝ} (u : f.InnerNormalCollar n R)
variable {M' S' N : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
variable [TopologicalSpace S'] [ChartedSpace (Ambient (d-1)) S']
variable {g : ImmersedRegion d M' S'} {n' : g.UnitNormal} (v : g.InnerNormalCollar n' R)
variable [TopologicalSpace N] [CompactSpace N] [T2Space N] [T2Space M] [T2Space M']
variable [CompactSpace S] [T2Space S] [IsManifold (𝓡 (d-1)) ∞ S]
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
variable {r : ℝ} (hr : 0 < r) (hrR : r < R)
variable (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
variable (opposite : ∀ z, n'.map (j' z) = -n.map (j z))

include u v hj hj' hr hrR opposite in
theorem glued_locallyInjective (hc : f.CurvatureBound n R) :
    IsLocallyInjective (Glued.physicalMap (boundaryMark (f := f) j) (boundaryMark (f := g) j') f.map g.map agree) := by
  let l := boundaryMark (f := f) j
  let k := boundaryMark (f := g) j'
  have hl : IsClosedEmbedding l := (f.boundary.inclusion.contMDiff.continuous.comp hj.continuous).isClosedEmbedding l.injective
  have hk : IsClosedEmbedding k := (g.boundary.inclusion.contMDiff.continuous.comp hj'.continuous).isClosedEmbedding k.injective
  let c := immersedCollars u v j j' hj.continuous hj'.continuous hr.le hrR
  let F := Glued.physicalMap l k f.map g.map agree
  apply Glued.locallyInjective_of_seam l k hl hk _ _ _ f.isLocallyInjective g.isLocallyInjective
  intro z
  let D := {p : Slab N r | |p.2.val| < r}
  let e : D → Glued l k := c.chart ∘ Subtype.val
  have he : IsOpenEmbedding e := by
    refine ⟨(c.closedEmbedding hl hk).isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
    change IsOpen (range (c.chart ∘ (Subtype.val : D → _)))
    rw [range_comp, Subtype.range_coe]
    exact immersedCollars_isOpen_band u v j j' hj hj' hr.le hrR
  let ξ : D := ⟨(z,⟨0, neg_nonpos.mpr hr.le, hr.le⟩), by change |(0 : ℝ)| < r; simpa only [abs_zero] using hr⟩
  have hξ : e ξ = Glued.left l k (l z) :=
    (c.chart_lower ⟨ξ.val,show (0 : ℝ) ≤ 0 from le_rfl⟩).trans (congrArg (Glued.left l k) (c.low_edge ⟨ξ.val,show (0 : ℝ) ≤ 0 from le_rfl⟩ rfl))
  rw [← hξ]
  apply injOn_open_image (F := F) he
  let m : D → S × ℝ := fun p => (j p.val.1,p.val.2.val)
  have hm : Continuous m := (hj.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have hmi : Function.Injective m := fun x y h => Subtype.ext
    (Prod.ext (j.injective (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
  have hf' : F ∘ e = normalTube f n ∘ m := funext fun p =>
    immersedCollars_physical u v j j' hj.continuous hj'.continuous hr.le hrR agree opposite p.val
  rw [hf']
  exact injOn_open_preimage hm hmi (normalTube_injOn_open hc (hr.trans hrR) (j z) 0
    (by simpa only [abs_zero] using hr.trans hrR))

/-- Physical spin occurrences on the quotient identify exactly the marked
seam. Compact input regions yield finitely many such occurrences. -/
def gluedSource (hc : f.CurvatureBound n R) (H : AmbientSpinSystem (Ambient d)) :
    ImmersedConstraints.Source H (Glued (boundaryMark (f := f) j) (boundaryMark (f := g) j')) where
  map := Glued.physicalMap _ _ f.map g.map agree
  continuous_map := Glued.continuous_physicalMap _ _ _ _ _ f.map.contMDiff.continuous g.map.contMDiff.continuous
  locally_injective := glued_locallyInjective u v j j' hj hj' hr hrR agree opposite hc

end ExtendibilityPaper.SectionEight
