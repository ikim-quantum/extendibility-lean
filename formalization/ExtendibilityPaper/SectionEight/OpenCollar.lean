import ExtendibilityPaper.SectionEight.ImmersedCollars

/-! The interior of the signed collar is open in the glued source whenever
the marking selects open components of each original boundary. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.ImmersedRegion Geometry.WorkingCollar
open scoped Manifold ContDiff

namespace Collars
variable {N M M' : Type*} [TopologicalSpace N] [CompactSpace N] [T2Space N]
variable [TopologicalSpace M] [TopologicalSpace M'] [T2Space M] [T2Space M']
variable {l : N ↪ M} {k : N ↪ M'} {r : ℝ} (c : Collars (r := r) l k)

def openBand : Set (Glued l k) := c.chart '' {p | |p.2.val| < r}

theorem left_preimage_band : Glued.left l k ⁻¹' c.openBand = c.low '' {p | |p.val.2.val| < r} := by
  ext x
  constructor
  · rintro ⟨p, hp, he⟩
    rcases le_total p.2.val 0 with hl | hh
    · exact ⟨⟨p,hl⟩, hp, Glued.left_injective l k ((c.chart_lower ⟨p,hl⟩).symm.trans he)⟩
    · obtain ⟨z,hx,hz⟩ := (Glued.left_eq_right_iff l k).mp (he.symm.trans (c.chart_upper ⟨p,hh⟩))
      obtain ⟨hz₁,hz₂⟩ := c.high_on_boundary ⟨p,hh⟩ z hz.symm
      let q : lower N r := ⟨p,hz₂.le⟩
      exact ⟨q,hp,(c.low_edge q hz₂).trans ((congrArg l hz₁).trans hx)⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p.val,hp,c.chart_lower p⟩

theorem right_preimage_band : Glued.right l k ⁻¹' c.openBand = c.high '' {p | |p.val.2.val| < r} := by
  ext x
  constructor
  · rintro ⟨p, hp, he⟩
    rcases le_total 0 p.2.val with hh | hl
    · exact ⟨⟨p,hh⟩, hp, Glued.right_injective l k ((c.chart_upper ⟨p,hh⟩).symm.trans he)⟩
    · obtain ⟨z,hz,hx⟩ := (Glued.left_eq_right_iff l k).mp ((c.chart_lower ⟨p,hl⟩).symm.trans he)
      obtain ⟨hz₁,hz₂⟩ := c.low_on_boundary ⟨p,hl⟩ z hz.symm
      let q : upper N r := ⟨p,hz₂.ge⟩
      exact ⟨q,hp,(c.high_edge q hz₂).trans ((congrArg k hz₁).trans hx)⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p.val,hp,c.chart_upper p⟩

theorem isOpen_band (hL : IsOpen (c.low '' {p | |p.val.2.val| < r}))
    (hR : IsOpen (c.high '' {p | |p.val.2.val| < r})) : IsOpen c.openBand := by
  rw [← isClosed_compl_iff, Glued.isClosed_iff_pieces]
  simpa only [preimage_compl, c.left_preimage_band, c.right_preimage_band, isClosed_compl_iff] using And.intro hL hR

end Collars

variable {d : ℕ} [NeZero d]
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S]
variable {f : ImmersedRegion d M S} {n : f.UnitNormal} {R : ℝ} (u : f.InnerNormalCollar n R)
variable {M' S' N : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
variable [TopologicalSpace S'] [ChartedSpace (Ambient (d-1)) S']
variable {g : ImmersedRegion d M' S'} {n' : g.UnitNormal} (v : g.InnerNormalCollar n' R)
variable [TopologicalSpace N] [CompactSpace N] [T2Space N] [T2Space M] [T2Space M']
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
variable {r : ℝ} (hr : 0 ≤ r) (hrR : r < R)

private theorem open_half (hbound : r < R) {J : Set S} (hJ : IsOpen J) :
    IsOpen (u.chart '' (J ×ˢ {t : EuclideanHalfSpace 1 | t.val 0 < r})) := by
  have ht : Continuous (fun t : EuclideanHalfSpace 1 => t.val 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.comp continuous_subtype_val
  apply u.chart.isOpen_image_of_subset_source (hJ.prod (isOpen_lt ht continuous_const))
  intro p hp
  rw [u.source_eq]
  exact lt_trans (show p.2.val 0 < r from hp.2) hbound

theorem immersedCollars_isOpen_band :
    IsOpen (immersedCollars u v j j' hj.continuous hj'.continuous hr hrR).openBand := by
  let c := immersedCollars u v j j' hj.continuous hj'.continuous hr hrR
  apply c.isOpen_band
  · have he : c.low '' {p | |p.val.2.val| < r} =
        u.chart '' (range j ×ˢ {t : EuclideanHalfSpace 1 | t.val 0 < r}) := by
      ext x
      constructor
      · rintro ⟨p,hp,rfl⟩
        refine ⟨(j p.val.1, inwardHalf (-p.val.2.val)), ⟨⟨_,rfl⟩,?_⟩,rfl⟩
        change max 0 (-p.val.2.val) < r
        have hlo : p.val.2.val ≤ 0 := p.property
        rw [max_eq_right (neg_nonneg.mpr hlo), ← abs_of_nonpos hlo]
        exact hp
      · rintro ⟨⟨z,t⟩,⟨⟨y,rfl⟩,ht⟩,rfl⟩
        let p : lower N r := ⟨(y,⟨-t.val 0, neg_le_neg ht.le, (neg_nonpos.mpr t.property).trans hr⟩),
          neg_nonpos.mpr t.property⟩
        refine ⟨p,?_,?_⟩
        · change |-t.val 0| < r
          rw [abs_neg, abs_of_nonneg t.property]
          exact ht
        · change u.chart (j y, inwardHalf (-(-t.val 0))) = _
          rw [neg_neg,inwardHalf_of_half]
    rw [he]
    exact open_half u hrR hj.isOpen_range
  · have he : c.high '' {p | |p.val.2.val| < r} =
        v.chart '' (range j' ×ˢ {t : EuclideanHalfSpace 1 | t.val 0 < r}) := by
      ext x
      constructor
      · rintro ⟨p,hp,rfl⟩
        refine ⟨(j' p.val.1,inwardHalf p.val.2.val),⟨⟨_,rfl⟩,?_⟩,rfl⟩
        change max 0 p.val.2.val < r
        have hpos : 0 ≤ p.val.2.val := p.property
        rw [max_eq_right hpos, ← abs_of_nonneg hpos]
        exact hp
      · rintro ⟨⟨z,t⟩,⟨⟨y,rfl⟩,ht⟩,rfl⟩
        let p : upper N r := ⟨(y,⟨t.val 0, (neg_nonpos.mpr hr).trans t.property, ht.le⟩),t.property⟩
        refine ⟨p,(abs_of_nonneg t.property).trans_lt ht,?_⟩
        change v.chart (j' y,inwardHalf (t.val 0)) = _
        rw [inwardHalf_of_half]
    rw [he]
    exact open_half v hrR hj'.isOpen_range

end ExtendibilityPaper.SectionEight
