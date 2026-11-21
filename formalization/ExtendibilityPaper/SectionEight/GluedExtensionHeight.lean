import ExtendibilityPaper.SectionEight.GluedHeight
import ExtendibilityPaper.SectionEight.GluedExtensionPlacements

/-! Characterize the signed-height cuts in terms of the two original
parents and the reflected exterior strips. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight.ExtensionPair
open Set Topology Geometry Geometry.WorkingCollar ExtensionSide
open scoped Manifold ContDiff

variable {N M M' : Type*} [TopologicalSpace N] [CompactSpace N] [T2Space N]
  [TopologicalSpace M] [TopologicalSpace M'] [T2Space M] [T2Space M']
  {l : N ↪ M} {k : N ↪ M'} {a : ℝ} (c : Collars (r := a) l k)
  (hl : IsClosedEmbedding l) (hk : IsClosedEmbedding k) (ha : 0 < a)

include hl hk ha

theorem height_left (x : M) : c.height (Glued.left l k x) ≤ 0 := by
  classical
  by_cases h : Glued.left l k x ∈ range c.chart
  · obtain ⟨p,hp⟩ := h
    rw [← hp,c.height_chart hl hk]
    by_contra! ht
    let q : upper N a := ⟨p,ht.le⟩
    obtain ⟨z,_,hz⟩ := (Glued.left_eq_right_iff l k).mp (hp.symm.trans (c.chart_upper q))
    exact ht.ne' (c.high_on_boundary q z hz.symm).2
  · simp only [Collars.height,dif_neg h,if_pos (mem_range_self x)]
    linarith

theorem height_right (x : M') : 0 ≤ c.height (Glued.right l k x) := by
  classical
  by_cases h : Glued.right l k x ∈ range c.chart
  · obtain ⟨p,hp⟩ := h
    rw [← hp,c.height_chart hl hk]
    by_contra! ht
    let q : lower N a := ⟨p,ht.le⟩
    obtain ⟨z,hz,_⟩ := (Glued.left_eq_right_iff l k).mp ((c.chart_lower q).symm.trans hp)
    exact ht.ne (c.low_on_boundary q z hz.symm).2
  · have hown : Glued.right l k x ∉ range (Glued.left l k) := by
      rintro ⟨y,he⟩
      obtain ⟨z,hz,_⟩ := (Glued.left_eq_right_iff l k).mp he
      let p : lower N a := ⟨(z,⟨0,neg_nonpos.mpr ha.le,ha.le⟩),show (0:ℝ) ≤ 0 from le_rfl⟩
      exact h ⟨p.val,(c.chart_lower p).trans ((congrArg (Glued.left l k) ((c.low_edge p rfl).trans hz)).trans he)⟩
    simp only [Collars.height,dif_neg h,if_neg hown]
    exact ha.le

theorem left_cut {r w : ℝ} (hr : 0 < r) (hra : r < a) (hrw : r < w)
    (x : Glued l k) : c.height x < r ↔
    x ∈ range (Glued.left l k) ∨ ∃ p : N × Ico (-a) 0,
      -w < p.2.val ∧ -r < p.2.val ∧ Glued.right l k (c.high (upperExterior ha p)) = x := by
  classical
  constructor
  · intro h
    by_cases hx : x ∈ range (Glued.left l k)
    · exact Or.inl hx
    right
    by_cases hchart : x ∈ range c.chart
    · obtain ⟨p,rfl⟩ := hchart
      rw [c.height_chart hl hk] at h
      have ht : 0 < p.2.val := lt_of_not_ge fun hh => hx ⟨_,(c.chart_lower ⟨p,hh⟩).symm⟩
      let q : N × Ico (-a) 0 := (p.1,⟨-p.2.val,neg_le_neg p.2.property.2,neg_neg_of_pos ht⟩)
      have he : (upperExterior ha q).val = p := Prod.ext rfl (Subtype.ext (neg_neg _))
      refine ⟨q,by change -w < -p.2.val; linarith,neg_lt_neg h,?_⟩
      exact (c.chart_upper (upperExterior ha q)).symm.trans (congrArg c.chart he)
    · simp only [Collars.height,dif_neg hchart,if_neg hx] at h
      linarith
  · rintro (⟨y,rfl⟩|⟨p,_,hp,rfl⟩)
    · exact (height_left c hl hk ha y).trans_lt hr
    · rw [←c.chart_upper,c.height_chart hl hk]
      change -p.2.val < r
      linarith

theorem right_cut {r w : ℝ} (hr : 0 < r) (hra : r < a) (hrw : r < w)
    (x : Glued l k) : -r ≤ c.height x ↔
    x ∈ range (Glued.right l k) ∨ ∃ p : N × Ico (-a) 0,
      -w < p.2.val ∧ -r ≤ p.2.val ∧ Glued.left l k (c.low (lowerExterior ha p)) = x := by
  classical
  constructor
  · intro h
    by_cases hx : x ∈ range (Glued.right l k)
    · exact Or.inl hx
    right
    by_cases hchart : x ∈ range c.chart
    · obtain ⟨p,rfl⟩ := hchart
      rw [c.height_chart hl hk] at h
      have ht : p.2.val < 0 := lt_of_not_ge fun hh => hx ⟨_,(c.chart_upper ⟨p,hh⟩).symm⟩
      let q : N × Ico (-a) 0 := (p.1,⟨p.2.val,p.2.property.1,ht⟩)
      exact ⟨q,by change -w < p.2.val; linarith,h,(c.chart_lower (lowerExterior ha q)).symm⟩
    · have hown : x ∈ range (Glued.left l k) := by
        induction x using Quotient.inductionOn with
        | _ y =>
          cases y with
          | inl z => exact ⟨z,rfl⟩
          | inr z => exact (hx ⟨z,rfl⟩).elim
      simp only [Collars.height,dif_neg hchart,if_pos hown] at h
      linarith
  · rintro (⟨y,rfl⟩|⟨p,_,hp,rfl⟩)
    · exact (neg_nonpos.mpr hr.le).trans (height_right c hl hk ha y)
    · rw [←c.chart_lower,c.height_chart hl hk]
      exact hp

end ExtendibilityPaper.SectionEight.ExtensionPair
