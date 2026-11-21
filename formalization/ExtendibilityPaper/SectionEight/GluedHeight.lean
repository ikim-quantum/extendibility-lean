import ExtendibilityPaper.SectionEight.OpenCollar
import ExtendibilityPaper.SectionEight.SeamHeightCutoff

/-! A single signed-height function on the actual quotient, including exterior
pieces on different sheets. Away from the strict collar the saturated height
is locally constant on the appropriate side. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight.Collars
open Set Topology Filter
open scoped Topology
variable {N M M' : Type*} [TopologicalSpace N] [CompactSpace N] [T2Space N]
  [TopologicalSpace M] [TopologicalSpace M'] [T2Space M] [T2Space M']
  {l : N ↪ M} {k : N ↪ M'} {b : ℝ} (c : Collars (r := b) l k)

open Classical in
def height (x : Glued l k) : ℝ :=
  if h : x ∈ range c.chart then h.choose.2.val
  else if x ∈ range (Glued.left l k) then -b else b

theorem height_chart (hl : IsClosedEmbedding l) (hk : IsClosedEmbedding k) (p : Slab N b) :
    c.height (c.chart p) = p.2.val := by
  classical
  unfold height
  rw [dite_eq_left (mem_range_self p)]
  exact congrArg (fun q : Slab N b => q.2.val)
    ((c.closedEmbedding hl hk).injective (Classical.choose_spec (mem_range_self (f := c.chart) p)))

private theorem chart_side (p : Slab N b) :
    (p.2.val ≤ 0 → c.chart p ∈ range (Glued.left l k)) ∧
    (0 ≤ p.2.val → c.chart p ∈ range (Glued.right l k)) :=
  ⟨fun h => ⟨_,(c.chart_lower ⟨p,h⟩).symm⟩,fun h => ⟨_,(c.chart_upper ⟨p,h⟩).symm⟩⟩

omit [TopologicalSpace N] [CompactSpace N] [T2Space N] [TopologicalSpace M] [TopologicalSpace M'] [T2Space M] [T2Space M'] in
private theorem parents (x : Glued l k) :
    x ∈ range (Glued.left l k) ∨ x ∈ range (Glued.right l k) := by
  induction x using Quotient.inductionOn with
  | _ x => cases x with
    | inl x => exact Or.inl ⟨x,rfl⟩
    | inr x => exact Or.inr ⟨x,rfl⟩

/-- For each point off the strict collar, saturation agrees locally with
one scalar constant; this includes the endpoints of the closed collar. -/
theorem locally_constant_height_outside (hl : IsClosedEmbedding l) (hk : IsClosedEmbedding k)
    {a : ℝ} (ha : 0 < a) (hab : 2*a < b) {x : Glued l k} (hx : x ∉ c.openBand) :
    ∃ k₀ : ℝ, (saturatedHeight a ∘ c.height) =ᶠ[𝓝 x] fun _ => k₀ := by
  classical
  let T := c.chart '' {p : Slab N b | |p.2.val| ≤ 2*a}
  have hT : IsClosed T := (c.closedEmbedding hl hk).isClosedMap _
    (isClosed_le (continuous_subtype_val.comp continuous_snd).abs continuous_const)
  have hxT : x ∈ Tᶜ := by
    rintro ⟨p,hp,rfl⟩
    exact hx ⟨p,hp.trans_lt hab,rfl⟩
  have excl : ¬(x ∈ range (Glued.left l k) ∧ x ∈ range (Glued.right l k)) := by
    rintro ⟨⟨z,rfl⟩,w,hw⟩
    obtain ⟨u,hu,_⟩ := (Glued.left_eq_right_iff l k).mp hw.symm
    let p : Slab N b := (u,⟨0,by constructor <;> linarith⟩)
    have he := (c.chart_lower (⟨p,show (0:ℝ) ≤ 0 from le_rfl⟩ : lower N b)).trans
      (congrArg (Glued.left l k) (c.low_edge ⟨p,show (0:ℝ) ≤ 0 from le_rfl⟩ rfl))
    exact hx ⟨p,by change |(0:ℝ)| < b; rw [abs_zero]; linarith,he.trans (congrArg _ hu)⟩
  rcases parents x with hxL | hxR
  · have hn : x ∈ (range (Glued.right l k))ᶜ := fun h => excl ⟨hxL,h⟩
    refine ⟨saturatedHeight a (-b),?_⟩
    filter_upwards [hT.isOpen_compl.mem_nhds hxT,
      (Glued.closedEmbedding_right l k hl hk.continuous).isClosed_range.isOpen_compl.mem_nhds hn] with y hy hy'
    have hside : y ∈ range (Glued.left l k) := (parents y).resolve_right hy'
    apply saturatedHeight_plateau ha (Or.inr ⟨?_,by linarith⟩)
    by_cases hc : y ∈ range c.chart
    · obtain ⟨p,rfl⟩ := hc
      rw [c.height_chart hl hk]
      have hneg := lt_of_not_ge fun hh => hy' ((c.chart_side p).2 hh)
      have hfar : ¬ |p.2.val| ≤ 2*a := fun hh => hy ⟨p,hh,rfl⟩
      rw [abs_of_neg hneg] at hfar
      linarith
    · simp [height,hc,hside]; linarith
  · have hn : x ∈ (range (Glued.left l k))ᶜ := fun h => excl ⟨h,hxR⟩
    refine ⟨saturatedHeight a b,?_⟩
    filter_upwards [hT.isOpen_compl.mem_nhds hxT,
      (Glued.closedEmbedding_left l k hl.continuous hk).isClosed_range.isOpen_compl.mem_nhds hn] with y hy hy'
    apply saturatedHeight_plateau ha (Or.inl ⟨?_,hab.le⟩)
    by_cases hc : y ∈ range c.chart
    · obtain ⟨p,rfl⟩ := hc
      rw [c.height_chart hl hk]
      have hpos := lt_of_not_ge fun hh => hy' ((c.chart_side p).1 hh)
      have hfar : ¬ |p.2.val| ≤ 2*a := fun hh => hy ⟨p,hh,rfl⟩
      rw [abs_of_pos hpos] at hfar
      linarith
    · simpa [height,hc,show y ∉ range (Glued.left l k) from hy'] using hab.le

end ExtendibilityPaper.SectionEight.Collars
