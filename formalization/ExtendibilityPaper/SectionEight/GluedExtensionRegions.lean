import ExtendibilityPaper.SectionEight.GluedExtensionHeight

/-! Identify the truncations of the two parent extensions with the two
height cuts of the actual enlarged glued source. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace ExtendibilityPaper.SectionEight.ExtensionPair
open Set Topology Geometry Geometry.WorkingCollar ExtensionSide
open scoped Manifold ContDiff
abbrev Faces {S S' N : Type*} (j : N ↪ S) (j' : N ↪ S') := ({x : S // x ∉ range j}) ⊕ ({x : S' // x ∉ range j'})

variable {d : ℕ} [NeZero d]
variable {N M M' S S' : Type*} [TopologicalSpace N] [CompactSpace N] [T2Space N]
  [TopologicalSpace M] [TopologicalSpace M'] [T2Space M] [T2Space M']
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S]
  [TopologicalSpace S'] [ChartedSpace (Ambient (d-1)) S']
  (j : N ↪ S) (j' : N ↪ S') {l : N ↪ M} {k : N ↪ M'}
  [ChartedSpace (EuclideanHalfSpace d) (Glued l k)]
variable [ChartedSpace (Ambient (d-1)) (Faces j j')]
  (B : SmoothBoundary d (Glued l k) (Faces j j')) (b : SmoothBoundary d M S)
  (b' : SmoothBoundary d M' S') {a r w : ℝ} (ha : 0 < a) (c : Collars (r := a) l k)
  (hl : IsClosedEmbedding l) (hk : IsClosedEmbedding k)
  (hr : 0 < r) (hra : r < a) (hrw : r < w)
  (faceL : ∀ s, c.height (B.inclusion (.inl s)) = -a)
  (faceR : ∀ s, c.height (B.inclusion (.inr s)) = a)
local notation "L" => left ha j j' c
local notation "T" => right ha j j' c

include hl hk hr hra hrw faceL faceR

theorem left_image_cut :
    embedding (B := B) b L '' truncated b (j := j) (a := a) w (fun t => -r < t) =
      witnessRegion B a w ∩ {x | c.height x.val.1 < r} := by
  rw [image_truncated]
  ext x
  constructor
  · rintro ((⟨y,rfl⟩|⟨⟨s,t⟩,ht,rfl⟩)|⟨p,⟨_,ht⟩,rfl⟩)
    · exact ⟨by change -w < 0; linarith,(height_left c hl hk ha y).trans_lt hr⟩
    · refine ⟨ht,?_⟩
      change c.height (B.inclusion (.inl s)) < r
      rw [faceL]; linarith
    · refine ⟨by change -w < 0; linarith,?_⟩
      change c.height (Glued.right l k (c.high (upperExterior ha p))) < r
      rw [← c.chart_upper,c.height_chart hl hk]
      change -p.2.val < r; linarith
  · rintro ⟨hx,hcut⟩
    obtain ⟨p,rfl⟩ := cover_surjective B a x
    have orig (y : Glued l k) (h : c.height y < r) :
        original B a y ∈ range (original B a ∘ (L).own) ∪
          (fun p : ↥(range j)ᶜ × Ico (-a) 0 => outer B a ((L).keep p.1,closedDepth a p.2)) ''
            {p | -w < p.2.val} ∪
          (fun p : N × Ico (-a) 0 => original B a ((L).cross p)) ''
            {p | -w < p.2.val ∧ -r < p.2.val} := by
      rcases (left_cut c hl hk ha hr hra hrw y).mp h with ⟨z,rfl⟩ | ⟨q,hw,ht,rfl⟩
      · exact Or.inl (Or.inl ⟨z,rfl⟩)
      · exact Or.inr ⟨q,⟨hw,ht⟩,rfl⟩
    rcases p with y|⟨s,t⟩
    · exact orig y hcut
    · by_cases ht : t.val = 0
      · have he := (original_eq_outer_iff B a (B.inclusion s) (s,t)).mpr ⟨rfl,ht⟩
        change outer B a (s,t) ∈ _
        rw [← he]; exact orig (B.inclusion s) hcut
      rcases s with s|s
      · exact Or.inl (Or.inr ⟨(s,⟨t.val,t.property.1,lt_of_le_of_ne t.property.2 ht⟩),hx,rfl⟩)
      · change c.height (B.inclusion (.inr s)) < r at hcut
        rw [faceR] at hcut; linarith

theorem right_image_cut :
    embedding (B := B) b' T '' truncated b' (j := j') (a := a) w (fun t => -r ≤ t) =
      witnessRegion B a w ∩ {x | -r ≤ c.height x.val.1} := by
  rw [image_truncated]
  ext x
  constructor
  · rintro ((⟨y,rfl⟩|⟨⟨s,t⟩,ht,rfl⟩)|⟨p,⟨_,ht⟩,rfl⟩)
    · exact ⟨by change -w < 0; linarith,(neg_nonpos.mpr hr.le).trans (height_right c hl hk ha y)⟩
    · refine ⟨ht,?_⟩
      change -r ≤ c.height (B.inclusion (.inr s))
      rw [faceR]; linarith
    · refine ⟨by change -w < 0; linarith,?_⟩
      change -r ≤ c.height (Glued.left l k (c.low (lowerExterior ha p)))
      rw [← c.chart_lower,c.height_chart hl hk]
      exact ht
  · rintro ⟨hx,hcut⟩
    obtain ⟨p,rfl⟩ := cover_surjective B a x
    have orig (y : Glued l k) (h : -r ≤ c.height y) :
        original B a y ∈ range (original B a ∘ (T).own) ∪
          (fun p : ↥(range j')ᶜ × Ico (-a) 0 => outer B a ((T).keep p.1,closedDepth a p.2)) ''
            {p | -w < p.2.val} ∪
          (fun p : N × Ico (-a) 0 => original B a ((T).cross p)) ''
            {p | -w < p.2.val ∧ -r ≤ p.2.val} := by
      rcases (right_cut c hl hk ha hr hra hrw y).mp h with ⟨z,rfl⟩ | ⟨q,hw,ht,rfl⟩
      · exact Or.inl (Or.inl ⟨z,rfl⟩)
      · exact Or.inr ⟨q,⟨hw,ht⟩,rfl⟩
    rcases p with y|⟨s,t⟩
    · exact orig y hcut
    · by_cases ht : t.val = 0
      · have he := (original_eq_outer_iff B a (B.inclusion s) (s,t)).mpr ⟨rfl,ht⟩
        change outer B a (s,t) ∈ _
        rw [← he]; exact orig (B.inclusion s) hcut
      rcases s with s|s
      · change -r ≤ c.height (B.inclusion (.inl s)) at hcut
        rw [faceL] at hcut; linarith
      · exact Or.inl (Or.inr ⟨(s,⟨t.val,t.property.1,lt_of_le_of_ne t.property.2 ht⟩),hx,rfl⟩)

end ExtendibilityPaper.SectionEight.ExtensionPair
