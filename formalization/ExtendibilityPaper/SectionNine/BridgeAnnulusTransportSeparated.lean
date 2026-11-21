import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportSumContinuous
import ExtendibilityPaper.Geometry.SelectedWitnessImageBounds

/-! The two material annuli as a single smooth disjoint-union source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.MovingAnnuli.MaterialSum
open Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}



private def includeComponent (a : ℝ) (i : Bool) (z : Completion b a) : Completion (boundary b) a :=
  ⟨(tag i z.val.1,z.val.2),z.property.imp_right (fun h => by
    obtain ⟨⟨n,hn⟩,h⟩ := h
    exact ⟨⟨tag i n,(merge_tag (fun i => tag i ∘ b.inclusion) i n).trans (congrArg (tag i) hn)⟩,h⟩)⟩

private theorem include_original (a : ℝ) (i : Bool) (x : M) :
    includeComponent a i (original b a x)=original (boundary b) a (tag i x) := rfl

private theorem include_outer (a : ℝ) (i : Bool) (z : N×Icc (-a) 0) :
    includeComponent a i (outer b a z)=outer (boundary b) a (tag i z.1,z.2) :=
  Subtype.ext (Prod.ext (merge_tag (fun i => tag i ∘ b.inclusion) i z.1).symm rfl)

private theorem include_surjective (a : ℝ) (z : Completion (boundary b) a) :
    ∃ i w,includeComponent a i w=z := by
  obtain ⟨z,rfl⟩ := cover_surjective (boundary b) a z
  cases z with
  | inl x =>
    obtain ⟨i,x,rfl⟩ := tag_surj x
    exact ⟨i,original b a x,rfl⟩
  | inr z =>
    rcases z with ⟨n,t⟩
    obtain ⟨i,n,rfl⟩ := tag_surj n
    exact ⟨i,outer b a (n,t),include_outer a i (n,t)⟩

private theorem completed_include (p : Bool → Point b R) (a : ℝ) (i : Bool) (z : Completion b a) :
    (point p).completedMap a (includeComponent a i z)=(p i).completedMap a z := by
  obtain ⟨z,rfl⟩ := cover_surjective b a z
  cases z with
  | inl x =>
    change (point p).completedMap a (original _ _ (tag i x))=(p i).completedMap a (original _ _ x)
    rw [Point.completedMap_original,Point.completedMap_original]
    exact merge_tag (fun i => (p i).f.map) i x
  | inr z =>
    change (point p).completedMap a (includeComponent a i (outer b a z))=(p i).completedMap a (outer b a z)
    rw [include_outer,Point.completedMap_outer,Point.completedMap_outer]
    change merge (fun i => (p i).f.map) (merge (fun i => tag i ∘ b.inclusion) (tag i z.1)) -
      z.2.val • merge (fun i => (p i).normal.map) (tag i z.1)=_
    rw [merge_tag,Function.comp_apply,merge_tag,merge_tag]

private theorem dist_from_original (p : Point b R) (a : ℝ) (ha : 0≤a) (z : Completion b a) :
    dist (p.completedMap a z) (p.f.map z.val.1) ≤ a := by
  obtain ⟨v,rfl⟩ := cover_surjective b a z
  cases v with
  | inl x => simpa only [cover,Sum.elim_inl,Point.completedMap_original,original_val,dist_self] using ha
  | inr z => exact (p.completedMap_outer_dist a z).trans_le (neg_le.mp z.2.property.1)

/-- Two disjoint annuli farther than twice the working width retain one
physically embedded closed completion; collisions between sheets are excluded. -/
theorem embedded_separated_union (p : Bool → Point b R) {a : ℝ} (ha : 0≤a)
    (hi : ∀ i,Function.Injective ((p i).completedMap a))
    (hs : ∀ x y, 2*a<dist ((p false).f.map x) ((p true).f.map y)) :
    Function.Injective ((point p).completedMap a) := by
  have sep (x y : Completion b a) : (p false).completedMap a x ≠ (p true).completedMap a y := by
    intro he
    have h₁ := dist_from_original (p false) a ha x
    have h₂ := dist_from_original (p true) a ha y
    rw [dist_comm] at h₁
    rw [←he] at h₂
    have ht := dist_triangle ((p false).f.map x.val.1) ((p false).completedMap a x) ((p true).f.map y.val.1)
    linarith [hs x.val.1 y.val.1]
  intro x y h
  obtain ⟨i,x,rfl⟩ := include_surjective a x
  obtain ⟨k,y,rfl⟩ := include_surjective a y
  simp only [completed_include] at h
  cases i <;> cases k
  · rw [hi false h]
  · exact (sep x y h).elim
  · exact (sep y x h.symm).elim
  · rw [hi true h]

end ExtendibilityPaper.SectionNine.MovingAnnuli.MaterialSum
