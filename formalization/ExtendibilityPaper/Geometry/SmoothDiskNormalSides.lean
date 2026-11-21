import ExtendibilityPaper.Geometry.SmoothDiskCoordinates
import ExtendibilityPaper.Geometry.SmoothDiskRegularClosed
import ExtendibilityPaper.Geometry.NormalTubeCoordinates

/-!
# The two sides of an embedded disk's actual normal tube

These statements use the raw embedded disk and its actual unit normal.  The
normal strip is assumed injective; no inward collar or orientation is assumed.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
open Set Metric Topology
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) {R : ℝ}

/-- The literal signed normal ray from the actual source boundary point. -/
def normalRay (x : RoundBall.Boundary d) (t : ℝ) : Ambient d :=
  WorkingCollar.normalTube F.toImmersedRegion normal (x,t)

@[simp] theorem normalRay_zero (x : RoundBall.Boundary d) :
    F.normalRay normal x 0 = F.boundaryMap x := by
  simp [normalRay, WorkingCollar.normalTube, boundaryMap]

theorem continuous_normalRay (x : RoundBall.Boundary d) :
    Continuous (F.normalRay normal x) := by
  change Continuous (fun t : ℝ => F.boundaryMap x + t • normal.map x)
  exact continuous_const.add (continuous_id.smul continuous_const)

theorem continuous_normalRay_base (t : ℝ) :
    Continuous (fun x => F.normalRay normal x t) := by
  change Continuous (fun x => F.boundaryMap x + t • normal.map x)
  exact F.boundaryMap.contMDiff.continuous.add
    ((continuous_const (y := t)).smul normal.map.contMDiff.continuous)

/-- Injectivity of the entire normal strip rules out a return to any point
of the physical boundary, not merely to the starting point. -/
theorem normalRay_notMem_frontier (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R))
    (x : RoundBall.Boundary d) {t : ℝ} (ht : |t| < R) (ht0 : t ≠ 0) :
    F.normalRay normal x t ∉ frontier F.image := by
  rw [← F.boundaryMap_range_eq_frontier]
  rintro ⟨y,hy⟩
  have he : (x,t) = (y,0) := hTube ⟨mem_univ _, abs_lt.mp ht⟩
    ⟨mem_univ _, neg_neg_of_pos hR, hR⟩ (by
      change F.normalRay normal x t = F.normalRay normal y 0
      simpa only [normalRay_zero] using hy.symm)
  exact ht0 (congrArg Prod.snd he)

/-- A nonzero normal point is either strictly inside or strictly outside
the compact disk. -/
theorem normalRay_mem_interior_or_notMem (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R))
    (x : RoundBall.Boundary d) {t : ℝ} (ht : |t| < R) (ht0 : t ≠ 0) :
    F.normalRay normal x t ∈ interior F.image ∨ F.normalRay normal x t ∉ F.image := by
  have hn := F.normalRay_notMem_frontier normal hR hTube x ht ht0
  rw [F.isClosed_image.frontier_eq] at hn
  by_cases h : F.normalRay normal x t ∈ F.image
  · exact Or.inl (by by_contra hi; exact hn ⟨h,hi⟩)
  · exact Or.inr h

private theorem side_dichotomy {J : Set ℝ} (hJ : IsPreconnected J)
    (x : RoundBall.Boundary d)
    (havoid : ∀ t ∈ J, F.normalRay normal x t ∉ frontier F.image) :
    (∀ t ∈ J, F.normalRay normal x t ∈ interior F.image) ∨
      (∀ t ∈ J, F.normalRay normal x t ∉ F.image) := by
  have hsub : F.normalRay normal x '' J ⊆ interior F.image ∪ F.imageᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    have hn := havoid t ht
    rw [F.isClosed_image.frontier_eq] at hn
    by_cases hm : F.normalRay normal x t ∈ F.image
    · exact Or.inl (by by_contra hi; exact hn ⟨hm,hi⟩)
    · exact Or.inr hm
  have hd : Disjoint (interior F.image) F.imageᶜ :=
    disjoint_compl_right.mono_left interior_subset
  rcases (hJ.image _ (F.continuous_normalRay normal x).continuousOn).subset_or_subset
      isOpen_interior F.isClosed_image.isOpen_compl hd hsub with h | h
  · exact Or.inl (fun t ht => h ⟨t,ht,rfl⟩)
  · exact Or.inr (fun t ht => h ⟨t,ht,rfl⟩)

/-- The positive half-ray remains on one side for its full tube radius. -/
theorem normalRay_positive_dichotomy (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) (x : RoundBall.Boundary d) :
    (∀ t ∈ Ioo 0 R, F.normalRay normal x t ∈ interior F.image) ∨
      (∀ t ∈ Ioo 0 R, F.normalRay normal x t ∉ F.image) := by
  apply F.side_dichotomy normal isPreconnected_Ioo x
  intro t ht
  exact F.normalRay_notMem_frontier normal hR hTube x
    (by rw [abs_of_pos ht.1]; exact ht.2) (ne_of_gt ht.1)

/-- The negative half-ray remains on one side for its full tube radius. -/
theorem normalRay_negative_dichotomy (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) (x : RoundBall.Boundary d) :
    (∀ t ∈ Ioo (-R) 0, F.normalRay normal x t ∈ interior F.image) ∨
      (∀ t ∈ Ioo (-R) 0, F.normalRay normal x t ∉ F.image) := by
  apply F.side_dichotomy normal isPreconnected_Ioo x
  intro t ht
  exact F.normalRay_notMem_frontier normal hR hTube x
    (by rw [abs_of_neg ht.2]; linarith [ht.1]) (ne_of_lt ht.2)

/-- Interior membership at any two positive heights is identical. -/
theorem normalRay_positive_mem_interior_iff (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) (x : RoundBall.Boundary d)
    {s t : ℝ} (hs : s ∈ Ioo 0 R) (ht : t ∈ Ioo 0 R) :
    F.normalRay normal x s ∈ interior F.image ↔
      F.normalRay normal x t ∈ interior F.image := by
  rcases F.normalRay_positive_dichotomy normal hR hTube x with h | h
  · exact iff_of_true (h s hs) (h t ht)
  · exact iff_of_false (fun hx => h s hs (interior_subset hx))
      (fun hx => h t ht (interior_subset hx))

/-- Interior membership at any two negative heights is identical. -/
theorem normalRay_negative_mem_interior_iff (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) (x : RoundBall.Boundary d)
    {s t : ℝ} (hs : s ∈ Ioo (-R) 0) (ht : t ∈ Ioo (-R) 0) :
    F.normalRay normal x s ∈ interior F.image ↔
      F.normalRay normal x t ∈ interior F.image := by
  rcases F.normalRay_negative_dichotomy normal hR hTube x with h | h
  · exact iff_of_true (h s hs) (h t ht)
  · exact iff_of_false (fun hx => h s hs (interior_subset hx))
      (fun hx => h t ht (interior_subset hx))

theorem normalRay_positive_notMem_iff (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) (x : RoundBall.Boundary d)
    {s t : ℝ} (hs : s ∈ Ioo 0 R) (ht : t ∈ Ioo 0 R) :
    F.normalRay normal x s ∉ F.image ↔ F.normalRay normal x t ∉ F.image := by
  rcases F.normalRay_positive_dichotomy normal hR hTube x with h | h
  · exact iff_of_false (not_not.mpr (interior_subset (h s hs)))
      (not_not.mpr (interior_subset (h t ht)))
  · exact iff_of_true (h s hs) (h t ht)

theorem normalRay_negative_notMem_iff (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) (x : RoundBall.Boundary d)
    {s t : ℝ} (hs : s ∈ Ioo (-R) 0) (ht : t ∈ Ioo (-R) 0) :
    F.normalRay normal x s ∉ F.image ↔ F.normalRay normal x t ∉ F.image := by
  rcases F.normalRay_negative_dichotomy normal hR hTube x with h | h
  · exact iff_of_false (not_not.mpr (interior_subset (h s hs)))
      (not_not.mpr (interior_subset (h t ht)))
  · exact iff_of_true (h s hs) (h t ht)

/-- The inside label at any fixed nonzero height is locally constant in
the source boundary, even when that boundary is disconnected. -/
theorem isClopen_normalRay_interior (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) {t : ℝ} (ht : |t| < R) (ht0 : t ≠ 0) :
    IsClopen {x : RoundBall.Boundary d | F.normalRay normal x t ∈ interior F.image} := by
  refine ⟨?_, isOpen_interior.preimage (F.continuous_normalRay_base normal t)⟩
  rw [← isOpen_compl_iff]
  have he : {x : RoundBall.Boundary d | F.normalRay normal x t ∈ interior F.image}ᶜ =
      (fun x => F.normalRay normal x t) ⁻¹' F.imageᶜ := by
    ext x
    constructor
    · intro hx
      exact (F.normalRay_mem_interior_or_notMem normal hR hTube x ht ht0).resolve_left hx
    · intro hx hi
      exact hx (interior_subset hi)
  rw [he]
  exact F.isClosed_image.isOpen_compl.preimage (F.continuous_normalRay_base normal t)

/-- Open boundary patches times the full open normal interval map to
actual ambient open sets. This uses the proved normal-tube homeomorphism. -/
theorem isOpen_normalTube_image (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) {V : Set (RoundBall.Boundary d)} (hV : IsOpen V) :
    IsOpen (WorkingCollar.normalTube F.toImmersedRegion normal '' (V ×ˢ Ioo (-R) R)) := by
  let A : Set (RoundBall.Boundary d × ℝ) := univ ×ˢ Ioo (-R) R
  let e := F.toImmersedRegion.normalTubeHomeomorph normal hTube hR
  have ho : IsOpen ((Subtype.val : A → RoundBall.Boundary d × ℝ) ⁻¹'
      (V ×ˢ Ioo (-R) R)) := (hV.prod isOpen_Ioo).preimage continuous_subtype_val
  have hi := isOpen_thickening.isOpenMap_subtype_val _ (e.isOpenMap _ ho)
  convert hi using 1
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨e ⟨p,mem_prod.mpr ⟨mem_univ _,hp.2⟩⟩,
      ⟨⟨p,mem_prod.mpr ⟨mem_univ _,hp.2⟩⟩,hp,rfl⟩,rfl⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨p.val,hp,rfl⟩

/-- The two half-rays cannot both lie inside: that would make their
boundary basepoint an ambient interior point. -/
theorem normalRay_not_both_inside (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) (x : RoundBall.Boundary d) :
    ¬ (F.normalRay normal x (R/2) ∈ interior F.image ∧
      F.normalRay normal x (-R/2) ∈ interior F.image) := by
  intro hx
  let V : Set (RoundBall.Boundary d) :=
    (fun y => F.normalRay normal y (R/2)) ⁻¹' interior F.image ∩
      (fun y => F.normalRay normal y (-R/2)) ⁻¹' interior F.image
  have hV : IsOpen V :=
    (isOpen_interior.preimage (F.continuous_normalRay_base normal _)).inter
      (isOpen_interior.preimage (F.continuous_normalRay_base normal _))
  have hsub : WorkingCollar.normalTube F.toImmersedRegion normal ''
      (V ×ˢ Ioo (-R) R) ⊆ F.image := by
    rintro _ ⟨⟨y,t⟩,⟨hy,ht⟩,rfl⟩
    rcases lt_trichotomy t 0 with hn | rfl | hp
    · apply interior_subset
      exact (F.normalRay_negative_mem_interior_iff normal hR hTube y
        (show -R/2 ∈ Ioo (-R) 0 by constructor <;> linarith) ⟨ht.1,hn⟩).mp hy.2
    · change F.normalRay normal y 0 ∈ F.image
      rw [F.normalRay_zero]
      exact F.boundary_subset_image ⟨y,rfl⟩
    · apply interior_subset
      exact (F.normalRay_positive_mem_interior_iff normal hR hTube y
        (show R/2 ∈ Ioo 0 R by constructor <;> linarith) ⟨hp,ht.2⟩).mp hy.1
  have hi : F.boundaryMap x ∈ interior F.image :=
    (F.isOpen_normalTube_image normal hR hTube hV).subset_interior_iff.mpr hsub
      ⟨(x,0),⟨hx,by constructor <;> linarith⟩,F.normalRay_zero normal x⟩
  have hf : F.boundaryMap x ∈ frontier F.image := by
    rw [← F.boundaryMap_range_eq_frontier]
    exact ⟨x,rfl⟩
  exact hf.2 hi

private theorem not_both_outside_of_regular (hregular : closure (interior F.image) = F.image)
    (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) (x : RoundBall.Boundary d) :
    ¬ (F.normalRay normal x (R/2) ∉ F.image ∧
      F.normalRay normal x (-R/2) ∉ F.image) := by
  intro hx
  let V : Set (RoundBall.Boundary d) :=
    (fun y => F.normalRay normal y (R/2)) ⁻¹' F.imageᶜ ∩
      (fun y => F.normalRay normal y (-R/2)) ⁻¹' F.imageᶜ
  have hV : IsOpen V :=
    (F.isClosed_image.isOpen_compl.preimage (F.continuous_normalRay_base normal _)).inter
      (F.isClosed_image.isOpen_compl.preimage (F.continuous_normalRay_base normal _))
  have hsub : WorkingCollar.normalTube F.toImmersedRegion normal ''
      (V ×ˢ Ioo (-R) R) ⊆ (interior F.image)ᶜ := by
    rintro _ ⟨⟨y,t⟩,⟨hy,ht⟩,rfl⟩ hi
    rcases lt_trichotomy t 0 with hn | rfl | hp
    · exact ((F.normalRay_negative_notMem_iff normal hR hTube y
        (show -R/2 ∈ Ioo (-R) 0 by constructor <;> linarith) ⟨ht.1,hn⟩).mp hy.2)
        (interior_subset hi)
    · have hf : F.boundaryMap y ∈ frontier F.image := by
        rw [← F.boundaryMap_range_eq_frontier]
        exact ⟨y,rfl⟩
      change F.normalRay normal y 0 ∈ interior F.image at hi
      exact hf.2 (by simpa only [normalRay_zero] using hi)
    · exact ((F.normalRay_positive_notMem_iff normal hR hTube y
        (show R/2 ∈ Ioo 0 R by constructor <;> linarith) ⟨hp,ht.2⟩).mp hy.1)
        (interior_subset hi)
  have hc : F.boundaryMap x ∈ closure (interior F.image) := by
    rw [hregular]
    exact F.boundary_subset_image ⟨x,rfl⟩
  obtain ⟨z,hz,hi⟩ := mem_closure_iff.mp hc _
    (F.isOpen_normalTube_image normal hR hTube hV)
    ⟨(x,0),⟨hx,by constructor <;> linarith⟩,F.normalRay_zero normal x⟩
  exact hsub hz hi

/-- The two half-rays cannot both lie outside: an actual disk boundary
point is a limit of its physical interior. -/
theorem normalRay_not_both_outside (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) (x : RoundBall.Boundary d) :
    ¬ (F.normalRay normal x (R/2) ∉ F.image ∧
      F.normalRay normal x (-R/2) ∉ F.image) :=
  F.not_both_outside_of_regular normal F.closure_interior_image hR hTube x

/-- Exactly one full normal half-ray lies in the physical interior and the
other lies in the physical exterior. No orientation or collar was supplied. -/
theorem normalRay_sides (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) (x : RoundBall.Boundary d) :
    ((∀ t ∈ Ioo 0 R, F.normalRay normal x t ∈ interior F.image) ∧
      (∀ t ∈ Ioo (-R) 0, F.normalRay normal x t ∉ F.image)) ∨
    ((∀ t ∈ Ioo 0 R, F.normalRay normal x t ∉ F.image) ∧
      (∀ t ∈ Ioo (-R) 0, F.normalRay normal x t ∈ interior F.image)) := by
  have hp : R/2 ∈ Ioo 0 R := by constructor <;> linarith
  have hn : -R/2 ∈ Ioo (-R) 0 := by constructor <;> linarith
  rcases F.normalRay_positive_dichotomy normal hR hTube x with hi | ho
  · rcases F.normalRay_negative_dichotomy normal hR hTube x with hi' | ho'
    · exact False.elim (F.normalRay_not_both_inside normal hR hTube x ⟨hi _ hp,hi' _ hn⟩)
    · exact Or.inl ⟨hi,ho'⟩
  · rcases F.normalRay_negative_dichotomy normal hR hTube x with hi' | ho'
    · exact Or.inr ⟨ho,hi'⟩
    · exact False.elim (F.normalRay_not_both_outside normal hR hTube x ⟨ho _ hp,ho' _ hn⟩)

/-- Reorient the actual normal on its clopen inward-pointing components.
The resulting normal is smooth, including for the two-point boundary in
dimension one. -/
def outwardNormal (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) : F.toImmersedRegion.UnitNormal := by
  classical
  let U : Set (RoundBall.Boundary d) :=
    {x | F.normalRay normal x (R/2) ∈ interior F.image}
  have hU : IsClopen U := F.isClopen_normalRay_interior normal hR hTube
    (by rw [abs_of_pos (by linarith : 0 < R/2)]; linarith) (by linarith)
  refine ⟨⟨U.piecewise (fun x => -normal.map x) normal.map, ?_⟩, ?_, ?_⟩
  · apply normal.map.contMDiff.neg.piecewise normal.map.contMDiff
    intro x hx
    rw [hU.frontier_eq] at hx
    exact False.elim hx
  · intro x
    by_cases hx : x ∈ U <;> simp [Set.piecewise,hx,normal.norm_one]
  · intro x v
    by_cases hx : x ∈ U <;> simp [Set.piecewise,hx,normal.orthogonal]

@[simp] theorem outwardNormal_apply (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) (x : RoundBall.Boundary d) :
    (F.outwardNormal normal hR hTube).map x =
      if F.normalRay normal x (R/2) ∈ interior F.image then -normal.map x else normal.map x := by
  classical
  rfl

/-- The selected positive normal direction lies strictly outside the disk
throughout the original tube radius. -/
theorem outwardNormal_positive_notMem (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) (x : RoundBall.Boundary d)
    {t : ℝ} (ht : t ∈ Ioo 0 R) :
    F.normalRay (F.outwardNormal normal hR hTube) x t ∉ F.image := by
  have hp : R/2 ∈ Ioo 0 R := by constructor <;> linarith
  rcases F.normalRay_sides normal hR hTube x with ⟨hi,ho⟩ | ⟨ho,hi⟩
  · have he : F.normalRay (F.outwardNormal normal hR hTube) x t = F.normalRay normal x (-t) := by
      change F.boundaryMap x + t • (F.outwardNormal normal hR hTube).map x =
        F.boundaryMap x + (-t) • normal.map x
      rw [F.outwardNormal_apply, ite_eq_left (hi _ hp)]
      simp
    rw [he]
    exact ho _ ⟨by linarith [ht.2],by linarith [ht.1]⟩
  · have hn : F.normalRay normal x (R/2) ∉ interior F.image :=
      fun h => ho _ hp (interior_subset h)
    have he : F.normalRay (F.outwardNormal normal hR hTube) x t = F.normalRay normal x t := by
      change F.boundaryMap x + t • (F.outwardNormal normal hR hTube).map x =
        F.boundaryMap x + t • normal.map x
      rw [F.outwardNormal_apply, ite_eq_right hn]
    rw [he]
    exact ho _ ht

/-- The selected negative normal direction lies strictly inside the disk
throughout the original tube radius. -/
theorem outwardNormal_negative_mem_interior (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) (x : RoundBall.Boundary d)
    {t : ℝ} (ht : t ∈ Ioo (-R) 0) :
    F.normalRay (F.outwardNormal normal hR hTube) x t ∈ interior F.image := by
  have hp : R/2 ∈ Ioo 0 R := by constructor <;> linarith
  rcases F.normalRay_sides normal hR hTube x with ⟨hi,ho⟩ | ⟨ho,hi⟩
  · have he : F.normalRay (F.outwardNormal normal hR hTube) x t = F.normalRay normal x (-t) := by
      change F.boundaryMap x + t • (F.outwardNormal normal hR hTube).map x =
        F.boundaryMap x + (-t) • normal.map x
      rw [F.outwardNormal_apply, ite_eq_left (hi _ hp)]
      simp
    rw [he]
    exact hi _ ⟨by linarith [ht.2],by linarith [ht.1]⟩
  · have hn : F.normalRay normal x (R/2) ∉ interior F.image :=
      fun h => ho _ hp (interior_subset h)
    have he : F.normalRay (F.outwardNormal normal hR hTube) x t = F.normalRay normal x t := by
      change F.boundaryMap x + t • (F.outwardNormal normal hR hTube).map x =
        F.boundaryMap x + t • normal.map x
      rw [F.outwardNormal_apply, ite_eq_right hn]
    rw [he]
    exact hi _ ht

/-- Reorientation preserves the entire quantitative normal-strip
injectivity assertion. -/
theorem outwardNormal_normalTube_injOn (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) :
    InjOn (WorkingCollar.normalTube F.toImmersedRegion (F.outwardNormal normal hR hTube))
      (univ ×ˢ Ioo (-R) R) := by
  let τ : RoundBall.Boundary d × ℝ → RoundBall.Boundary d × ℝ :=
    fun p => (p.1, if F.normalRay normal p.1 (R/2) ∈ interior F.image then -p.2 else p.2)
  have hτ : ∀ p ∈ univ ×ˢ Ioo (-R) R, τ p ∈ univ ×ˢ Ioo (-R) R := by
    intro p hp
    refine ⟨mem_univ _,?_⟩
    dsimp [τ]
    split_ifs <;> constructor <;> linarith [hp.2.1,hp.2.2]
  have he : ∀ p, WorkingCollar.normalTube F.toImmersedRegion
      (F.outwardNormal normal hR hTube) p =
        WorkingCollar.normalTube F.toImmersedRegion normal (τ p) := by
    intro p
    change F.boundaryMap p.1 + p.2 • (F.outwardNormal normal hR hTube).map p.1 =
      F.boundaryMap p.1 + (τ p).2 • normal.map p.1
    rw [F.outwardNormal_apply]
    dsimp [τ]
    split_ifs <;> simp
  intro p hp q hq hpq
  have hh := hTube (hτ p hp) (hτ q hq) ((he p).symm.trans (hpq.trans (he q)))
  have hfst : p.1 = q.1 := by simpa only [τ] using congrArg Prod.fst hh
  apply Prod.ext hfst
  have hsnd := congrArg Prod.snd hh
  dsimp [τ] at hsnd
  rw [hfst] at hsnd
  split_ifs at hsnd <;> simpa using hsnd

/-- Since the orientation choice is locally constant, its normal
derivative has exactly the original norm at every tangent vector. -/
theorem outwardNormal_derivative_norm (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) (x : RoundBall.Boundary d)
    (v : TangentSpace (𝓡 (d-1)) x) :
    ‖(F.outwardNormal normal hR hTube).derivative x v‖ = ‖normal.derivative x v‖ := by
  let U : Set (RoundBall.Boundary d) :=
    {y | F.normalRay normal y (R/2) ∈ interior F.image}
  have hU : IsClopen U := F.isClopen_normalRay_interior normal hR hTube
    (by rw [abs_of_pos (by linarith : 0 < R/2)]; linarith) (by linarith)
  by_cases hx : x ∈ U
  · have he : (fun y => (F.outwardNormal normal hR hTube).map y) =ᶠ[𝓝 x]
        (fun y => -normal.map y) := by
      filter_upwards [hU.isOpen.mem_nhds hx] with y hy
      exact ite_eq_left hy
    have hd : (F.outwardNormal normal hR hTube).derivative x = -normal.derivative x := by
      calc
        _ = mfderiv (𝓡 (d-1)) (𝓡 d) (fun y => -normal.map y) x :=
          he.mfderiv_eq (I := 𝓡 (d-1)) (I' := 𝓡 d)
        _ = _ := mfderiv_neg
    rw [hd]
    simp
  · have he : (fun y => (F.outwardNormal normal hR hTube).map y) =ᶠ[𝓝 x]
        (fun y => normal.map y) := by
      filter_upwards [hU.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact ite_eq_right hy
    have hd : (F.outwardNormal normal hR hTube).derivative x = normal.derivative x :=
      he.mfderiv_eq (I := 𝓡 (d-1)) (I' := 𝓡 d)
    rw [hd]

theorem outwardNormal_curvatureBound (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) {ρ : ℝ}
    (hc : F.toImmersedRegion.CurvatureBound normal ρ) :
    F.toImmersedRegion.CurvatureBound (F.outwardNormal normal hR hTube) ρ := by
  intro x v
  rw [F.outwardNormal_derivative_norm normal hR hTube]
  exact hc x v

/-- The closed physical disk occupies exactly the nonpositive signed half
of the newly oriented normal tube, including its boundary zero section. -/
theorem outwardNormal_mem_image_iff (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) (x : RoundBall.Boundary d)
    {t : ℝ} (ht : |t| < R) :
    F.normalRay (F.outwardNormal normal hR hTube) x t ∈ F.image ↔ t ≤ 0 := by
  constructor
  · intro hm
    by_contra hn
    have hpos : 0 < t := lt_of_not_ge hn
    exact F.outwardNormal_positive_notMem normal hR hTube x
      ⟨hpos,(abs_lt.mp ht).2⟩ hm
  · intro hle
    rcases lt_or_eq_of_le hle with hn | rfl
    · exact interior_subset (F.outwardNormal_negative_mem_interior normal hR hTube x
        ⟨(abs_lt.mp ht).1,hn⟩)
    · rw [F.normalRay_zero]
      exact F.boundary_subset_image ⟨x,rfl⟩

/-- The actual physical interior is exactly the negative signed half. -/
theorem outwardNormal_mem_interior_iff (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) (x : RoundBall.Boundary d)
    {t : ℝ} (ht : |t| < R) :
    F.normalRay (F.outwardNormal normal hR hTube) x t ∈ interior F.image ↔ t < 0 := by
  constructor
  · intro hi
    have hle := (F.outwardNormal_mem_image_iff normal hR hTube x ht).mp (interior_subset hi)
    refine lt_of_le_of_ne hle ?_
    intro he
    subst t
    rw [F.normalRay_zero] at hi
    have hf : F.boundaryMap x ∈ frontier F.image := by
      rw [← F.boundaryMap_range_eq_frontier]
      exact ⟨x,rfl⟩
    exact hf.2 hi
  · intro hn
    exact F.outwardNormal_negative_mem_interior normal hR hTube x ⟨(abs_lt.mp ht).1,hn⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalRay_notMem_frontier,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalRay_positive_dichotomy,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalRay_negative_dichotomy,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isClopen_normalRay_interior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isOpen_normalTube_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalRay_not_both_inside,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalRay_not_both_outside,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalRay_sides,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardNormal,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardNormal_positive_notMem,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardNormal_negative_mem_interior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardNormal_normalTube_injOn,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardNormal_derivative_norm,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardNormal_curvatureBound,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardNormal_mem_image_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardNormal_mem_interior_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
