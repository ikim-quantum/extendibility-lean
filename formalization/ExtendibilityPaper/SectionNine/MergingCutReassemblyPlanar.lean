import ExtendibilityPaper.SectionNine.MergingSmoothMaxContact
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Planar and product lemmas for passing back across a rounded cut

A cut divides a half-plane `v ≤ 0` into the two quadrants `u ≤ 0` and
`0 ≤ u`. Their inward roundings are `smoothMax ε u v ≤ 0` and
`smoothMax ε (-u) v ≤ 0`.

* The two roundings are inside their quadrants, they meet exactly along the
  flat part `u = 0, v ≤ -ε` of the cut, and each agrees with its quadrant at
  depth `ε` from the cut or from the wall. The half-plane is therefore the
  union of the deep part of one rounding, a full strip `|u| ≤ δ, v ≤ 0`
  and the deep part of the other, for every `δ ≥ ε`.
* `cornerStraighten` is an explicit diffeomorphism of the plane carrying the
  rounded quadrant onto a closed half-plane. The rounded quadrant has an
  ordinary smooth boundary; no corner chart is used for it.
* `SplitCollars` and `ConfinedRoundings` are the same statement for arbitrary
  sets: product collars across several cuts between a middle piece and its
  ends, and inward roundings whose defects are within depth `δ` of the cuts.
  The pieces left after removing the open cylinders of half-height `δ` are
  the product slabs `t ≤ -δ` and `δ ≤ t` in every collar, they meet the closed
  cylinders exactly in the two faces `t = ±δ`, and together with the
  cylinders they cover the original pieces.
  The residual pieces are the original pieces without the open cylinders,
  so they are the same for every rounding with defects in the cylinders.

Nothing here depends on the bridge. No uniqueness of a rounding is used.
-/
noncomputable section
open Set
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.CutReassembly

/-! ### The rounded quadrants -/

theorem softPlus_le_add_one {x : ℝ} (hx : -1 ≤ x) : softPlus x ≤ x + 1 := by
  have hanti : Antitone (fun y : ℝ => softPlus y - y) := by
    apply antitone_of_deriv_nonpos (differentiable_softPlus.sub differentiable_id)
    intro y
    rw [((hasDerivAt_softPlus y).sub (hasDerivAt_id y)).deriv]
    linarith [softStep_le_one y]
  have h := hanti hx
  simp only [softPlus_of_le (le_refl (-1 : ℝ))] at h
  linarith

theorem smoothMax_le_left_add {ε u v : ℝ} (hε : 0 < ε) (h : v ≤ u + ε) :
    smoothMax ε u v ≤ u + ε := by
  rw [smoothMax]
  have hx : -1 ≤ (u - v)/ε := by
    rw [le_div_iff₀ hε]
    linarith
  have hmul := mul_le_mul_of_nonneg_left (softPlus_le_add_one hx) hε.le
  rw [mul_add,mul_div_cancel₀ _ hε.ne'] at hmul
  linarith

/-- At depth `ε` from either face the rounding has not removed anything. -/
theorem smoothMax_nonpos_of_deep {ε u v : ℝ} (hε : 0 < ε) (hu : u ≤ 0) (hv : v ≤ 0)
    (deep : u ≤ -ε ∨ v ≤ -ε) : smoothMax ε u v ≤ 0 := by
  rcases deep with h|h
  · by_cases g : v ≤ u + ε
    · exact (smoothMax_le_left_add hε g).trans (by linarith)
    · rw [smoothMax_of_ge hε (by linarith)]
      exact hv
  · by_cases g : u ≤ v + ε
    · exact (smoothMax_le_add hε g).trans (by linarith)
    · rw [smoothMax_of_le hε (by linarith)]
      exact hu

/-- The rounding is inside the quadrant. -/
theorem quadrant_of_rounded {ε u v : ℝ} (hε : 0 < ε) (h : smoothMax ε u v ≤ 0) :
    u ≤ 0 ∧ v ≤ 0 :=
  ⟨(le_smoothMax_left hε u v).trans h,(le_smoothMax_right hε u v).trans h⟩

/-- A slice at depth at least `ε` from the cut is the full slice of the
quadrant. -/
theorem rounded_iff_of_deep {ε u v : ℝ} (hε : 0 < ε) (hu : u ≤ -ε) :
    smoothMax ε u v ≤ 0 ↔ v ≤ 0 :=
  ⟨fun h => (quadrant_of_rounded hε h).2,
    fun hv => smoothMax_nonpos_of_deep hε (by linarith) hv (Or.inl hu)⟩

/-- At depth at least `ε` from the wall the cut face is not moved. -/
theorem rounded_iff_of_low {ε u v : ℝ} (hε : 0 < ε) (hv : v ≤ -ε) :
    smoothMax ε u v ≤ 0 ↔ u ≤ 0 :=
  ⟨fun h => (quadrant_of_rounded hε h).1,
    fun hu => smoothMax_nonpos_of_deep hε hu (by linarith) (Or.inr hv)⟩

/-- The removed points are in the open square of side `ε` at the corner. -/
theorem lost_of_quadrant {ε u v : ℝ} (hε : 0 < ε) (hu : u ≤ 0) (hv : v ≤ 0)
    (lost : ¬smoothMax ε u v ≤ 0) : -ε < u ∧ -ε < v := by
  constructor
  · by_contra h
    exact lost (smoothMax_nonpos_of_deep hε hu hv (Or.inl (not_lt.mp h)))
  · by_contra h
    exact lost (smoothMax_nonpos_of_deep hε hu hv (Or.inr (not_lt.mp h)))

/-- The complementary roundings meet exactly along the flat part of the
cut. Their union is not the half-plane. -/
theorem rounded_inter_iff {ε u v : ℝ} (hε : 0 < ε) :
    smoothMax ε u v ≤ 0 ∧ smoothMax ε (-u) v ≤ 0 ↔ u = 0 ∧ v ≤ -ε := by
  constructor
  · rintro ⟨h,k⟩
    have hu := (quadrant_of_rounded hε h).1
    have ku := (quadrant_of_rounded hε k).1
    have zero : u = 0 := le_antisymm hu (by linarith)
    subst zero
    exact ⟨rfl,(smoothMax_zero_left_nonpos_iff hε).mp h⟩
  · rintro ⟨rfl,hv⟩
    rw [neg_zero]
    exact ⟨(smoothMax_zero_left_nonpos_iff hε).mpr hv,(smoothMax_zero_left_nonpos_iff hε).mpr hv⟩

/-- A point of the half-plane on neither rounding is in the open box of
half-width `ε` across the cut and of depth `ε` at the wall. -/
theorem gap_of_halfPlane {ε u v : ℝ} (hε : 0 < ε) (hv : v ≤ 0)
    (mid : ¬smoothMax ε u v ≤ 0) (far : ¬smoothMax ε (-u) v ≤ 0) : |u| < ε ∧ -ε < v := by
  rcases le_total u 0 with hu|hu
  · obtain ⟨a,b⟩ := lost_of_quadrant hε hu hv mid
    exact ⟨abs_lt.mpr ⟨a,by linarith⟩,b⟩
  · obtain ⟨a,b⟩ := lost_of_quadrant hε (by linarith : -u ≤ 0) hv far
    exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,b⟩

/-- **Planar reassembly.** For every `δ ≥ ε` the half-plane is the union of
the part of the rounded middle below `-δ`, the full strip of half-width `δ`
and the part of the rounded end above `δ`. -/
theorem halfPlane_iff {ε δ : ℝ} (hε : 0 < ε) (hδ : ε ≤ δ) (u v : ℝ) :
    v ≤ 0 ↔ (smoothMax ε u v ≤ 0 ∧ u ≤ -δ) ∨ (|u| ≤ δ ∧ v ≤ 0) ∨
      (smoothMax ε (-u) v ≤ 0 ∧ δ ≤ u) := by
  constructor
  · intro hv
    rcases le_or_gt u (-δ) with h|h
    · exact Or.inl ⟨(rounded_iff_of_deep hε (by linarith)).mpr hv,h⟩
    rcases le_or_gt δ u with k|k
    · exact Or.inr (Or.inr ⟨(rounded_iff_of_deep hε (by linarith)).mpr hv,k⟩)
    · exact Or.inr (Or.inl ⟨abs_le.mpr ⟨h.le,k.le⟩,hv⟩)
  · rintro (⟨h,_⟩|⟨_,h⟩|⟨h,_⟩)
    · exact (quadrant_of_rounded hε h).2
    · exact h
    · exact (quadrant_of_rounded hε h).2

/-- The deep part of the rounded middle meets the strip in the full face
`u = -δ`. -/
theorem middle_face_iff {ε δ : ℝ} (hε : 0 < ε) (hδ : ε ≤ δ) (u v : ℝ) :
    (smoothMax ε u v ≤ 0 ∧ u ≤ -δ) ∧ (|u| ≤ δ ∧ v ≤ 0) ↔ u = -δ ∧ v ≤ 0 := by
  constructor
  · rintro ⟨⟨_,h⟩,k,hv⟩
    exact ⟨le_antisymm h (abs_le.mp k).1,hv⟩
  · rintro ⟨rfl,hv⟩
    have pos : 0 ≤ δ := hε.le.trans hδ
    exact ⟨⟨(rounded_iff_of_deep hε (by linarith)).mpr hv,le_rfl⟩,
      by rw [abs_neg,abs_of_nonneg pos],hv⟩

/-- The deep part of the rounded end meets the strip in the full face
`u = δ`. -/
theorem end_face_iff {ε δ : ℝ} (hε : 0 < ε) (hδ : ε ≤ δ) (u v : ℝ) :
    (smoothMax ε (-u) v ≤ 0 ∧ δ ≤ u) ∧ (|u| ≤ δ ∧ v ≤ 0) ↔ u = δ ∧ v ≤ 0 := by
  constructor
  · rintro ⟨⟨_,h⟩,k,hv⟩
    exact ⟨le_antisymm (abs_le.mp k).2 h,hv⟩
  · rintro ⟨rfl,hv⟩
    have pos : 0 ≤ u := hε.le.trans hδ
    exact ⟨⟨(rounded_iff_of_deep hε (by linarith)).mpr hv,le_rfl⟩,
      by rw [abs_of_nonneg pos],hv⟩

/-! ### The rounded quadrant has an ordinary smooth boundary -/

/-- The value of the rounding function and the diagonal coordinate. -/
def cornerStraightenFun (ε : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (smoothMax ε z.1 z.2,z.1 - z.2)

def cornerStraightenInv (ε : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.1 - ε * softPlus (w.2/ε) + w.2,w.1 - ε * softPlus (w.2/ε))

/-- An explicit diffeomorphism of the plane carrying the rounded quadrant
onto the closed half-plane of nonpositive first coordinate. -/
def cornerStraighten (ε : ℝ) : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) where
  toFun := cornerStraightenFun ε
  invFun := cornerStraightenInv ε
  left_inv z := by
    simp only [cornerStraightenFun,cornerStraightenInv,smoothMax]
    ext <;> dsimp <;> ring
  right_inv w := by
    simp only [cornerStraightenFun,cornerStraightenInv,smoothMax]
    ext
    · dsimp
      rw [show w.1 - ε * softPlus (w.2/ε) + w.2 - (w.1 - ε * softPlus (w.2/ε)) = w.2 by ring]
      ring
    · dsimp
      ring
  contMDiff_toFun := ((contDiff_smoothMax ε).prodMk (contDiff_fst.sub contDiff_snd)).contMDiff
  contMDiff_invFun := by
    have h : ContDiff ℝ ∞ (fun w : ℝ × ℝ => w.1 - ε * softPlus (w.2/ε)) :=
      contDiff_fst.sub (contDiff_const.mul (contDiff_softPlus.comp (contDiff_snd.div_const ε)))
    exact ((h.add contDiff_snd).prodMk h).contMDiff

theorem cornerStraighten_fst (ε : ℝ) (z : ℝ × ℝ) :
    (cornerStraighten ε z).1 = smoothMax ε z.1 z.2 := rfl

/-- The rounded quadrant is the preimage of a closed half-plane under a
diffeomorphism of the plane. -/
theorem rounded_iff_straighten (ε : ℝ) (z : ℝ × ℝ) :
    smoothMax ε z.1 z.2 ≤ 0 ↔ (cornerStraighten ε z).1 ≤ 0 := Iff.rfl

/-! ### Product collars across several cuts -/

section Product
variable {ι E : Type*} {V : ι → Type*}

/-- Product collars across the cuts between a middle piece and its ends.
The collar parameter is the height from the cut: the nonpositive side is in
the middle and the nonnegative side in the end. -/
structure SplitCollars (Φ : ∀ j, V j × ℝ → E) (K : ∀ j, Set (V j)) (η : ℝ)
    (Mid : Set E) (End : ι → Set E) : Prop where
  injOn : ∀ j, InjOn (Φ j) (K j ×ˢ Ioo (-η) η)
  mid : ∀ j, ∀ v ∈ K j, ∀ t ∈ Ioo (-η) η, (Φ j (v,t) ∈ Mid ↔ t ≤ 0)
  ends : ∀ j, ∀ v ∈ K j, ∀ t ∈ Ioo (-η) η, (Φ j (v,t) ∈ End j ↔ 0 ≤ t)
  apart : ∀ j k, j ≠ k →
    Disjoint (Φ j '' (K j ×ˢ Ioo (-η) η)) (Φ k '' (K k ×ˢ Ioo (-η) η))
  far : ∀ j k, j ≠ k → Disjoint (End j) (Φ k '' (K k ×ˢ Ioo (-η) η))

/-- Subsets of the middle and of the ends whose defects are inside the open
cylinders of half-height `δ` of the collars. -/
structure ConfinedRoundings (Φ : ∀ j, V j × ℝ → E) (K : ∀ j, Set (V j)) (η : ℝ)
    (Mid : Set E) (End : ι → Set E) (δ : ℝ) (Dm : Set E) (Sh : ι → Set E) : Prop where
  pos : 0 < δ
  lt : δ < η
  mid_subset : Dm ⊆ Mid
  end_subset : ∀ j, Sh j ⊆ End j
  mid_lost : Mid \ Dm ⊆ ⋃ j, Φ j '' (K j ×ˢ Ioo (-δ) δ)
  end_lost : ∀ j, End j \ Sh j ⊆ Φ j '' (K j ×ˢ Ioo (-δ) δ)

variable {Φ : ∀ j, V j × ℝ → E} {K : ∀ j, Set (V j)} {η δ : ℝ} {Mid Dm : Set E}
  {End Sh : ι → Set E}

namespace SplitCollars
variable (S : SplitCollars Φ K η Mid End)
include S

/-- Inside one collar the image of a product slab is the slab. -/
theorem mem_image_iff {j : ι} {s : Set ℝ} (hs : s ⊆ Ioo (-η) η) {v : V j} (hv : v ∈ K j)
    {t : ℝ} (ht : t ∈ Ioo (-η) η) : Φ j (v,t) ∈ Φ j '' (K j ×ˢ s) ↔ t ∈ s := by
  constructor
  · rintro ⟨⟨w,r⟩,⟨hw,hr⟩,eq⟩
    have same := S.injOn j (show (w,r) ∈ K j ×ˢ Ioo (-η) η from ⟨hw,hs hr⟩)
      (show (v,t) ∈ K j ×ˢ Ioo (-η) η from ⟨hv,ht⟩) eq
    have e : r = t := congrArg Prod.snd same
    exact e ▸ hr
  · intro h
    exact ⟨(v,t),⟨hv,h⟩,rfl⟩

/-- A point of one collar is on no slab of another. -/
theorem notMem_image_of_ne {j k : ι} (ne : j ≠ k) {s : Set ℝ} (hs : s ⊆ Ioo (-η) η)
    {v : V j} (hv : v ∈ K j) {t : ℝ} (ht : t ∈ Ioo (-η) η) :
    Φ j (v,t) ∉ Φ k '' (K k ×ˢ s) := fun h =>
  disjoint_left.mp (S.apart j k ne) ⟨(v,t),⟨hv,ht⟩,rfl⟩
    (image_mono (prod_mono_right hs) h)

/-- The closed cylinders are in the union of the original pieces. -/
theorem cylinder_subset (lt : δ < η) (j : ι) :
    Φ j '' (K j ×ˢ Icc (-δ) δ) ⊆ Mid ∪ End j := by
  rintro _ ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
  have wide : t ∈ Ioo (-η) η := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  rcases le_total t 0 with h|h
  · exact Or.inl ((S.mid j v hv t wide).mpr h)
  · exact Or.inr ((S.ends j v hv t wide).mpr h)

end SplitCollars

namespace ConfinedRoundings
variable (S : SplitCollars Φ K η Mid End) (R : ConfinedRoundings Φ K η Mid End δ Dm Sh)
include S R

omit S in
theorem Ioo_subset : Ioo (-δ) δ ⊆ Ioo (-η) η :=
  Ioo_subset_Ioo (by linarith [R.lt]) R.lt.le

/-- **The pushed face of the middle.** Every slice of a collar at depth at
least `δ` below the cut is in the rounded middle. -/
theorem middle_deep {j : ι} {v : V j} (hv : v ∈ K j) {t : ℝ} (ht : t ∈ Ioo (-η) η)
    (deep : t ≤ -δ) : Φ j (v,t) ∈ Dm := by
  by_contra out
  have orig := (S.mid j v hv t ht).mpr (by linarith [R.pos])
  obtain ⟨k,hk⟩ := mem_iUnion.mp (R.mid_lost ⟨orig,out⟩)
  by_cases eq : j = k
  · subst eq
    have := (S.mem_image_iff (R.Ioo_subset) hv ht).mp hk
    linarith [this.1]
  · exact S.notMem_image_of_ne eq (R.Ioo_subset) hv ht hk

/-- **The pushed face of an end.** Every slice of its collar at height at
least `δ` above the cut is in the rounded end. -/
theorem end_deep {j : ι} {v : V j} (hv : v ∈ K j) {t : ℝ} (ht : t ∈ Ioo (-η) η)
    (deep : δ ≤ t) : Φ j (v,t) ∈ Sh j := by
  by_contra out
  have orig := (S.ends j v hv t ht).mpr (by linarith [R.pos])
  have := (S.mem_image_iff (R.Ioo_subset) hv ht).mp (R.end_lost j ⟨orig,out⟩)
  linarith [this.2]

/-- In every collar the residual middle is the product slab `t ≤ -δ`. -/
theorem middle_chart {j : ι} {v : V j} (hv : v ∈ K j) {t : ℝ} (ht : t ∈ Ioo (-η) η) :
    Φ j (v,t) ∈ Dm \ ⋃ k, Φ k '' (K k ×ˢ Ioo (-δ) δ) ↔ t ≤ -δ := by
  constructor
  · rintro ⟨hD,out⟩
    have neg := (S.mid j v hv t ht).mp (R.mid_subset hD)
    by_contra big
    exact out (mem_iUnion.mpr ⟨j,(v,t),⟨hv,⟨not_le.mp big,by linarith [R.pos]⟩⟩,rfl⟩)
  · intro deep
    refine ⟨R.middle_deep S hv ht deep,fun hit => ?_⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp hit
    by_cases eq : j = k
    · subst eq
      have := (S.mem_image_iff (R.Ioo_subset) hv ht).mp hk
      linarith [this.1]
    · exact S.notMem_image_of_ne eq (R.Ioo_subset) hv ht hk

/-- In its collar a residual end is the product slab `δ ≤ t`. -/
theorem end_chart {j : ι} {v : V j} (hv : v ∈ K j) {t : ℝ} (ht : t ∈ Ioo (-η) η) :
    Φ j (v,t) ∈ Sh j \ Φ j '' (K j ×ˢ Ioo (-δ) δ) ↔ δ ≤ t := by
  constructor
  · rintro ⟨hD,out⟩
    have nonneg := (S.ends j v hv t ht).mp (R.end_subset j hD)
    by_contra small
    exact out ⟨(v,t),⟨hv,⟨by linarith [R.pos],not_le.mp small⟩⟩,rfl⟩
  · intro deep
    refine ⟨R.end_deep S hv ht deep,fun hit => ?_⟩
    have := (S.mem_image_iff (R.Ioo_subset) hv ht).mp hit
    linarith [this.2]

/-- **Reassembly.** The residual middle, the closed cylinders and the
residual ends cover exactly the original middle and ends. -/
theorem cover :
    (Dm \ ⋃ k, Φ k '' (K k ×ˢ Ioo (-δ) δ)) ∪ (⋃ j, Φ j '' (K j ×ˢ Icc (-δ) δ)) ∪
      (⋃ j, Sh j \ Φ j '' (K j ×ˢ Ioo (-δ) δ)) = Mid ∪ ⋃ j, End j := by
  have open_closed (j : ι) : Φ j '' (K j ×ˢ Ioo (-δ) δ) ⊆ Φ j '' (K j ×ˢ Icc (-δ) δ) :=
    image_mono (prod_mono_right Ioo_subset_Icc_self)
  apply Subset.antisymm
  · rintro x ((h|h)|h)
    · exact Or.inl (R.mid_subset h.1)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      rcases S.cylinder_subset R.lt j hj with a|a
      · exact Or.inl a
      · exact Or.inr (mem_iUnion.mpr ⟨j,a⟩)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨j,R.end_subset j hj.1⟩)
  · rintro x (h|h)
    · by_cases core : x ∈ ⋃ k, Φ k '' (K k ×ˢ Ioo (-δ) δ)
      · obtain ⟨k,hk⟩ := mem_iUnion.mp core
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨k,open_closed k hk⟩))
      by_cases kept : x ∈ Dm
      · exact Or.inl (Or.inl ⟨kept,core⟩)
      · exact (core (R.mid_lost ⟨h,kept⟩)).elim
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      by_cases core : x ∈ Φ j '' (K j ×ˢ Ioo (-δ) δ)
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j,open_closed j core⟩))
      by_cases kept : x ∈ Sh j
      · exact Or.inr (mem_iUnion.mpr ⟨j,kept,core⟩)
      · exact (core (R.end_lost j ⟨hj,kept⟩)).elim

/-- The residual middle meets a closed cylinder exactly in its lower face. -/
theorem middle_face (j : ι) :
    (Dm \ ⋃ k, Φ k '' (K k ×ˢ Ioo (-δ) δ)) ∩ Φ j '' (K j ×ˢ Icc (-δ) δ) =
      Φ j '' (K j ×ˢ {-δ}) := by
  have hη := R.lt
  have hδ := R.pos
  ext x
  constructor
  · rintro ⟨res,⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    have wide : t ∈ Ioo (-η) η := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have deep := (R.middle_chart S hv wide).mp res
    exact ⟨(v,t),⟨hv,le_antisymm deep ht.1⟩,rfl⟩
  · rintro ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    obtain rfl : t = -δ := ht
    have wide : -δ ∈ Ioo (-η) η := ⟨by linarith,by linarith⟩
    exact ⟨(R.middle_chart S hv wide).mpr le_rfl,(v,-δ),⟨hv,⟨le_rfl,by linarith⟩⟩,rfl⟩

/-- A residual end meets its closed cylinder exactly in the upper face. -/
theorem end_face (j : ι) :
    (Sh j \ Φ j '' (K j ×ˢ Ioo (-δ) δ)) ∩ Φ j '' (K j ×ˢ Icc (-δ) δ) =
      Φ j '' (K j ×ˢ {δ}) := by
  have hη := R.lt
  have hδ := R.pos
  ext x
  constructor
  · rintro ⟨res,⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    have wide : t ∈ Ioo (-η) η := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have deep := (R.end_chart S hv wide).mp res
    exact ⟨(v,t),⟨hv,le_antisymm ht.2 deep⟩,rfl⟩
  · rintro ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    obtain rfl : t = δ := ht
    have wide : t ∈ Ioo (-η) η := ⟨by linarith,by linarith⟩
    exact ⟨(R.end_chart S hv wide).mpr le_rfl,(v,t),⟨hv,⟨by linarith,le_rfl⟩⟩,rfl⟩

/-- A residual end is disjoint from the cylinders of the other cuts. -/
theorem end_disjoint_cylinder {j k : ι} (ne : j ≠ k) :
    Disjoint (Sh j \ Φ j '' (K j ×ˢ Ioo (-δ) δ)) (Φ k '' (K k ×ˢ Icc (-δ) δ)) := by
  have hη := R.lt
  refine (S.far j k ne).mono (fun x hx => R.end_subset j hx.1) (image_mono (prod_mono_right ?_))
  exact Icc_subset_Ioo (by linarith) hη

omit S in
/-- If the middle meets an end only in the central slice of its collar, the
residual middle and that residual end are disjoint: the pieces are joined
only through the cylinder. -/
theorem residual_disjoint (j : ι) (cut : Mid ∩ End j ⊆ Φ j '' (K j ×ˢ {0})) :
    Disjoint (Dm \ ⋃ k, Φ k '' (K k ×ˢ Ioo (-δ) δ)) (Sh j \ Φ j '' (K j ×ˢ Ioo (-δ) δ)) := by
  have hδ := R.pos
  refine disjoint_left.mpr fun x hm he => he.2 ?_
  have zero : ({0} : Set ℝ) ⊆ Ioo (-δ) δ := by
    intro t ht
    obtain rfl : t = 0 := ht
    exact ⟨by linarith,hδ⟩
  exact image_mono (prod_mono_right zero) (cut ⟨R.mid_subset hm.1,R.end_subset j he.1⟩)

omit S in
/-- **The residual middle does not depend on the rounding.** It is the
original middle without the open cylinders. -/
theorem residual_middle_eq :
    Dm \ ⋃ k, Φ k '' (K k ×ˢ Ioo (-δ) δ) = Mid \ ⋃ k, Φ k '' (K k ×ˢ Ioo (-δ) δ) := by
  ext x
  constructor
  · rintro ⟨h,out⟩
    exact ⟨R.mid_subset h,out⟩
  · rintro ⟨h,out⟩
    exact ⟨by_contra fun no => out (R.mid_lost ⟨h,no⟩),out⟩

omit S in
/-- **A residual end does not depend on the rounding.** It is the original
end without its open cylinder. -/
theorem residual_end_eq (j : ι) :
    Sh j \ Φ j '' (K j ×ˢ Ioo (-δ) δ) = End j \ Φ j '' (K j ×ˢ Ioo (-δ) δ) := by
  ext x
  constructor
  · rintro ⟨h,out⟩
    exact ⟨R.end_subset j h,out⟩
  · rintro ⟨h,out⟩
    exact ⟨by_contra fun no => out (R.end_lost j ⟨h,no⟩),out⟩

end ConfinedRoundings
end Product

end ExtendibilityPaper.SectionNine.StandardMerging.CutReassembly

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutReassembly.smoothMax_nonpos_of_deep,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutReassembly.rounded_inter_iff,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutReassembly.gap_of_halfPlane,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutReassembly.halfPlane_iff,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutReassembly.middle_face_iff,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutReassembly.end_face_iff,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutReassembly.cornerStraighten,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutReassembly.ConfinedRoundings.middle_deep,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutReassembly.ConfinedRoundings.end_deep,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutReassembly.ConfinedRoundings.middle_chart,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutReassembly.ConfinedRoundings.end_chart,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutReassembly.ConfinedRoundings.cover,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutReassembly.ConfinedRoundings.middle_face,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutReassembly.ConfinedRoundings.end_face,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutReassembly.ConfinedRoundings.end_disjoint_cylinder,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutReassembly.ConfinedRoundings.residual_disjoint,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutReassembly.ConfinedRoundings.residual_middle_eq,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutReassembly.ConfinedRoundings.residual_end_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
