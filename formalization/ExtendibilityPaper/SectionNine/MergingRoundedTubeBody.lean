import ExtendibilityPaper.SectionNine.MergingTrenchSupport
import ExtendibilityPaper.SectionNine.MergingRoundedTrench

/-! Simultaneously cut the two rounded trenches in the physical parallel
ball. The scalar cuts automatically localize well inside the erased region. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
open scoped InnerProductSpace ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0<s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

/-- The outward signed height, including its totalized value off the normal
tube, never exceeds the offset depth on the entire parallel ball. -/
theorem signedHeight_le_on_parallel_ball {b : ℝ} (hb : 0≤b) {x : Ambient d}
    (inside : x∈cthickening b F.image) : F.signedNormalHeight outN outTube x≤b := by
  by_cases h : x∈thickening s (range F.boundaryMap)
  · let q := F.toImmersedRegion.normalTubeCoordinates outN outTube ⟨x,h⟩
    have eq : F.normalRay outN q.val.1 q.val.2=x :=
      F.toImmersedRegion.normalTubeCoordinates_right outN outTube ⟨x,h⟩
    rw [F.signedNormalHeight_eq_coordinate outN outTube h]
    have dst := F.infDist_image_normalRay ν hs tube q.val.1 q.val.2 (abs_lt.mpr q.property.2)
    rw [eq] at dst
    have bd : infDist x F.image≤b := (ENNReal.le_ofReal_iff_toReal_le
      (infEDist_ne_top (F.interior_image_nonempty.mono interior_subset)) hb).mp inside
    exact (le_max_right _ _).trans (dst ▸ bd)
  · simpa [SmoothDiskEmbedding.signedNormalHeight,h] using hb

/-- Positivity of the rounded maximum can remove a point of the filled
ball only within five eighths of the trench scale of its physical rim. -/
theorem rounded_cut_localizes {K : Set (Ambient d)} (hne : K.Nonempty) {b c : ℝ}
    (hb : 0<b) (hc : 0<c) (small : c≤1/32) {x : Ambient d}
    (inside : x∈cthickening (b/2) F.image)
    (removed : 0<roundedTrench F outN outTube K b c x) : x∈thickening (5*b/8) K := by
  let u := seamTop F outN outTube b x
  let v := seamWall F outN outTube K b x
  have height := signedHeight_le_on_parallel_ball F ν hs tube (show 0≤b/2 by positivity) inside
  have hu : u≤0 := sub_nonpos.mpr height
  have hε := mul_pos hc hb
  change 0<smoothMax (c*b) u v at removed
  have slope : -(c*b)<v := by
    by_contra! hv
    by_cases dom : v+c*b≤u
    · rw [smoothMax_of_le hε dom] at removed
      linarith
    · have e := smoothMax_le_add hε (le_of_not_ge dom)
      linarith
  have eq : v*b=b^2/16-infDist x K^2+b*F.signedNormalHeight outN outTube x-b^2/4 := by
    dsimp [v,seamWall,trenchFunction]
    field_simp
    ring
  have bound := mul_lt_mul_of_pos_right slope hb
  rw [eq] at bound
  rw [mem_thickening_iff_infDist_lt hne]
  by_contra! far
  have sq := mul_self_le_mul_self (show 0≤5*b/8 by positivity) far
  nlinarith [mul_le_mul_of_nonneg_left height hb.le,
    mul_le_mul_of_nonneg_right small (sq_nonneg b),sq_pos_of_pos hb]

/-- The actual filled tube uses the two scalar sublevel inequalities,
with the normal height measured in the outward orientation. -/
def roundedTubeBody (b c : ℝ) : Set (Ambient d) :=
  {x | x∈cthickening (b/2) F.image ∧ ∀ j, roundedTrench F outN outTube
    (F.boundaryMap '' rim i j) b c x≤0}

theorem roundedTubeBody_eq_trenchedBody (hd : 2≤d) {b c : ℝ} (hb : 0<b) (hc : 0<c)
    (small : c≤1/32) :
    roundedTubeBody F i ν hs tube b c = trenchedBody F i b
      (fun j => {x | 0<roundedTrench F outN outTube (F.boundaryMap '' rim i j) b c x}) := by
  ext x
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨hx,fun rem => rem.elim (fun l => (h false).not_gt l.2) (fun r => (h true).not_gt r.2)⟩
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun j => le_of_not_gt (fun rem => h ?_)⟩
    have close := rounded_cut_localizes F ν hs tube (physical_rim_nonempty F i hd j) hb hc small hx rem
    have clen := (thickening_subset_cthickening (5*b/8) _ close)
    have mem := cthickening_mono (by linarith : 5*b/8≤3*b/4) _ clen
    cases j
    · exact Or.inl ⟨mem,rem⟩
    · exact Or.inr ⟨mem,rem⟩

/-- The simultaneous rounded scalar cuts preserve the core, remove material
only in E, and leave a buffered outward cap face wherever the boundary
meets the closure of B. The trench width may be smaller than the width of
the physical input configuration. -/
theorem roundedTubeBody_regions (hd : 2≤d) {a b c : ℝ} (hb : 0<b) (fit : b≤a)
    (scale : a≤s/4) (hc : 0<c) (small : c≤1/32) :
    let T := roundedTubeBody F i ν hs tube b c
    (configuration F i a).C ⊆ T ∧ T ⊆ (configuration F i a).support ∧
    (∀ (outer inner : Bool → Set (Ambient d)), (∀ j, inner j ⊆ cthickening (b/2) (capImage F i j)) →
      ∀ j, outer j \ ((outer j \ interior (inner j)) ∪ T) ⊆ (configuration F i a).E) ∧
    ∀ x∈frontier T ∩ closure (configuration F i a).B, ∃ (j : Bool) (p : Boundary d),
      p∈cap i j ∧ F.outerBoundaryMap ν hs tube (b/2) p=x ∧
      ∀ n∈band i, a-b/2≤dist (F.boundaryMap p) (F.boundaryMap n) := by
  dsimp only
  rw [roundedTubeBody_eq_trenchedBody F i ν hs tube hd hb hc small]
  have regions := trenchedBody_regions F i hb fit
    (fun j => {x | 0<roundedTrench F outN outTube (F.boundaryMap '' rim i j) b c x})
  exact ⟨regions.1,regions.2.1,fun D I h => annuli_fill_outside_erased F i hb fit _ D I h,
    fun _ hx => trenchedBody_boundary_over_B F i ν hs tube hb fit scale _ hx.1 hx.2⟩

end ExtendibilityPaper.SectionNine.StandardMerging
