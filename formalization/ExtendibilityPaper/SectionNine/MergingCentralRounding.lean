import ExtendibilityPaper.SectionNine.MergingCentralDiskComparison

/-! The local profile of the rounded disk at a material cut is exactly the
planar rounding in the same smooth chart that describes the unrounded piece. -/
noncomputable section
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
variable {b c : ℝ} (H : TubeData F i ν s b c)
local notation "U" => seamTop F outN outTube b
local notation "V" => fun j => seamWall F outN outTube (F.boundaryMap '' rim i j) b
local notation "ray" => F.outerBoundaryMap ν hs tube
local notation "T" => roundedTubeBody F i ν hs tube b c
local notation "middle" => centralCutRegion F i ν hs tube b
local notation "endBody" => fun χ => loweredBody F i ν hs tube b c χ (b/16)

include H in
theorem rounding_at_cut {χ : Ambient d → ℝ} (bound : ∀ y,χ y∈Icc 0 1)
    (sel : SelectsCutCaps F i ν hs tube b χ) (j : Bool) (q : Boundary d) (hq : q∈cap i j)
    (edge : V j (ray (7*b/16) q)=0) :
    let x := ray (7*b/16) q
    ∀ᶠ y in 𝓝 x, y∈endBody χ ↔ smoothMax (c*b) (U y+b/16) (V j y)≤0 := by
  intro x
  have hb := H.hb
  have bs := H.hbs
  have height := F.signedNormalHeight_normalTube outN outTube q (7*b/16)
    (by rw [abs_of_pos (by positivity)]; linarith)
  have top : U x= -b/16 := by
    change F.signedNormalHeight outN outTube _-b/2= -b/16
    change F.signedNormalHeight outN outTube x=7*b/16 at height
    rw [height]; ring
  have ep := mul_pos H.hc0 hb
  have near : infDist x (F.boundaryMap '' rim i j)<3*b/4 := by
    by_contra! far
    have eq := roundedTrench_eq_seamTop_of_far F outN outTube hb H.hc0 H.hc1 (by linarith : 5*b/8≤ infDist x (F.boundaryMap '' rim i j))
    have le := (le_smoothMax_right ep _ _).trans_eq eq
    change V j x≤U x at le
    change V j x=0 at edge
    linarith
  have walls (k : Bool) : V k x≤b/32 := by
    by_cases same : k=j
    · subst k; change V j x=0 at edge; linarith
    · have other : k= !j := by cases j <;> cases k <;> simp_all
      subst k
      have far := far_other_rim F i ν H near
      have eq := roundedTrench_eq_seamTop_of_far F outN outTube hb H.hc0 H.hc1 far
      have le := (le_smoothMax_right ep _ _).trans_eq eq
      change V (!j) x≤U x at le
      linarith
  have one := ((sel q (7*b/16) (abs_le.mpr ⟨by linarith,by linarith⟩) walls).1 ⟨j,hq⟩)
  have localTube := isOpen_thickening.mem_nhds (show x∈thickening s (range F.boundaryMap) from
    thickening_subset_of_subset s (image_subset_range _ _) (mem_rim_tube_of_near F i ν H near))
  have close := (continuous_infDist_pt _).continuousAt.eventually (gt_mem_nhds near)
  filter_upwards [one,localTube,close] with y hy ht hnear
  rw [mem_loweredBody_iff_of_tube F i ν hs tube H bound (show b/16∈Icc 0 (b/16) from ⟨by positivity,le_rfl⟩) ht,
    loweredTop_eq_of_near F i ν hs tube H j (by rw [hy,mul_one]; linarith) hnear]
  simp [loweredWall,hy]

include H in
/-- One smoothly embedded disk rounds the middle of the actual tube.
The disk lies inside the cut piece, their difference has explicit support,
and the rounding on every edge has the prescribed two-dimensional profile. -/
theorem exists_middle_rounding (hb8 : b≤s/8) (hc : c≤1/128) :
    ∃ D : SmoothDiskEmbedding d, D.image⊆T ∩ middle ∧
      (∀ x∈(T ∩ middle) \ D.image,
        ∃ (q : Boundary d) (n : ℝ) (j : Bool), q∈cap i j ∧ ray n q=x ∧
          7*b/16-2*(c*b)<n ∧ n≤7*b/16 ∧ -2*(c*b)<V j x ∧ V j x≤0) ∧
      ∀ (j : Bool) (q : Boundary d), q∈cap i j → V j (ray (7*b/16) q)=0 →
        ∀ᶠ y in 𝓝 (ray (7*b/16) q), y∈D.image ↔ smoothMax (c*b) (U y+b/16) (V j y)≤0 := by
  obtain ⟨χ,_,bound,sel,D,eq⟩ := loweredBody_smooth_disk F i ν hs tube H hb8 hc
  refine ⟨D,?_⟩
  rw [eq]
  exact ⟨lowered_subset_middle F i ν hs tube H bound sel,
    fun _ hx => middle_diff_lowered F i ν hs tube H bound sel hc hx.1 hx.2,
    fun j q hq edge => rounding_at_cut F i ν hs tube H bound sel j q hq edge⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_middle_rounding
