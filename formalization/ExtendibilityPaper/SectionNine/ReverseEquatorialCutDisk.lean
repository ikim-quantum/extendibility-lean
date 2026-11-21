import ExtendibilityPaper.SectionNine.ReverseEquatorialCutGraph
import ExtendibilityPaper.SectionNine.ReverseEquatorialCutCorrection
import ExtendibilityPaper.Geometry.SmoothedBaseBoundaryReach
import ExtendibilityPaper.Geometry.SmoothedRoundedLensDiffeomorph

/-! # The equatorial cut of the actual smooth replacement

The cut is the graph of the midpoint of the two smoothed sheets over the
smoothed base disk, corrected near the rim by nearest projection onto the
base boundary. It is an embedded closed disk inside the rounded lens. Its
boundary is the midpoint equator of the replacement, on the vertical side
cylinder. Near the rim the cut consists of horizontal normal segments
issuing from the equator, so its distance to the boundary of the body is
its horizontal depth. It keeps a uniform distance from the upper and lower
faces, and the two closed pieces of the body on either side of it are
topological closed balls. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology
open scoped ContDiff NNReal
namespace ExtendibilityPaper.SectionNine.ReverseEquatorialCut
open ExtendibilityPaper.Geometry

variable (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))

/-- The boundary of the smoothed base disk. -/
def baseRim : Set (Ambient d) := smoothedSheetBase d ρ f '' sphere (0:Ambient d) 1

/-- The smoothed base disk. -/
def baseDisk : Set (Ambient d) := smoothedSheetBase d ρ f '' closedBall (0:Ambient d) 1

/-- The proved reach of the base boundary. -/
def baseReach : ℝ := smoothedBaseReachCoefficient d * ρ

include hρ hf in
theorem continuous_base : Continuous (smoothedSheetBase d ρ f) :=
  (smoothNearIdentityAtScale_contDiff d hρ (diskSheetBase_lipschitz_deviation hf)).continuous

include hρ hf in
theorem injective_base : Function.Injective (smoothedSheetBase d ρ f) :=
  (smoothNearIdentityAtScaleDiffeomorph d ρ (diskSheetBase f) hρ
    (diskSheetBase_lipschitz_deviation hf)).injective

include hρ hf in
theorem isCompact_baseRim : IsCompact (baseRim d ρ f) :=
  (isCompact_sphere _ _).image (continuous_base d ρ hρ f hf)

theorem baseRim_subset_baseDisk : baseRim d ρ f ⊆ baseDisk d ρ f :=
  image_mono sphere_subset_closedBall

include hρ in
theorem baseReach_pos : 0 < baseReach d ρ := mul_pos (smoothedBaseReachCoefficient_pos d) hρ

include hρ hf in
theorem baseRim_hasReach (hρ₁ : ρ ≤ 1) : HasReach (baseRim d ρ f) (baseReach d ρ) :=
  smoothedSheetBase_unique_nearest d hρ hρ₁ f hf

theorem side_zero_iff (z : Ambient d) :
    smoothedLensSide d ρ hρ f hf z = 0 ↔ z ∈ baseRim d ρ f :=
  smoothedLensSide_zero_iff d ρ hρ f hf z

theorem side_nonpos_iff (z : Ambient d) :
    smoothedLensSide d ρ hρ f hf z ≤ 0 ↔ z ∈ baseDisk d ρ f :=
  smoothedLensSide_nonpos_iff d ρ hρ f hf z

theorem side_level_eq : {x | smoothedLensSide d ρ hρ f hf x = 0} = baseRim d ρ f :=
  Set.ext (side_zero_iff d ρ hρ f hf)

/-- The foot of a base point on the base boundary. -/
def foot (z : Ambient d) : Ambient d :=
  NearestPoint.extension (isCompact_baseRim d ρ hρ f hf) (baseReach d ρ) z

/-- The corrected midpoint height of the cut. -/
def cutHeight (w : ℝ) : Ambient d → ℝ :=
  correctedHeight (isCompact_baseRim d ρ hρ f hf) (baseReach d ρ) w
    (smoothedEquatorHeight d ρ f g hf hg)

/-- The point of the cut over a base point. -/
def cutPoint (w : ℝ) (z : Ambient d) : WithLp 2 (Ambient d × ℝ) :=
  graphPoint (cutHeight d ρ hρ f g hf hg w) z

/-- The equatorial cut. -/
def cut (w : ℝ) : Set (WithLp 2 (Ambient d × ℝ)) :=
  cutPoint d ρ hρ f g hf hg w '' baseDisk d ρ f

local notation "μ" => smoothedEquatorHeight d ρ f g hf hg
local notation "lo" => smoothedSheetHeight d ρ f hf
local notation "up" => smoothedSheetHeight d ρ g hg
local notation "σ" => smoothedLensSide d ρ hρ f hf
local notation "S" => baseRim d ρ f
local notation "Z" => baseDisk d ρ f

theorem equatorHeight_eq (z : Ambient d) : μ z = (lo z + up z)/2 := by
  simp only [smoothedEquatorHeight, smul_eq_mul]
  ring

variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)
variable {η b w : ℝ}

section Bounds
variable (hw : 0 < w)
include hfg horder hw

theorem cutHeight_lower (z : Ambient d) : lo z - w ≤ cutHeight d ρ hρ f g hf hg w z := by
  have h := abs_le.mp (abs_correctedHeight_sub_le_width (isCompact_baseRim d ρ hρ f hf)
    (baseReach d ρ) hw (smoothedEquatorHeight_spec d hρ f g hf hg).2.1 z)
  have hle := smoothedSheetHeight_le ρ hf hg hfg horder z
  have hm := equatorHeight_eq d ρ f g hf hg z
  simp only [NNReal.coe_one, one_mul] at h
  unfold cutHeight
  linarith [h.1]

theorem cutHeight_upper (z : Ambient d) : cutHeight d ρ hρ f g hf hg w z ≤ up z + w := by
  have h := abs_le.mp (abs_correctedHeight_sub_le_width (isCompact_baseRim d ρ hρ f hf)
    (baseReach d ρ) hw (smoothedEquatorHeight_spec d hρ f g hf hg).2.1 z)
  have hle := smoothedSheetHeight_le ρ hf hg hfg horder z
  have hm := equatorHeight_eq d ρ f g hf hg z
  simp only [NNReal.coe_one, one_mul] at h
  unfold cutHeight
  linarith [h.2]

end Bounds

theorem cutHeight_of_mem_rim (w : ℝ) {z : Ambient d} (hz : z ∈ S) :
    cutHeight d ρ hρ f g hf hg w z = μ z :=
  correctedHeight_of_mem _ (baseReach_pos d ρ hρ) w _ hz

theorem continuous_cutHeight (hρ₁ : ρ ≤ 1) (hw : 0 < w) (hwR : w < baseReach d ρ) :
    Continuous (cutHeight d ρ hρ f g hf hg w) :=
  continuous_correctedHeight _ hw hwR (baseRim_hasReach d ρ hρ f hf hρ₁)
    (smoothedEquatorHeight_spec d hρ f g hf hg).1.continuous

section Body
variable (hη : 0 < η) (hw : 0 < w) (hwb : 2*w + 2*η ≤ b)
include hfg horder hη hw hwb

/-- The cut point over a base point lies in the body exactly over the
base disk. -/
theorem cutPoint_mem_lens_iff (z : Ambient d) :
    cutPoint d ρ hρ f g hf hg w z ∈ smoothedRoundedLens d ρ hρ f g hf hg η b ↔ z ∈ Z := by
  rw [← side_nonpos_iff d ρ hρ f hf]
  exact graph_mem_lens_iff hη (by linarith)
    (cutHeight_lower d ρ hρ f g hf hg hfg horder hw z)
    (cutHeight_upper d ρ hρ f g hf hg hfg horder hw z)

/-- The cut lies in the body. -/
theorem cut_subset_lens :
    cut d ρ hρ f g hf hg w ⊆ smoothedRoundedLens d ρ hρ f g hf hg η b := by
  rintro _ ⟨z, hz, rfl⟩
  exact (cutPoint_mem_lens_iff d ρ hρ f g hf hg hfg horder hη hw hwb z).mpr hz

/-- A cut point is on the boundary of the body exactly over the base rim. -/
theorem cutPoint_boundary_iff (z : Ambient d) :
    smoothedRoundedLensFunction d ρ hρ f g hf hg η b (cutPoint d ρ hρ f g hf hg w z) = 0 ↔
      z ∈ S := by
  rw [← side_zero_iff d ρ hρ f hf]
  exact graph_boundary_iff hη (by linarith)
    (cutHeight_lower d ρ hρ f g hf hg hfg horder hw z)
    (cutHeight_upper d ρ hρ f g hf hg hfg horder hw z)

/-- The boundary of the cut is exactly the physical rim: the cut meets the
boundary of the body in the midpoint equator of the replacement. -/
theorem cut_inter_boundary :
    cut d ρ hρ f g hf hg w ∩ {p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p = 0} =
      smoothedEquator d ρ f g hf hg := by
  ext p
  constructor
  · rintro ⟨⟨z, _, rfl⟩, hp⟩
    have hz := (cutPoint_boundary_iff d ρ hρ f g hf hg hfg horder hη hw hwb z).mp hp
    obtain ⟨x, hx, rfl⟩ := hz
    refine ⟨x, hx, ?_⟩
    change WithLp.toLp 2 (smoothedSheetBase d ρ f x, μ (smoothedSheetBase d ρ f x)) =
      WithLp.toLp 2 (smoothedSheetBase d ρ f x,
        cutHeight d ρ hρ f g hf hg w (smoothedSheetBase d ρ f x))
    rw [cutHeight_of_mem_rim d ρ hρ f g hf hg w ⟨x, hx, rfl⟩]
  · rintro ⟨x, hx, rfl⟩
    have hz : smoothedSheetBase d ρ f x ∈ S := ⟨x, hx, rfl⟩
    have he : graphEquatorMap (smoothedSheetBase d ρ f) μ x =
        cutPoint d ρ hρ f g hf hg w (smoothedSheetBase d ρ f x) := by
      change WithLp.toLp 2 (smoothedSheetBase d ρ f x, μ (smoothedSheetBase d ρ f x)) =
        WithLp.toLp 2 (smoothedSheetBase d ρ f x,
          cutHeight d ρ hρ f g hf hg w (smoothedSheetBase d ρ f x))
      rw [cutHeight_of_mem_rim d ρ hρ f g hf hg w hz]
    rw [he]
    exact ⟨⟨_, baseRim_subset_baseDisk d ρ f hz, rfl⟩,
      (cutPoint_boundary_iff d ρ hρ f g hf hg hfg horder hη hw hwb _).mpr hz⟩

/-- Near the rim the defining function of the body restricts on the cut to
the side function of the base. -/
theorem lens_cutPoint_eq_side {z : Ambient d} (hz : -(η/2) ≤ σ z) :
    smoothedRoundedLensFunction d ρ hρ f g hf hg η b (cutPoint d ρ hρ f g hf hg w z) = σ z :=
  lens_graph_eq_side hη (by linarith)
    (cutHeight_lower d ρ hρ f g hf hg hfg horder hw z)
    (cutHeight_upper d ρ hρ f g hf hg hfg horder hw z) hz

/-- Transversality of the cut to the side cylinder, with the quantitative
lower bound of the side function. -/
theorem cut_transverse (hηsmall : η ≤ 1/8) {z : Ambient d} (hz : -(η/2) < σ z) :
    fderiv ℝ (fun x => smoothedRoundedLensFunction d ρ hρ f g hf hg η b
        (cutPoint d ρ hρ f g hf hg w x)) z = fderiv ℝ σ z ∧
      (1/2:ℝ) ≤ ‖fderiv ℝ σ z‖ := by
  refine ⟨fderiv_lens_graph hη (by linarith) (smoothedLensSide_contDiff d ρ hρ f hf).continuous
    (cutHeight_lower d ρ hρ f g hf hg hfg horder hw)
    (cutHeight_upper d ρ hρ f g hf hg hfg horder hw) hz, ?_⟩
  exact nearIdentityDiskDefiningFunction_derivative_bound_below _
    (smoothNearIdentityAtScale_contDiff d hρ (diskSheetBase_lipschitz_deviation hf)) hηsmall
    (show -2*η ≤ smoothedLensSide d ρ hρ f hf z by linarith)

/-- Uniform clearance of the cut from the upper and lower faces of the
body: every boundary point closer than the clearance is on the vertical
side cylinder, inside the product slab. -/
theorem boundary_near_cut (z : Ambient d) {q : WithLp 2 (Ambient d × ℝ)}
    (hq : smoothedRoundedLensFunction d ρ hρ f g hf hg η b q = 0)
    (hd : dist (cutPoint d ρ hρ f g hf hg w z) q < (b - 2*η - w)/2) :
    q.fst ∈ S ∧ lo q.fst - b + 2*η ≤ q.snd ∧ q.snd ≤ up q.fst + b - 2*η := by
  have h := boundary_near_cut_on_cylinder (ψ := σ) hη (smoothedSheetHeight_spec d hρ f hf).2.1
    (smoothedSheetHeight_spec d hρ g hg).2.1
    (cutHeight_lower d ρ hρ f g hf hg hfg horder hw z)
    (cutHeight_upper d ρ hρ f g hf hg hfg horder hw z) hq hd
  exact ⟨(side_zero_iff d ρ hρ f hf _).mp h.1, h.2⟩

/-- The same clearance for the upper face. -/
theorem cut_clearance_upper (z : Ambient d) {q : WithLp 2 (Ambient d × ℝ)}
    (hq : up q.fst + b - 2*η ≤ q.snd) :
    (b - 2*η - w)/2 ≤ dist (cutPoint d ρ hρ f g hf hg w z) q :=
  clearance_upper (smoothedSheetHeight_spec d hρ g hg).2.1
    (cutHeight_upper d ρ hρ f g hf hg hfg horder hw z) hq

/-- The same clearance for the lower face. -/
theorem cut_clearance_lower (z : Ambient d) {q : WithLp 2 (Ambient d × ℝ)}
    (hq : q.snd ≤ lo q.fst - b + 2*η) :
    (b - 2*η - w)/2 ≤ dist (cutPoint d ρ hρ f g hf hg w z) q :=
  clearance_lower (smoothedSheetHeight_spec d hρ f hf).2.1
    (cutHeight_lower d ρ hρ f g hf hg hfg horder hw z) hq

/-- The distance from a cut point to the boundary of the body is at least
the smaller of its horizontal depth and the uniform clearance. -/
theorem cutPoint_infDist_boundary_ge (z : Ambient d) :
    min (infDist z S) ((b - 2*η - w)/2) ≤ infDist (cutPoint d ρ hρ f g hf hg w z)
      {p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p = 0} := by
  rcases ({p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p = 0}).eq_empty_or_nonempty
    with he | hne
  · rw [he, infDist_empty]
    by_cases hS : (S).Nonempty
    · obtain ⟨y, hy⟩ := hS
      have hmem : cutPoint d ρ hρ f g hf hg w y ∈
          ({p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p = 0} : Set _) :=
        (cutPoint_boundary_iff d ρ hρ f g hf hg hfg horder hη hw hwb y).mpr hy
      rw [he] at hmem
      exact absurd hmem (notMem_empty _)
    · rw [not_nonempty_iff_eq_empty.mp hS, infDist_empty]
      exact min_le_left _ _
  · rw [le_infDist hne]
    intro q hq
    have h := cut_dist_boundary_ge (ψ := σ) hη (smoothedSheetHeight_spec d hρ f hf).2.1
      (smoothedSheetHeight_spec d hρ g hg).2.1
      (cutHeight_lower d ρ hρ f g hf hg hfg horder hw z)
      (cutHeight_upper d ρ hρ f g hf hg hfg horder hw z) hq
    rw [side_level_eq d ρ hρ f hf] at h
    exact h

end Body

section Ribbon
variable (hη : 0 < η) (hw : 0 < w) (hwR : w < baseReach d ρ) (hwb : 2*w + 2*η ≤ b)
include hfg horder hη hw hwR hwb

/-- Within half the width the cut is the horizontal normal ribbon of the
equator. The cut point has the height of the equator point over its foot,
this equator point is its nearest boundary point, and the distance to the
boundary of the body is the horizontal depth. -/
theorem cut_ribbon (hηb : 2*η ≤ b) {z : Ambient d} (hne : (S).Nonempty)
    (hz : infDist z S ≤ w/2) :
    foot d ρ hρ f hf z ∈ S ∧
    cutPoint d ρ hρ f g hf hg w z = WithLp.toLp 2 (z, μ (foot d ρ hρ f hf z)) ∧
    (WithLp.toLp 2 (foot d ρ hρ f hf z, μ (foot d ρ hρ f hf z)) : WithLp 2 (Ambient d × ℝ)) ∈
      smoothedEquator d ρ f g hf hg ∧
    dist (cutPoint d ρ hρ f g hf hg w z)
      (WithLp.toLp 2 (foot d ρ hρ f hf z, μ (foot d ρ hρ f hf z))) = infDist z S ∧
    infDist (cutPoint d ρ hρ f g hf hg w z)
      {p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p = 0} = infDist z S := by
  have hmem : z ∈ thickening (baseReach d ρ) S :=
    (mem_thickening_iff_infDist_lt hne).mpr (by linarith)
  have hfoot : foot d ρ hρ f hf z ∈ S := extension_mem _ hmem
  have hpt : cutPoint d ρ hρ f g hf hg w z = WithLp.toLp 2 (z, μ (foot d ρ hρ f hf z)) := by
    change WithLp.toLp 2 (z, cutHeight d ρ hρ f g hf hg w z) = _
    unfold cutHeight
    rw [correctedHeight_of_near _ _ hw _ hz]
    rfl
  have heq : (WithLp.toLp 2 (foot d ρ hρ f hf z, μ (foot d ρ hρ f hf z)) :
      WithLp 2 (Ambient d × ℝ)) ∈ smoothedEquator d ρ f g hf hg := by
    obtain ⟨x, hx, hxe⟩ := hfoot
    exact ⟨x, hx, by rw [← hxe]; rfl⟩
  have hdist : dist (cutPoint d ρ hρ f g hf hg w z)
      (WithLp.toLp 2 (foot d ρ hρ f hf z, μ (foot d ρ hρ f hf z))) = infDist z S := by
    rw [hpt, dist_same_height]
    exact dist_extension _ hmem
  refine ⟨hfoot, hpt, heq, hdist, ?_⟩
  have hlevel := smoothedEquator_subset_roundedLens_level hρ hf hg hfg horder hη hηb heq
  apply le_antisymm
  · rw [← hdist]
    exact infDist_le_dist_of_mem hlevel
  · have h := cutPoint_infDist_boundary_ge d ρ hρ f g hf hg hfg horder hη hw hwb z
    have hmin : infDist z S ≤ min (infDist z S) ((b - 2*η - w)/2) :=
      le_min le_rfl (by linarith)
    exact hmin.trans h

/-- The cut leaves the open collar of the boundary of the body exactly at
horizontal depth equal to the collar width. -/
theorem cutPoint_mem_collar_iff (hηb : 2*η ≤ b) {a : ℝ} (ha : a ≤ w/2) (hne : (S).Nonempty)
    (z : Ambient d) :
    cutPoint d ρ hρ f g hf hg w z ∈ thickening a
      {p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p = 0} ↔ infDist z S < a := by
  obtain ⟨y, hy⟩ := hne
  have hlevel : ({p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p = 0} : Set _).Nonempty :=
    ⟨_, (cutPoint_boundary_iff d ρ hρ f g hf hg hfg horder hη hw hwb y).mpr hy⟩
  rw [mem_thickening_iff_infDist_lt hlevel]
  constructor
  · intro h
    have hge := cutPoint_infDist_boundary_ge d ρ hρ f g hf hg hfg horder hη hw hwb z
    by_contra hcon
    have h1 : a ≤ min (infDist z S) ((b - 2*η - w)/2) :=
      le_min (not_lt.mp hcon) (by linarith)
    linarith
  · intro h
    rw [(cut_ribbon d ρ hρ f g hf hg hfg horder hη hw hwR hwb hηb ⟨y, hy⟩
      (by linarith : infDist z S ≤ w/2)).2.2.2.2]
    exact h

/-- The part of the cut outside the open collar of the boundary is the
graph over the base points of depth at least the collar width, and it lies
in the core of the body. -/
theorem cut_diff_collar (hηb : 2*η ≤ b) {a : ℝ} (ha : a ≤ w/2) (hne : (S).Nonempty) :
    cut d ρ hρ f g hf hg w \ thickening a
        {p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p = 0} =
      cutPoint d ρ hρ f g hf hg w '' {z | z ∈ Z ∧ a ≤ infDist z S} ∧
    cut d ρ hρ f g hf hg w \ thickening a
        {p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p = 0} ⊆
      smoothedRoundedLens d ρ hρ f g hf hg η b \ thickening a
        {p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p = 0} := by
  constructor
  · ext p
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hp⟩
      exact ⟨z, ⟨hz, not_lt.mp fun h => hp
        ((cutPoint_mem_collar_iff d ρ hρ f g hf hg hfg horder hη hw hwR hwb hηb ha hne z).mpr h)⟩,
        rfl⟩
    · rintro ⟨z, ⟨hz, hza⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, fun h => not_lt.mpr hza
        ((cutPoint_mem_collar_iff d ρ hρ f g hf hg hfg horder hη hw hwR hwb hηb ha hne z).mp h)⟩
  · exact sdiff_subset_sdiff_left (cut_subset_lens d ρ hρ f g hf hg hfg horder hη hw hwb)

end Ribbon

end ExtendibilityPaper.SectionNine.ReverseEquatorialCut

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.cutPoint_mem_lens_iff,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.cut_subset_lens,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.cutPoint_boundary_iff,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.cut_inter_boundary,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.lens_cutPoint_eq_side,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.cut_transverse,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.boundary_near_cut,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.cut_clearance_upper,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.cut_clearance_lower,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.cutPoint_infDist_boundary_ge,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.cut_ribbon,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.cutPoint_mem_collar_iff,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.cut_diff_collar,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.continuous_cutHeight] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
