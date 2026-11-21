import ExtendibilityPaper.Geometry.OneSidedSeamModel
import ExtendibilityPaper.Geometry.OneSidedFlatProfile
import ExtendibilityPaper.Geometry.SmoothGraphShear

/-!
# An explicit smooth one-sided seam and its halfspace parametrization

Here the profile is the actual universal smooth transition, not supplied
smoothing data. The two physical pieces have precisely the intended overlap.
Their literal double is parametrized by a closed halfspace, with a smooth
physical map whose boundary is exactly the frontier of the union.
-/

noncomputable section
open Set Metric Topology
open scoped ContDiff

namespace ExtendibilityPaper.Geometry.SmoothOneSidedSeam

variable {E : Type*} (a : ℝ) (s b : E → ℝ)

def leftRegion : Set (E × ℝ) := OneSidedSeamModel.leftRegion (OneSidedFlatProfile.scaled a) s b
def rightRegion : Set (E × ℝ) := OneSidedSeamModel.rightRegion (OneSidedFlatProfile.scaled a) s b
def height : E → ℝ := OneSidedSeamModel.joinedHeight (OneSidedFlatProfile.scaled a) s b
def region : Set (E × ℝ) := OneSidedSeamModel.joinedRegion (OneSidedFlatProfile.scaled a) s b

variable {a} (ha : 0 < a)

include ha in
private theorem scaled_zero : ∀ t ≤ 0, OneSidedFlatProfile.scaled a t = 0 :=
  fun t ht => (OneSidedFlatProfile.scaled_zero_iff ha t).mpr ht

include ha in
theorem inter_eq_shared :
    leftRegion a s b ∩ rightRegion a s b = OneSidedSeamModel.sharedRegion b :=
  OneSidedSeamModel.inter_eq_shared _ s b (OneSidedFlatProfile.scaled_nonneg ha) (scaled_zero ha)

include ha in
theorem union_eq_region : leftRegion a s b ∪ rightRegion a s b = region a s b :=
  OneSidedSeamModel.union_eq_joined _ s b (OneSidedFlatProfile.scaled_nonneg ha) (scaled_zero ha)

include ha in
theorem height_eq_wall {x : E} (hx : s x = 0) : height a s b x = b x :=
  OneSidedSeamModel.joinedHeight_eq_wall _ s b (scaled_zero ha) hx

include ha in
/-- The two displacements together consume at most one amplitude, not two. -/
theorem height_bounds (x : E) : b x-a ≤ height a s b x ∧ height a s b x ≤ b x := by
  change b x-a ≤ b x-OneSidedFlatProfile.scaled a (s x)-OneSidedFlatProfile.scaled a (-s x) ∧
    b x-OneSidedFlatProfile.scaled a (s x)-OneSidedFlatProfile.scaled a (-s x) ≤ b x
  have h1 := OneSidedFlatProfile.scaled_nonneg ha (s x)
  have h2 := OneSidedFlatProfile.scaled_nonneg ha (-s x)
  have h3 := OneSidedFlatProfile.scaled_le ha (s x)
  have h4 := OneSidedFlatProfile.scaled_le ha (-s x)
  rcases OneSidedSeamModel.one_displacement_zero _ s (scaled_zero ha) x with he | he <;>
    constructor <;> linarith

include ha in
theorem shared_subset_region : OneSidedSeamModel.sharedRegion b ⊆ region a s b := by
  intro p hp
  exact (height_bounds s b ha p.1).2.trans hp

include ha in
theorem region_subset_wall_strip : region a s b ⊆ {p | b p.1-a ≤ p.2} := by
  intro p hp
  exact (height_bounds s b ha p.1).1.trans hp

variable [NormedAddCommGroup E]

theorem continuous_height (hs : Continuous s) (hb : Continuous b) : Continuous (height a s b) :=
  OneSidedSeamModel.continuous_joinedHeight _ s b
    (OneSidedFlatProfile.contDiff_scaled a).continuous hs hb

theorem contDiff_height [NormedSpace ℝ E] (hs : ContDiff ℝ ∞ s) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (height a s b) :=
  OneSidedSeamModel.contDiff_joinedHeight _ s b (OneSidedFlatProfile.contDiff_scaled a) hs hb

/-- The actual physical frontier of the assembled region. -/
theorem frontier_region (hs : Continuous s) (hb : Continuous b) :
    frontier (region a s b) = {p | p.2=height a s b p.1} :=
  SmoothGraphShear.frontier_closed_upper _ (continuous_height s b hs hb)

theorem interior_region (hs : Continuous s) (hb : Continuous b) :
    interior (region a s b) = {p | height a s b p.1 < p.2} :=
  SmoothGraphShear.interior_closed_upper _ (continuous_height s b hs hb)

/-- This is the actual two-copy source with the literal shared region. -/
abbrev Source := DoubledCompactSource.Source (leftRegion a s b) (rightRegion a s b)
  (OneSidedSeamModel.sharedRegion b)

/-- Exact halfspace coordinates on the seam source, including its boundary. -/
def halfspaceHomeomorph (hs : Continuous s) (hb : Continuous b) :
    {p : E × ℝ | 0 ≤ p.2} ≃ₜ Source s b (a := a) :=
  (SmoothGraphShear.closedUpperHomeomorph (height a s b) (continuous_height s b hs hb)).trans
    (OneSidedSeamModel.homeomorph _ s b (OneSidedFlatProfile.scaled_nonneg ha) (scaled_zero ha)
      (OneSidedFlatProfile.contDiff_scaled a).continuous hs hb).symm

@[simp] theorem physical_halfspaceHomeomorph
    (hs : Continuous s) (hb : Continuous b) (p : {p : E × ℝ | 0 ≤ p.2}) :
    DoubledCompactSource.physical _ _ _ (halfspaceHomeomorph s b ha hs hb p) =
      (p.val.1,p.val.2+height a s b p.val.1) := by
  let e := OneSidedSeamModel.homeomorph (OneSidedFlatProfile.scaled a) s b
    (OneSidedFlatProfile.scaled_nonneg ha) (scaled_zero ha)
    (OneSidedFlatProfile.contDiff_scaled a).continuous hs hb
  have h := congrArg Subtype.val (e.apply_symm_apply
    (SmoothGraphShear.closedUpperHomeomorph (height a s b) (continuous_height s b hs hb) p))
  exact h

/-- Smoothness is proved for the actual ambient extension of the physical
map, including points on the seam. -/
theorem contDiff_physical_extension [NormedSpace ℝ E]
    (hs : ContDiff ℝ ∞ s) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun p : E × ℝ => (p.1,p.2+height a s b p.1)) :=
  SmoothGraphShear.contDiff_map _ (contDiff_height s b hs hb)

theorem contDiff_coordinate_extension [NormedSpace ℝ E]
    (hs : ContDiff ℝ ∞ s) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun p : E × ℝ => (p.1,p.2-height a s b p.1)) :=
  SmoothGraphShear.contDiff_inverse _ (contDiff_height s b hs hb)

end ExtendibilityPaper.Geometry.SmoothOneSidedSeam

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothOneSidedSeam.inter_eq_shared,
      ``ExtendibilityPaper.Geometry.SmoothOneSidedSeam.union_eq_region,
      ``ExtendibilityPaper.Geometry.SmoothOneSidedSeam.height_eq_wall,
      ``ExtendibilityPaper.Geometry.SmoothOneSidedSeam.height_bounds,
      ``ExtendibilityPaper.Geometry.SmoothOneSidedSeam.shared_subset_region,
      ``ExtendibilityPaper.Geometry.SmoothOneSidedSeam.region_subset_wall_strip,
      ``ExtendibilityPaper.Geometry.SmoothOneSidedSeam.contDiff_height,
      ``ExtendibilityPaper.Geometry.SmoothOneSidedSeam.frontier_region,
      ``ExtendibilityPaper.Geometry.SmoothOneSidedSeam.interior_region,
      ``ExtendibilityPaper.Geometry.SmoothOneSidedSeam.halfspaceHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothOneSidedSeam.physical_halfspaceHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothOneSidedSeam.contDiff_physical_extension,
      ``ExtendibilityPaper.Geometry.SmoothOneSidedSeam.contDiff_coordinate_extension] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
