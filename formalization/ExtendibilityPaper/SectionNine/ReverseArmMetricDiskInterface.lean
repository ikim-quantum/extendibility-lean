import ExtendibilityPaper.SectionNine.ReverseArmPhysicalDefinersProfile
import ExtendibilityPaper.SectionNine.ReverseCompletedArmMetric
import ExtendibilityPaper.Geometry.SmoothDistance

/-! # The default hole of a completed arm: shared definitions

This module fixes one hole of thickness `a` about a pole `n`, so that the
disk recognition (`ReverseArmMetricDisk*`) and the reach estimates
(`ReverseArmMetricLevel*`) refer to the same set. It contains definitions
and their unfolding lemmas only.

* `capFunctional F n a ha` is the mollified distance to the near patch,
  with kernel radius `a/1024`, minus the wall radius `3a/2`. It is `C∞` on
  the whole space and `1`-Lipschitz.
* `slabFunctional F a` is `slabDefiner F (slabProfile a a 1)`. In the normal
  tube of the boundary sphere it is `|h| - a` wherever the signed normal
  height `h` satisfies `a/2 ≤ |h| ≤ 2a`, and it is constant beyond `|h| = 4a`.
  For a disk of tame radius `R ≥ 8a` it is `C∞` on the whole space.
* `clipFunctional F n a ha τ` is the smooth maximum of width `a/8` of the cap
  functional and of the slab functional lowered by `τ`. Its zero sublevel
  `clippedHole F n a ha τ` is the cap tube clipped by the slab of half-width
  `a + τ`.
* `defaultHole F n a ha` is the member `τ = 0`.

The unmollified wall `dist(x,near patch)^2 - c^2` is not used for the cap:
the full tube about the patch is the member at which the slab is inactive,
and its boundary is only `C^{1,1}` along the seam above the equator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseArmMetricDisk
open ExtendibilityPaper.Geometry RoundBall ReverseCompletedArm ReverseCompletedArmTameness
  ReverseArmPhysicalDefiners

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (n : Ambient d)

/-- The kernel radius of the mollified cap distance. -/
def capKernel (a : ℝ) : ℝ := a/1024

/-- The wall radius of the cap tube. -/
def capRadius (a : ℝ) : ℝ := 3*a/2

/-- The width of the smooth maximum joining the cap and the slab. -/
def clipWidth (a : ℝ) : ℝ := a/8

theorem capKernel_pos {a : ℝ} (ha : 0 < a) : 0 < capKernel a := by
  unfold capKernel
  positivity

theorem clipWidth_pos {a : ℝ} (ha : 0 < a) : 0 < clipWidth a := by
  unfold clipWidth
  positivity

/-- The cap functional: mollified distance to the near patch minus the wall
radius. -/
def capFunctional (a : ℝ) (ha : 0 < a) (x : Ambient d) : ℝ :=
  smoothDistance (nearPatch F n) (capKernel a) (capKernel_pos ha) x - capRadius a

/-- The slab functional: the regularized distance to the boundary sphere
minus `a`. -/
def slabFunctional (a : ℝ) : Ambient d → ℝ := slabDefiner F (slabProfile a a 1)

/-- The clipping family. The slab has half-width `a + τ`. -/
def clipFunctional (a : ℝ) (ha : 0 < a) (τ : ℝ) : Ambient d → ℝ :=
  roundedMax (clipWidth a) (capFunctional F n a ha) (fun x => slabFunctional F a x - τ)

/-- The cap tube clipped by the slab of half-width `a + τ`. -/
def clippedHole (a : ℝ) (ha : 0 < a) (τ : ℝ) : Set (Ambient d) :=
  {x | clipFunctional F n a ha τ x ≤ 0}

/-- The strict sublevel of the clipping family. -/
def clippedInterior (a : ℝ) (ha : 0 < a) (τ : ℝ) : Set (Ambient d) :=
  {x | clipFunctional F n a ha τ x < 0}

/-- The default hole of thickness `a` about the pole `n`. -/
def defaultHole (a : ℝ) (ha : 0 < a) : Set (Ambient d) := clippedHole F n a ha 0

/-- The defining function of the default hole. -/
def defaultFunctional (a : ℝ) (ha : 0 < a) : Ambient d → ℝ :=
  roundedMax (clipWidth a) (capFunctional F n a ha) (slabFunctional F a)

theorem clipFunctional_zero (a : ℝ) (ha : 0 < a) :
    clipFunctional F n a ha 0 = defaultFunctional F n a ha := by
  funext x
  simp only [clipFunctional, defaultFunctional, roundedMax, sub_zero]

theorem defaultHole_eq (a : ℝ) (ha : 0 < a) :
    defaultHole F n a ha = {x | defaultFunctional F n a ha x ≤ 0} := by
  unfold defaultHole clippedHole
  rw [clipFunctional_zero]

theorem clipFunctional_apply (a : ℝ) (ha : 0 < a) (τ : ℝ) (x : Ambient d) :
    clipFunctional F n a ha τ x =
      smoothMaximum (a/8) (smoothDistance (nearPatch F n) (a/1024) (capKernel_pos ha) x - 3*a/2)
        (slabDefiner F (slabProfile a a 1) x - τ) := rfl

end ExtendibilityPaper.SectionNine.ReverseArmMetricDisk
