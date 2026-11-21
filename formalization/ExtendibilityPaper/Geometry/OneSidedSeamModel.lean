import ExtendibilityPaper.Geometry.DoubledCompactExactOverlap
import ExtendibilityPaper.Geometry.DoubledClosedExactOverlap
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-!
# The literal union of opposite one-sided smooth caps

The two pieces agree precisely on a common upper region. A profile that
vanishes on the negative half-line rounds only one side of each piece.
Their union is the epigraph of the sum of the two smooth displacements.
The construction includes variable wall heights and tangential parameters.
It describes a local seam model, not an entire doubled host.
-/

noncomputable section
open Set Metric Topology
open scoped ContDiff

namespace ExtendibilityPaper.Geometry.OneSidedSeamModel

variable {E : Type*}

def leftRegion (f : ℝ → ℝ) (s b : E → ℝ) : Set (E × ℝ) :=
  {p | b p.1 - f (s p.1) ≤ p.2}

def rightRegion (f : ℝ → ℝ) (s b : E → ℝ) : Set (E × ℝ) :=
  {p | b p.1 - f (-s p.1) ≤ p.2}

def sharedRegion (b : E → ℝ) : Set (E × ℝ) := {p | b p.1 ≤ p.2}

def joinedHeight (f : ℝ → ℝ) (s b : E → ℝ) (x : E) : ℝ :=
  b x - f (s x) - f (-s x)

def joinedRegion (f : ℝ → ℝ) (s b : E → ℝ) : Set (E × ℝ) :=
  {p | joinedHeight f s b p.1 ≤ p.2}

variable (f : ℝ → ℝ) (s b : E → ℝ)
variable (hpos : ∀ t, 0 ≤ f t) (hzero : ∀ t ≤ 0, f t = 0)

include hzero in
/-- Opposite displacements never both open a gap. -/
theorem one_displacement_zero (x : E) : f (s x) = 0 ∨ f (-s x) = 0 := by
  rcases le_total (s x) 0 with h | h
  · exact Or.inl (hzero _ h)
  · exact Or.inr (hzero _ (by linarith))

include hpos hzero in
/-- The shared physical region is exactly the overlap, not just a subset. -/
theorem inter_eq_shared :
    leftRegion f s b ∩ rightRegion f s b = sharedRegion b := by
  ext p
  change (b p.1-f (s p.1) ≤ p.2 ∧ b p.1-f (-s p.1) ≤ p.2) ↔ b p.1 ≤ p.2
  constructor
  · intro h
    rcases one_displacement_zero f s hzero p.1 with he | he
    · rw [he,sub_zero] at h
      exact h.1
    · rw [he,sub_zero] at h
      exact h.2
  · intro h
    constructor <;> linarith [hpos (s p.1),hpos (-s p.1)]

include hpos hzero in
/-- After gluing, the boundary is a single smooth graph: no absolute value
or piecewise choice is used in its defining expression. -/
theorem union_eq_joined :
    leftRegion f s b ∪ rightRegion f s b = joinedRegion f s b := by
  ext p
  change (b p.1-f (s p.1) ≤ p.2 ∨ b p.1-f (-s p.1) ≤ p.2) ↔
    b p.1-f (s p.1)-f (-s p.1) ≤ p.2
  rcases one_displacement_zero f s hzero p.1 with he | he
  · simp only [he,sub_zero]
    constructor
    · rintro (h | h) <;> linarith [hpos (-s p.1)]
    · exact Or.inr
  · simp only [he,sub_zero]
    constructor
    · rintro (h | h) <;> linarith [hpos (s p.1)]
    · exact Or.inl

include hzero in
theorem joinedHeight_eq_wall {x : E} (hx : s x = 0) :
    joinedHeight f s b x = b x := by
  simp [joinedHeight,hx,hzero 0 le_rfl]

include hzero in
theorem leftRegion_eq_shared_on_nonpos {p : E × ℝ} (hp : s p.1 ≤ 0) :
    p ∈ leftRegion f s b ↔ p ∈ sharedRegion b := by
  change b p.1-f (s p.1) ≤ p.2 ↔ b p.1 ≤ p.2
  rw [hzero _ hp,sub_zero]

include hzero in
theorem rightRegion_eq_shared_on_nonneg {p : E × ℝ} (hp : 0 ≤ s p.1) :
    p ∈ rightRegion f s b ↔ p ∈ sharedRegion b := by
  change b p.1-f (-s p.1) ≤ p.2 ↔ b p.1 ≤ p.2
  rw [hzero _ (by linarith),sub_zero]

section Topology
variable [TopologicalSpace E]

theorem isClosed_leftRegion (hf : Continuous f) (hs : Continuous s) (hb : Continuous b) :
    IsClosed (leftRegion f s b) :=
  isClosed_le ((hb.comp continuous_fst).sub (hf.comp (hs.comp continuous_fst))) continuous_snd

theorem isClosed_rightRegion (hf : Continuous f) (hs : Continuous s) (hb : Continuous b) :
    IsClosed (rightRegion f s b) :=
  isClosed_le ((hb.comp continuous_fst).sub
    (hf.comp (hs.comp continuous_fst).neg)) continuous_snd

theorem continuous_joinedHeight (hf : Continuous f) (hs : Continuous s) (hb : Continuous b) :
    Continuous (joinedHeight f s b) :=
  (hb.sub (hf.comp hs)).sub (hf.comp hs.neg)

theorem isClosed_joinedRegion (hf : Continuous f) (hs : Continuous s) (hb : Continuous b) :
    IsClosed (joinedRegion f s b) :=
  isClosed_le ((continuous_joinedHeight f s b hf hs hb).comp continuous_fst) continuous_snd

end Topology

section Smooth
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_joinedHeight (hf : ContDiff ℝ ∞ f)
    (hs : ContDiff ℝ ∞ s) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (joinedHeight f s b) :=
  (hb.sub (hf.comp hs)).sub (hf.comp hs.neg)

end Smooth

section CompactWindow
variable [MetricSpace E]
variable {W : Set (E × ℝ)}

/-- The whole local seam double, including its unbounded upper part, maps
homeomorphically to the actual single graph region. -/
def homeomorph (hf : Continuous f) (hs : Continuous s) (hb : Continuous b) :
    DoubledCompactSource.Source (leftRegion f s b) (rightRegion f s b)
      (sharedRegion b) ≃ₜ ↥(joinedRegion f s b) :=
  (DoubledCompactSource.closedUnionHomeomorph
    (isClosed_leftRegion f s b hf hs hb) (isClosed_rightRegion f s b hf hs hb)
    (by rw [inter_eq_shared f s b hpos hzero])).trans
    (Homeomorph.setCongr (union_eq_joined f s b hpos hzero))

@[simp] theorem homeomorph_apply
    (hf : Continuous f) (hs : Continuous s) (hb : Continuous b)
    (z : DoubledCompactSource.Source (leftRegion f s b) (rightRegion f s b)
      (sharedRegion b)) :
    (homeomorph f s b hpos hzero hf hs hb z).val =
      DoubledCompactSource.physical _ _ _ z := rfl

/-- The literal compact double of these actual pieces has no extra
occurrences: its physical map is a homeomorphism to the smooth graph region
inside the same window. -/
def compactWindowHomeomorph (hf : Continuous f) (hs : Continuous s) (hb : Continuous b)
    (hW : IsCompact W) :
    DoubledCompactSource.Source (leftRegion f s b ∩ W) (rightRegion f s b ∩ W)
      (sharedRegion b ∩ W) ≃ₜ ↥(joinedRegion f s b ∩ W) :=
  (DoubledCompactSource.compactWindowHomeomorph
    (isClosed_leftRegion f s b hf hs hb) (isClosed_rightRegion f s b hf hs hb) hW
    (fun _ h => by
      have hx := h.1
      rw [inter_eq_shared f s b hpos hzero] at hx
      exact hx)).trans
    (Homeomorph.setCongr (congrArg (fun S => S ∩ W) (union_eq_joined f s b hpos hzero)))

@[simp] theorem compactWindowHomeomorph_apply
    (hf : Continuous f) (hs : Continuous s) (hb : Continuous b) (hW : IsCompact W)
    (z : DoubledCompactSource.Source (leftRegion f s b ∩ W) (rightRegion f s b ∩ W)
      (sharedRegion b ∩ W)) :
    (compactWindowHomeomorph f s b hpos hzero hf hs hb hW z).val =
      DoubledCompactSource.physical _ _ _ z := rfl

end CompactWindow
end ExtendibilityPaper.Geometry.OneSidedSeamModel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.OneSidedSeamModel.one_displacement_zero,
      ``ExtendibilityPaper.Geometry.OneSidedSeamModel.inter_eq_shared,
      ``ExtendibilityPaper.Geometry.OneSidedSeamModel.union_eq_joined,
      ``ExtendibilityPaper.Geometry.OneSidedSeamModel.joinedHeight_eq_wall,
      ``ExtendibilityPaper.Geometry.OneSidedSeamModel.leftRegion_eq_shared_on_nonpos,
      ``ExtendibilityPaper.Geometry.OneSidedSeamModel.rightRegion_eq_shared_on_nonneg,
      ``ExtendibilityPaper.Geometry.OneSidedSeamModel.isClosed_leftRegion,
      ``ExtendibilityPaper.Geometry.OneSidedSeamModel.isClosed_rightRegion,
      ``ExtendibilityPaper.Geometry.OneSidedSeamModel.continuous_joinedHeight,
      ``ExtendibilityPaper.Geometry.OneSidedSeamModel.isClosed_joinedRegion,
      ``ExtendibilityPaper.Geometry.OneSidedSeamModel.contDiff_joinedHeight,
      ``ExtendibilityPaper.Geometry.OneSidedSeamModel.homeomorph,
      ``ExtendibilityPaper.Geometry.OneSidedSeamModel.homeomorph_apply,
      ``ExtendibilityPaper.Geometry.OneSidedSeamModel.compactWindowHomeomorph,
      ``ExtendibilityPaper.Geometry.OneSidedSeamModel.compactWindowHomeomorph_apply] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
