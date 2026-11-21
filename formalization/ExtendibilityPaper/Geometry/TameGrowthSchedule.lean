import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# A quantitative boundary-height schedule

Given the colored partition weights, this constructs the heights used by the
geometric growth circuit. Each layer adds its own bumps and pays the full
four-microscopic-radius erosion cost. The last height is exactly the requested
growth, and the entire schedule stays in the working collar. These are the
numerical parts of manuscript equations `wk_r0` and `wk_local`; geometric gate
admissibility is a separate obligation.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry.TameGrowth

open Finset

variable {X : Type*}

/-- The actual height after `k` colors have been applied. -/
def height (n : ℕ) (growth micro : ℝ) (weight : ℕ → X → ℝ) (k : ℕ) (x : X) : ℝ :=
  (growth + 4 * n * micro) * (∑ j ∈ range k, weight j x) - 4 * k * micro

@[simp] theorem height_zero (n : ℕ) (growth micro : ℝ) (weight : ℕ → X → ℝ)
    (x : X) : height n growth micro weight 0 x = 0 := by
  simp [height]

theorem height_succ (n : ℕ) (growth micro : ℝ) (weight : ℕ → X → ℝ)
    (k : ℕ) (x : X) :
    height n growth micro weight (k+1) x =
      height n growth micro weight k x + (growth + 4*n*micro) * weight k x - 4*micro := by
  simp only [height, sum_range_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- Compensation for every erosion step makes the terminal height exact. -/
theorem height_last (n : ℕ) (growth micro : ℝ) (weight : ℕ → X → ℝ)
    (x : X) (hpartition : ∑ j ∈ range n, weight j x = 1) :
    height n growth micro weight n x = growth := by
  simp [height, hpartition]

theorem partial_weight_bounds (weight : ℕ → X → ℝ) {n k : ℕ} (hk : k ≤ n)
    (x : X) (hnonneg : ∀ j < n, 0 ≤ weight j x)
    (htotal : ∑ j ∈ range n, weight j x ≤ 1) :
    0 ≤ ∑ j ∈ range k, weight j x ∧ (∑ j ∈ range k, weight j x) ≤ 1 := by
  have hs : range k ⊆ range n := range_mono hk
  constructor
  · exact sum_nonneg (fun j hj => hnonneg j (mem_range.mp (hs hj)))
  · apply le_trans _ htotal
    exact sum_le_sum_of_subset_of_nonneg hs
      (fun j hj _ => hnonneg j (mem_range.mp hj))

/-- All intermediate heights fit between the cumulative erosion and growth
budgets. This uses only nonnegative partition weights and not their number. -/
theorem height_bounds (weight : ℕ → X → ℝ) {n k : ℕ} (hk : k ≤ n)
    {growth micro : ℝ} (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro)
    (x : X) (hnonneg : ∀ j < n, 0 ≤ weight j x)
    (htotal : ∑ j ∈ range n, weight j x ≤ 1) :
    -(4*n*micro) ≤ height n growth micro weight k x ∧
      height n growth micro weight k x ≤ growth + 4*n*micro := by
  obtain ⟨hlo, hhi⟩ := partial_weight_bounds weight hk x hnonneg htotal
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hamp : 0 ≤ growth + 4*n*micro := by positivity
  have hlo' := mul_nonneg hamp hlo
  have hhi' := mul_le_mul_of_nonneg_left hhi hamp
  have herosion := mul_le_mul_of_nonneg_right hkn hmicro
  unfold height
  constructor <;> nlinarith

/-- With the manuscript's scale budget, intermediate heights remain within
one sixth of the reference radius. -/
theorem height_within_collar (weight : ℕ → X → ℝ) {n k : ℕ} (hk : k ≤ n)
    {growth micro reference : ℝ} (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro)
    (hbudget : 12*n*micro ≤ growth) (hscale : 8*growth ≤ reference)
    (x : X) (hnonneg : ∀ j < n, 0 ≤ weight j x)
    (htotal : ∑ j ∈ range n, weight j x ≤ 1) :
    |height n growth micro weight k x| ≤ reference / 6 := by
  obtain ⟨hlo, hhi⟩ := height_bounds weight hk hgrowth hmicro x hnonneg htotal
  apply abs_le.mpr
  constructor <;> nlinarith

/-- Lower and upper bump surfaces include the two-microscopic-radius buffers. -/
def lowerSurface (n : ℕ) (growth micro : ℝ) (weight : ℕ → X → ℝ)
    (k : ℕ) (x : X) : ℝ := height n growth micro weight k x - 2*micro

def upperSurface (n : ℕ) (growth micro : ℝ) (weight : ℕ → X → ℝ)
    (k : ℕ) (x : X) : ℝ := height n growth micro weight (k+1) x + 2*micro

/-- The erosion and safety buffers cancel exactly; only this color's bump
separates the two gate surfaces. -/
theorem upper_sub_lower (n : ℕ) (growth micro : ℝ) (weight : ℕ → X → ℝ)
    (k : ℕ) (x : X) :
    upperSurface n growth micro weight k x - lowerSurface n growth micro weight k x =
      (growth + 4*n*micro) * weight k x := by
  rw [upperSurface, lowerSurface, height_succ]
  ring

theorem surfaces_ordered (n : ℕ) {growth micro : ℝ}
    (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro) (weight : ℕ → X → ℝ)
    (k : ℕ) (x : X) (hw : 0 ≤ weight k x) :
    lowerSurface n growth micro weight k x ≤ upperSurface n growth micro weight k x := by
  apply sub_nonneg.mp
  rw [upper_sub_lower]
  positivity

theorem surfaces_agree_off_support (n : ℕ) (growth micro : ℝ)
    (weight : ℕ → X → ℝ) (k : ℕ) (x : X) (hw : weight k x = 0) :
    upperSurface n growth micro weight k x = lowerSurface n growth micro weight k x := by
  apply sub_eq_zero.mp
  rw [upper_sub_lower, hw, mul_zero]

/-- The height region in a product collar. -/
def subgraph (w : X → ℝ) : Set (X × ℝ) := {p | p.2 ≤ w p.1}

theorem subgraph_mono {u v : X → ℝ} (h : ∀ x, u x ≤ v x) :
    subgraph u ⊆ subgraph v := by
  intro p hp
  exact le_trans hp (h p.1)

/-- Finishing all colors gives precisely the requested translated subgraph. -/
theorem subgraph_last (n : ℕ) (growth micro : ℝ) (weight : ℕ → X → ℝ)
    (hpartition : ∀ x, ∑ j ∈ range n, weight j x = 1) :
    subgraph (height n growth micro weight n) = {p : X × ℝ | p.2 ≤ growth} := by
  ext p
  simp only [subgraph, Set.mem_ofPred_eq, height_last n growth micro weight p.1
    (hpartition p.1)]

end ExtendibilityPaper.Geometry.TameGrowth
