import ExtendibilityPaper.Geometry.CollarParameterScaling

/-!
# Depth scaling on selected boundary components

A clopen collection of boundary components permits actual smooth piecewise
dilation of the collar depth. Every boundary label and every depth-zero
point is fixed. On the complementary components the whole collar parameter
is unchanged. The inverse divides depth by the same positive scale.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
open Set
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

variable {d : ℕ}
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

/-- Scale depth on the selected clopen components and fix all other collar
parameters. Both directions are genuine smooth maps in the half-space model. -/
def collarParameterPiecewiseDilation (K : Set N) (hK : IsClopen K)
    (s : ℝ) (hs : 0 < s) :
    Diffeomorph ((𝓡 (d - 1)).prod (𝓡∂ 1)) ((𝓡 (d - 1)).prod (𝓡∂ 1))
      (N × EuclideanHalfSpace 1) (N × EuclideanHalfSpace 1) ∞ := by
  classical
  let e := collarParameterDilation (d := d) N s hs
  let U : Set (N × EuclideanHalfSpace 1) := Prod.fst ⁻¹' K
  have hU : IsClopen U := hK.preimage continuous_fst
  have hef (p : N × EuclideanHalfSpace 1) : (e p).1 = p.1 := rfl
  have hef' (p : N × EuclideanHalfSpace 1) : (e.symm p).1 = p.1 := rfl
  refine
    { toFun := U.piecewise e id
      invFun := U.piecewise e.symm id
      left_inv := ?_
      right_inv := ?_
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · intro p
    by_cases hp : p.1 ∈ K
    · simp only [Set.piecewise, U, mem_preimage, ite_eq_left hp, hef, e.symm_apply_apply]
    · simp only [Set.piecewise, U, mem_preimage, ite_eq_right hp, id_eq]
  · intro p
    by_cases hp : p.1 ∈ K
    · simp only [Set.piecewise, U, mem_preimage, ite_eq_left hp, hef', e.apply_symm_apply]
    · simp only [Set.piecewise, U, mem_preimage, ite_eq_right hp, id_eq]
  · apply e.contMDiff.piecewise contMDiff_id
    intro p hp
    rw [hU.frontier_eq] at hp
    exact False.elim hp
  · apply e.symm.contMDiff.piecewise contMDiff_id
    intro p hp
    rw [hU.frontier_eq] at hp
    exact False.elim hp

theorem collarParameterPiecewiseDilation_apply (K : Set N) (hK : IsClopen K)
    (s : ℝ) (hs : 0 < s) (p : N × EuclideanHalfSpace 1) :
    collarParameterPiecewiseDilation (d := d) K hK s hs p =
      if p.1 ∈ K then collarParameterDilation (d := d) N s hs p else p := by
  classical
  rfl

theorem collarParameterPiecewiseDilation_symm_apply (K : Set N) (hK : IsClopen K)
    (s : ℝ) (hs : 0 < s) (p : N × EuclideanHalfSpace 1) :
    (collarParameterPiecewiseDilation (d := d) K hK s hs).symm p =
      if p.1 ∈ K then (collarParameterDilation (d := d) N s hs).symm p else p := by
  classical
  rfl

@[simp] theorem collarParameterPiecewiseDilation_fst (K : Set N) (hK : IsClopen K)
    (s : ℝ) (hs : 0 < s) (p : N × EuclideanHalfSpace 1) :
    (collarParameterPiecewiseDilation (d := d) K hK s hs p).1 = p.1 := by
  rw [collarParameterPiecewiseDilation_apply]
  split_ifs <;> rfl

@[simp] theorem collarParameterPiecewiseDilation_symm_fst (K : Set N) (hK : IsClopen K)
    (s : ℝ) (hs : 0 < s) (p : N × EuclideanHalfSpace 1) :
    ((collarParameterPiecewiseDilation (d := d) K hK s hs).symm p).1 = p.1 := by
  rw [collarParameterPiecewiseDilation_symm_apply]
  split_ifs <;> rfl

theorem collarParameterPiecewiseDilation_of_mem (K : Set N) (hK : IsClopen K)
    (s : ℝ) (hs : 0 < s) (p : N × EuclideanHalfSpace 1) (hp : p.1 ∈ K) :
    collarParameterPiecewiseDilation (d := d) K hK s hs p =
      collarParameterDilation (d := d) N s hs p := by
  rw [collarParameterPiecewiseDilation_apply, ite_eq_left hp]

theorem collarParameterPiecewiseDilation_of_not_mem (K : Set N) (hK : IsClopen K)
    (s : ℝ) (hs : 0 < s) (p : N × EuclideanHalfSpace 1) (hp : p.1 ∉ K) :
    collarParameterPiecewiseDilation (d := d) K hK s hs p = p := by
  rw [collarParameterPiecewiseDilation_apply, ite_eq_right hp]

theorem collarParameterPiecewiseDilation_depth (K : Set N) (hK : IsClopen K)
    (s : ℝ) (hs : 0 < s) (p : N × EuclideanHalfSpace 1) :
    ImmersedRegion.collarParameter (collarParameterPiecewiseDilation (d := d) K hK s hs p) =
      if p.1 ∈ K then s * ImmersedRegion.collarParameter p else ImmersedRegion.collarParameter p := by
  rw [collarParameterPiecewiseDilation_apply]
  split_ifs <;> rfl

theorem collarParameterPiecewiseDilation_symm_depth (K : Set N) (hK : IsClopen K)
    (s : ℝ) (hs : 0 < s) (p : N × EuclideanHalfSpace 1) :
    ImmersedRegion.collarParameter ((collarParameterPiecewiseDilation (d := d) K hK s hs).symm p) =
      if p.1 ∈ K then ImmersedRegion.collarParameter p / s else ImmersedRegion.collarParameter p := by
  rw [collarParameterPiecewiseDilation_symm_apply]
  split_ifs
  · change s⁻¹ * ImmersedRegion.collarParameter p = ImmersedRegion.collarParameter p / s
    rw [div_eq_mul_inv, mul_comm]
  · rfl

@[simp] theorem collarParameterPiecewiseDilation_boundary (K : Set N) (hK : IsClopen K)
    (s : ℝ) (hs : 0 < s) (n : N) :
    collarParameterPiecewiseDilation (d := d) K hK s hs (n, 0) = (n, 0) := by
  rw [collarParameterPiecewiseDilation_apply]
  split_ifs
  · exact collarParameterDilation_boundary N s hs n
  · rfl

@[simp] theorem collarParameterPiecewiseDilation_symm_boundary (K : Set N) (hK : IsClopen K)
    (s : ℝ) (hs : 0 < s) (n : N) :
    (collarParameterPiecewiseDilation (d := d) K hK s hs).symm (n, 0) = (n, 0) := by
  have hh := congrArg (fun p => (collarParameterPiecewiseDilation (d := d) K hK s hs).symm p)
    (collarParameterPiecewiseDilation_boundary (d := d) K hK s hs n)
  simpa only [Diffeomorph.symm_apply_apply] using hh.symm

/-- The literal source preimage scales the depth cutoff only on the selected
components. No positivity of the cutoff itself is needed. -/
theorem collarParameterPiecewiseDilation_preimage_depth_lt (K : Set N) (hK : IsClopen K)
    (s : ℝ) (hs : 0 < s) (R : ℝ) :
    collarParameterPiecewiseDilation (d := d) K hK s hs ⁻¹'
        {p | ImmersedRegion.collarParameter p < R} =
      {p | if p.1 ∈ K then ImmersedRegion.collarParameter p < R / s
        else ImmersedRegion.collarParameter p < R} := by
  ext p
  simp only [mem_preimage, mem_ofPred_eq, collarParameterPiecewiseDilation_depth]
  split_ifs
  · rw [mul_comm, ← lt_div_iff₀ hs]
  · rfl

theorem collarParameterPiecewiseDilation_symm_preimage_depth_lt (K : Set N) (hK : IsClopen K)
    (s : ℝ) (hs : 0 < s) (R : ℝ) :
    (collarParameterPiecewiseDilation (d := d) K hK s hs).symm ⁻¹'
        {p | ImmersedRegion.collarParameter p < R} =
      {p | if p.1 ∈ K then ImmersedRegion.collarParameter p < s * R
        else ImmersedRegion.collarParameter p < R} := by
  ext p
  simp only [mem_preimage, mem_ofPred_eq, collarParameterPiecewiseDilation_symm_depth]
  split_ifs
  · rw [div_lt_iff₀ hs, mul_comm R s]
  · rfl

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_apply,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_symm_apply,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_fst,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_symm_fst,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_of_mem,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_of_not_mem,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_depth,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_symm_depth,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_boundary,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_symm_boundary,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_preimage_depth_lt,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_symm_preimage_depth_lt] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
