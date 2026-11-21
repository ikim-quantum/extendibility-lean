import ExtendibilityPaper.Geometry.SmoothHoledBallTameness
import ExtendibilityPaper.Geometry.ClosedFixedNormalCollar
import ExtendibilityPaper.Geometry.RoundBallTameSphere

/-!
# The actual tame parameter and fixed closed outer collar of a holed ball

The outer sphere is a clopen part of the literal boundary. Its fixed collar
is the project's actual closed-radius collar, and its physical values are
the literal radial displacement, including the full-depth endpoint.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothHoledBall

variable {d : ℕ} [NeZero d] {g : Ambient d → ℝ} {w L r : ℝ} {c : Ambient d}
  (hg : ContDiff ℝ ∞ g) (hL : 0 < L)
  (hhole : {z | g z ≤ w} ⊆ ball c L)
  (hreg : ∀ z : {z : Ambient d | g z = w}, 0 < ‖fderiv ℝ g z.val‖)
  (hr : 0 < r) (hrL : r ≤ L)
  (hdepth : {z | g z = w} ⊆ closedBall c (L-2*r))
  (hInnerTube : InjOn (NormalTube.normalMap (fun z : {z : Ambient d | g z = w} => z.val)
    (fun z => SmoothLevel.normal g z.val)) (univ ×ˢ Ioo (-r) r))
  (hshape : ∀ z : Ambient d, g z = w → ∀ v : Ambient d,
    fderiv ℝ g z v = 0 → r * ‖fderiv ℝ (SmoothLevel.normal g) z v‖ ≤ ‖v‖)

/-- The tame point uses the actual immersion, normalized gradient, shape bound,
and constructed inward collar, with no choices of replacement geometry. -/
def point :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    TameParameterSpace.Point (immersedRegion hg hL hhole hreg).boundary r := by
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  exact {
    f := immersedRegion hg hL hhole hreg
    boundary_eq := rfl
    normal := unitNormal hg hL hhole hreg
    positive := hr
    curvature := curvatureBound hg hL hhole hreg hr.le hrL hshape
    collar_exists := ⟨normalCollar hg hL hhole hreg hr hrL hdepth hInnerTube hshape⟩ }

/-- The same explicit tame point specialized to an ambient normal derivative bound. -/
def point_of_normal_fderiv_bound
    (hbound : ∀ z : Ambient d, g z = w → r * ‖fderiv ℝ (SmoothLevel.normal g) z‖ ≤ 1) :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    TameParameterSpace.Point (immersedRegion hg hL hhole hreg).boundary r := by
  apply point hg hL hhole hreg hr hrL hdepth hInnerTube
  intro z hz v _
  calc
    r * ‖fderiv ℝ (SmoothLevel.normal g) z v‖ ≤
        r * (‖fderiv ℝ (SmoothLevel.normal g) z‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((fderiv ℝ (SmoothLevel.normal g) z).le_opNorm v) hr.le
    _ = (r * ‖fderiv ℝ (SmoothLevel.normal g) z‖) * ‖v‖ := by ring
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (hbound z hz) (norm_nonneg _)
    _ = ‖v‖ := one_mul _


/-- The fixed component is the literal outer sphere inside the actual boundary. -/
def outerBoundary (g : Ambient d → ℝ) (w : ℝ) (c : Ambient d) (L : ℝ) :
    Set (Boundary g w c L) := {z | z.val ∈ sphere c L}

omit [NeZero d] in
theorem isClosed_outerBoundary : IsClosed (outerBoundary g w c L) :=
  isClosed_sphere.preimage continuous_subtype_val

include hg hL hhole in
omit [NeZero d] in
theorem isOpen_outerBoundary : IsOpen (outerBoundary g w c L) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact eventually_outer hg hL hhole z hz

include hg hL hhole in
omit [NeZero d] in
theorem isClopen_outerBoundary : IsClopen (outerBoundary g w c L) :=
  ⟨isClosed_outerBoundary,isOpen_outerBoundary hg hL hhole⟩

/-- The physical radius-L sphere is exactly the fixed boundary component. -/
def outerBoundaryHomeomorph (hL' : 0 < L) : sphere c L ≃ₜ outerBoundary g w c L := by
  have hs : sphere c L ⊆ {z | definingFunction g w c L z = 0} := by
    rw [zero_level_eq hL']
    exact subset_union_right
  exact {
    toFun := fun z => ⟨⟨z.val,hs z.property⟩,z.property⟩
    invFun := fun z => ⟨z.val.val,z.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }

/-- The unit-sphere parametrization of the fixed outer boundary. -/
def outerBoundaryParameter (n : RoundBall.Boundary d) : outerBoundary g w c L :=
  outerBoundaryHomeomorph (g := g) (w := w) hL ⟨c+L • n.val,by
    have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
    simp only [mem_sphere,dist_eq_norm,add_sub_cancel_left,norm_smul,hn,mul_one,
      Real.norm_of_nonneg hL.le]⟩

omit [NeZero d] in
@[simp] theorem outerBoundaryParameter_val (n : RoundBall.Boundary d) :
    (outerBoundaryParameter (g := g) (w := w) (c := c) hL n).val.val = c+L • n.val := rfl

/-- The actual chosen tame point's normal on the outer component is radial. -/
theorem point_normal_outer (z : Boundary g w c L) (hz : z ∈ outerBoundary g w c L) :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    (point hg hL hhole hreg hr hrL hdepth hInnerTube hshape).normal.map z = L⁻¹ • (z.val-c) :=
  normal_outer hg hL hhole hz

/-- The project's canonical full closed collar, including the proved endpoint. -/
def closedOuterCollar :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    ClosedFixedNormalCollar (point hg hL hhole hreg hr hrL hdepth hInnerTube hshape)
      (outerBoundary g w c L) := by
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  let := source_isManifold hg hL hhole hreg
  let := boundary_isManifold hg hL hhole hreg
  let : CompactSpace (Source g w c L) := isCompact_iff_compactSpace.mp (isCompact_source hg hL hhole)
  exact (point hg hL hhole hreg hr hrL hdepth hInnerTube hshape).closedFixedNormalCollar
    (outerBoundary g w c L)

/-- Every actual full closed fixed collar has the literal radial formula,
so the endpoint is identified in the original source rather than a completion. -/
theorem closedFixedNormalCollar_map_val :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    ∀ cp : ClosedFixedNormalCollar (point hg hL hhole hreg hr hrL hdepth hInnerTube hshape)
        (outerBoundary g w c L),
      ∀ z : outerBoundary g w c L × Icc (0 : ℝ) r,
        (cp.map z).val = c+(L-z.2.val) • (L⁻¹ • (z.1.val.val-c)) := by
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  intro cp z
  have he := cp.normal_formula z
  change (cp.map z).val = z.1.val.val-z.2.val •
    SmoothLevel.normal (definingFunction g w c L) z.1.val.val at he
  rw [normal_outer hg hL hhole z.1.property] at he
  rw [he]
  simp only [smul_smul,sub_mul,mul_inv_cancel₀ hL.ne',sub_smul,one_smul]
  abel

/-- In the standard sphere parameters the actual closed collar is exactly
c+(L-t)n for all t in the CLOSED interval, including t=r. -/
theorem closedFixedNormalCollar_radial :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    ∀ cp : ClosedFixedNormalCollar (point hg hL hhole hreg hr hrL hdepth hInnerTube hshape)
        (outerBoundary g w c L),
      ∀ n : RoundBall.Boundary d, ∀ t : Icc (0 : ℝ) r,
        (cp.map (outerBoundaryParameter (g := g) (w := w) (c := c) hL n,t)).val =
          c+(L-t.val) • n.val := by
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  intro cp n t
  rw [closedFixedNormalCollar_map_val hg hL hhole hreg hr hrL hdepth hInnerTube hshape]
  simp only [outerBoundaryParameter_val,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hL.ne',one_smul]

/-- Equality with any independently specified literal source point follows
from equality of its ambient coordinate; the source is the actual sublevel. -/
theorem closedFixedNormalCollar_radial_eq :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    ∀ cp : ClosedFixedNormalCollar (point hg hL hhole hreg hr hrL hdepth hInnerTube hshape)
        (outerBoundary g w c L),
      ∀ n : RoundBall.Boundary d, ∀ t : Icc (0 : ℝ) r, ∀ y : Source g w c L,
        y.val = c+(L-t.val) • n.val →
        cp.map (outerBoundaryParameter (g := g) (w := w) (c := c) hL n,t) = y := by
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  intro cp n t y hy
  exact Subtype.ext ((closedFixedNormalCollar_radial hg hL hhole hreg hr hrL hdepth hInnerTube hshape cp n t).trans hy.symm)

end ExtendibilityPaper.Geometry.SmoothHoledBall

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.point,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.point_of_normal_fderiv_bound,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.isClopen_outerBoundary,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.outerBoundaryHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.point_normal_outer,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.closedOuterCollar,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.closedFixedNormalCollar_map_val,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.closedFixedNormalCollar_radial,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.closedFixedNormalCollar_radial_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
