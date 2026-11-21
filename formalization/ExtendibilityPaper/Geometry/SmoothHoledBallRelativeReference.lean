import ExtendibilityPaper.Geometry.SmoothHoledBallOuterCollar
import ExtendibilityPaper.Geometry.TameRelativeParameters

/-!
# A genuine relative reference with the whole closed outer collar

Strictly positive inner shell radius makes the closed physical collar an
embedding. Its range is exactly the round closed shell. The reference uses
the actual tame point and the actual closed fixed normal collar.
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
  (hr : 0 < r) (hrL : r < L)
  (hdepth : {z | g z = w} ⊆ closedBall c (L-2*r))
  (hInnerTube : InjOn (NormalTube.normalMap (fun z : {z : Ambient d | g z = w} => z.val)
    (fun z => SmoothLevel.normal g z.val)) (univ ×ˢ Ioo (-r) r))
  (hshape : ∀ z : Ambient d, g z = w → ∀ v : Ambient d,
    fderiv ℝ g z v = 0 → r * ‖fderiv ℝ (SmoothLevel.normal g) z v‖ ≤ ‖v‖)

theorem outerPhysical_eq (z : outerBoundary g w c L × Icc (0 : ℝ) r) :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    ClosedFixedNormalCollar.physical (point hg hL hhole hreg hr hrL.le hdepth hInnerTube hshape)
      (outerBoundary g w c L) z = c+(L-z.2.val) • (L⁻¹ • (z.1.val.val-c)) := by
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  let cp := closedOuterCollar hg hL hhole hreg hr hrL.le hdepth hInnerTube hshape
  exact (cp.normal_formula z).symm.trans
    (closedFixedNormalCollar_map_val hg hL hhole hreg hr hrL.le hdepth hInnerTube hshape cp z)

theorem outerPhysical_dist (z : outerBoundary g w c L × Icc (0 : ℝ) r) :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    dist (ClosedFixedNormalCollar.physical
      (point hg hL hhole hreg hr hrL.le hdepth hInnerTube hshape) (outerBoundary g w c L) z) c =
      L-z.2.val := by
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  rw [outerPhysical_eq hg hL hhole hreg hr hrL hdepth hInnerTube hshape]
  have hp : 0 ≤ L-z.2.val := by linarith [z.2.property.2]
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hp,
    norm_sphere_normal hL ⟨z.1.val.val,z.1.property⟩,mul_one]

theorem outerPhysical_injective :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    Function.Injective (ClosedFixedNormalCollar.physical
      (point hg hL hhole hreg hr hrL.le hdepth hInnerTube hshape) (outerBoundary g w c L)) := by
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  intro z y he
  have ht : z.2 = y.2 := by
    apply Subtype.ext
    have hd := congrArg (fun q => dist q c) he
    rw [outerPhysical_dist hg hL hhole hreg hr hrL hdepth hInnerTube hshape,
      outerPhysical_dist hg hL hhole hreg hr hrL hdepth hInnerTube hshape] at hd
    linarith
  apply Prod.ext ?_ ht
  apply Subtype.ext
  apply Subtype.ext
  rw [outerPhysical_eq hg hL hhole hreg hr hrL hdepth hInnerTube hshape,
    outerPhysical_eq hg hL hhole hreg hr hrL hdepth hInnerTube hshape,← ht] at he
  have hs := add_left_cancel he
  have hp : 0 < (L-z.2.val)*L⁻¹ := mul_pos (by linarith [z.2.property.2]) (inv_pos.mpr hL)
  simp only [smul_smul] at hs
  exact sub_left_injective (smul_right_injective (M := Ambient d) hp.ne' hs)

theorem outerPhysical_isClosedEmbedding :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    IsClosedEmbedding (ClosedFixedNormalCollar.physical
      (point hg hL hhole hreg hr hrL.le hdepth hInnerTube hshape) (outerBoundary g w c L)) := by
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  let : CompactSpace (sphere c L) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : CompactSpace (outerBoundary g w c L) := (outerBoundaryHomeomorph (g := g) (w := w) hL).compactSpace
  exact (ClosedFixedNormalCollar.continuous_physical _ _).isClosedEmbedding
    (outerPhysical_injective hg hL hhole hreg hr hrL hdepth hInnerTube hshape)

/-- The complete closed fixed collar has exactly the round shell as physical range. -/
theorem outerPhysical_range :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    range (ClosedFixedNormalCollar.physical
      (point hg hL hhole hreg hr hrL.le hdepth hInnerTube hshape) (outerBoundary g w c L)) =
      {x : Ambient d | L-r ≤ dist x c ∧ dist x c ≤ L} := by
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    rw [mem_ofPred_eq,outerPhysical_dist hg hL hhole hreg hr hrL hdepth hInnerTube hshape]
    exact ⟨by linarith [z.2.property.2],by linarith [z.2.property.1]⟩
  · intro hx
    have hd : 0 < dist x c := by linarith [hx.1]
    let n : RoundBall.Boundary d := ⟨(dist x c)⁻¹ • (x-c),by
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
        ← dist_eq_norm,inv_mul_cancel₀ hd.ne']⟩
    let t : Icc (0 : ℝ) r := ⟨L-dist x c,by constructor <;> linarith [hx.1,hx.2]⟩
    refine ⟨(outerBoundaryParameter (g := g) (w := w) (c := c) hL n,t),?_⟩
    let cp := closedOuterCollar hg hL hhole hreg hr hrL.le hdepth hInnerTube hshape
    have he := closedFixedNormalCollar_radial hg hL hhole hreg hr hrL.le hdepth hInnerTube hshape cp n t
    have hf := cp.normal_formula (outerBoundaryParameter (g := g) (w := w) (c := c) hL n,t)
    change (cp.map (outerBoundaryParameter (g := g) (w := w) (c := c) hL n,t)).val =
      ClosedFixedNormalCollar.physical (point hg hL hhole hreg hr hrL.le hdepth hInnerTube hshape)
        (outerBoundary g w c L) (outerBoundaryParameter (g := g) (w := w) (c := c) hL n,t) at hf
    rw [← hf,he]
    dsimp only [t,n]
    rw [sub_sub_cancel,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    abel

/-- The relative reference uses the actual tame geometry and full closed collar. -/
def relativeReference :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    TameRelative.Reference (immersedRegion hg hL hhole hreg).boundary r (outerBoundary g w c L) := by
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  exact {
    base := point hg hL hhole hreg hr hrL.le hdepth hInnerTube hshape
    fixed_clopen := isClopen_outerBoundary hg hL hhole
    collar := closedOuterCollar hg hL hhole hreg hr hrL.le hdepth hInnerTube hshape
    physical_isEmbedding := (outerPhysical_isClosedEmbedding hg hL hhole hreg hr hrL hdepth hInnerTube hshape).isEmbedding }

/-- The reference collar's source region is precisely a copy of the physical closed shell. -/
theorem relativeReference_region_image :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    (fun x : Source g w c L => x.val) ''
      (relativeReference hg hL hhole hreg hr hrL hdepth hInnerTube hshape).collar.region =
      {x : Ambient d | L-r ≤ dist x c ∧ dist x c ≤ L} := by
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  let ref := relativeReference hg hL hhole hreg hr hrL hdepth hInnerTube hshape
  change Subtype.val '' range ref.collar.map = _
  rw [← range_comp']
  have he : (fun z => (ref.collar.map z).val) = ClosedFixedNormalCollar.physical ref.base
      (outerBoundary g w c L) := funext ref.collar.normal_formula
  rw [he]
  exact outerPhysical_range hg hL hhole hreg hr hrL hdepth hInnerTube hshape

end ExtendibilityPaper.Geometry.SmoothHoledBall

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.outerPhysical_injective,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.outerPhysical_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.outerPhysical_range,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.relativeReference,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.relativeReference_region_image] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
