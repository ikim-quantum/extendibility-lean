import ExtendibilityPaper.Geometry.SmoothHoledBall
import ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph
import ExtendibilityPaper.Geometry.ImmersedRegionAmbientDiffeomorph
import ExtendibilityPaper.Geometry.TamePointReparametrization

/-! Changing only the outer enclosure gives an actual smooth equivalence
of the native holed-ball source and its full boundary. The inner hole is
fixed pointwise, while the ambient diffeomorphism carries the outer closed
ball and sphere to their larger counterparts. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.SmoothHoledBallEnclosureDiffeomorph
variable {d : ℕ} [NeZero d]
variable (e : Ambient d ≃ₘ[ℝ] Ambient d)
variable {g : Ambient d → ℝ} {w L T : ℝ} {c : Ambient d}
variable (hL : 0<L) (hT : 0<T)
variable (hholeL : {x | g x≤w} ⊆ ball c L) (hholeT : {x | g x≤w} ⊆ ball c T)
variable (hclosed : e '' closedBall c L = closedBall c T)
  (hsphere : e '' sphere c L = sphere c T)
  (hfix : ∀ x, g x≤w → e x=x)

include hfix in
omit [NeZero d] in
theorem image_strict_hole : e '' {x | g x<w} = {x | g x<w} := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [hfix y hy.le]
  · intro hx
    exact ⟨x,hx,hfix x hx.le⟩

include hfix in
omit [NeZero d] in
theorem image_hole_level : e '' {x | g x=w} = {x | g x=w} := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [hfix y hy.le]
  · intro hx
    exact ⟨x,hx,hfix x hx.le⟩

include hL hT hholeL hholeT hclosed hfix in
omit [NeZero d] in
theorem image_source :
    e '' {x | SmoothHoledBall.definingFunction g w c L x≤0} =
      {x | SmoothHoledBall.definingFunction g w c T x≤0} := by
  rw [SmoothHoledBall.sublevel_eq hL hholeL,SmoothHoledBall.sublevel_eq hT hholeT,
    image_sdiff (f := (e : Ambient d → Ambient d)) e.injective,hclosed,image_strict_hole e hfix]

include hL hT hsphere hfix in
omit [NeZero d] in
theorem image_boundary :
    e '' {x | SmoothHoledBall.definingFunction g w c L x=0} =
      {x | SmoothHoledBall.definingFunction g w c T x=0} := by
  rw [SmoothHoledBall.zero_level_eq hL,SmoothHoledBall.zero_level_eq hT,
    image_union,hsphere,image_hole_level e hfix]

variable (hg : ContDiff ℝ ∞ g)
  (hreg : ∀ x : {z : Ambient d | g z=w}, 0<‖fderiv ℝ g x.val‖)

/-- This is the genuine native source-and-boundary diffeomorphism, with
smoothness proved in the actual regular-sublevel atlases. -/
def boundaryReparametrization :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hholeL hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hholeL hreg
    letI := SmoothHoledBall.sourceChartedSpace hg hT hholeT hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hT hholeT hreg
    SmoothBoundaryReparametrization
      (SmoothHoledBall.immersedRegion hg hL hholeL hreg).boundary
      (SmoothHoledBall.immersedRegion hg hT hholeT hreg).boundary := by
  letI := SmoothHoledBall.sourceChartedSpace hg hL hholeL hreg
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hholeL hreg
  letI := SmoothHoledBall.sourceChartedSpace hg hT hholeT hreg
  letI := SmoothHoledBall.boundaryChartedSpace hg hT hholeT hreg
  exact SmoothSublevelAmbientDiffeomorph.boundaryReparametrization e
    (SmoothHoledBall.contDiff_definingFunction hg w c L)
    (SmoothHoledBall.norm_fderiv_pos_zero hg hL hholeL hreg)
    (SmoothHoledBall.contDiff_definingFunction hg w c T)
    (SmoothHoledBall.norm_fderiv_pos_zero hg hT hholeT hreg)
    (image_source e hL hT hholeL hholeT hclosed hfix)
    (image_boundary e hL hT hsphere hfix)

@[simp] theorem source_apply_val (x : SmoothHoledBall.Source g w c L) :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hholeL hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hholeL hreg
    letI := SmoothHoledBall.sourceChartedSpace hg hT hholeT hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hT hholeT hreg
    ((boundaryReparametrization e hL hT hholeL hholeT hclosed hsphere hfix hg hreg).source x).val =
      e x.val := rfl

@[simp] theorem boundary_apply_val (x : SmoothHoledBall.Boundary g w c L) :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hholeL hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hholeL hreg
    letI := SmoothHoledBall.sourceChartedSpace hg hT hholeT hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hT hholeT hreg
    ((boundaryReparametrization e hL hT hholeL hholeT hclosed hsphere hfix hg hreg).boundary x).val =
      e x.val := rfl

/-- Pulling the enlarged native inclusion back gives exactly the original
native immersion postcomposed with the ambient enclosure change. -/
theorem reparametrized_immersion :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hholeL hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hholeL hreg
    letI := SmoothHoledBall.sourceChartedSpace hg hT hholeT hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hT hholeT hreg
    (boundaryReparametrization e hL hT hholeL hholeT hclosed hsphere hfix hg hreg).immersedRegion
      (SmoothHoledBall.immersedRegion hg hT hholeT hreg) =
      (SmoothHoledBall.immersedRegion hg hL hholeL hreg).postcompose e := rfl

end ExtendibilityPaper.Geometry.SmoothHoledBallEnclosureDiffeomorph

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothHoledBallEnclosureDiffeomorph.image_strict_hole,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallEnclosureDiffeomorph.image_hole_level,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallEnclosureDiffeomorph.image_source,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallEnclosureDiffeomorph.image_boundary,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallEnclosureDiffeomorph.boundaryReparametrization,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallEnclosureDiffeomorph.source_apply_val,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallEnclosureDiffeomorph.boundary_apply_val,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallEnclosureDiffeomorph.reparametrized_immersion] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
