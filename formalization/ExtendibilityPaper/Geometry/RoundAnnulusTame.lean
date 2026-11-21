import ExtendibilityPaper.Geometry.RoundAnnulusCollar
import ExtendibilityPaper.Geometry.RoundAnnulusDifferential
import ExtendibilityPaper.Geometry.ProductHalfSpaceModel
import ExtendibilityPaper.Geometry.TameParameterSpace

/-! Actual uniform tameness of a compact round annulus.
The half-space atlas is the proved coordinate change of the standard sphere
times interval atlas. Both physical boundary normals and the entire inward
collar are explicit, with no assumed geometric regularity. -/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.RoundAnnulus

variable (d : ℕ) [NeZero d]

instance instSourceHalfSpace : ChartedSpace (EuclideanHalfSpace d) (Source d) :=
  ProductHalfSpaceModel.halfSpaceCharts d (Source d)

instance instSourceIsManifold : IsManifold (𝓡∂ d) ∞ (Source d) :=
  ProductHalfSpaceModel.halfSpaceManifold d (Source d)

theorem contMDiff_physicalMap_half (center : Ambient d) (L w : ℝ) :
    ContMDiff (𝓡∂ d) (𝓡 d) ∞ (physicalMap d center L w) :=
  (contMDiff_physicalMap d center L w).comp
    (ProductHalfSpaceModel.contMDiff_fromHalfSpace d (Source d))

theorem contMDiff_boundaryInclusion_half :
    ContMDiff (𝓡 (d-1)) (𝓡∂ d) ∞ (boundaryInclusion d) :=
  (ProductHalfSpaceModel.contMDiff_toHalfSpace d (Source d)).comp
    (contMDiff_boundaryInclusion d)

theorem physicalMap_derivative_injective_half (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) (p : Source d) :
    Function.Injective (mfderiv (𝓡∂ d) (𝓡 d) (physicalMap d center L w) p) := by
  have he := mfderiv_comp p
    ((contMDiff_physicalMap d center L w).mdifferentiableAt (by simp))
    ((ProductHalfSpaceModel.contMDiff_fromHalfSpace d (Source d)).mdifferentiableAt (by simp))
  change mfderiv (𝓡∂ d) (𝓡 d) (physicalMap d center L w) p = _ at he
  rw [he]
  exact (physicalMap_derivative_injective d center L w hw hwL p).comp
    (ProductHalfSpaceModel.mfderiv_fromHalfSpace_injective d (Source d) p)

theorem boundaryInclusion_derivative_injective_half (n : Boundary d) :
    Function.Injective (mfderiv (𝓡 (d-1)) (𝓡∂ d) (boundaryInclusion d) n) := by
  have he := mfderiv_comp n
    ((contMDiff_physicalMap_half d 0 2 1).mdifferentiableAt (by simp))
    ((contMDiff_boundaryInclusion_half d).mdifferentiableAt (by simp))
  have hj := radialBoundaryMap_derivative_injective d 0 2 1 (by norm_num) (by norm_num) n
  rw [← physicalMap_boundaryInclusion d 0 2 1,he] at hj
  exact fun _ _ h => hj (congrArg (mfderiv (𝓡∂ d) (𝓡 d)
    (physicalMap d 0 2 1) (boundaryInclusion d n)) h)

/-- Both exact spherical boundaries in the actual half-space source atlas. -/
def boundary : SmoothBoundary d (Source d) (Boundary d) where
  inclusion := ⟨boundaryInclusion d,contMDiff_boundaryInclusion_half d⟩
  embedding := isEmbedding_boundaryInclusion d
  range_eq := (boundaryInclusion_range d).trans
    (ProductHalfSpaceModel.boundary_eq d (Source d)).symm
  differential_injective := boundaryInclusion_derivative_injective_half d

def immersion (center : Ambient d) (L w : ℝ) (hw : 0 < w) (hwL : w < L) :
    ImmersedRegion d (Source d) (Boundary d) where
  boundary := boundary d
  map := ⟨physicalMap d center L w,contMDiff_physicalMap_half d center L w⟩
  differential_injective := physicalMap_derivative_injective_half d center L w hw hwL

theorem immersion_boundaryMap (center : Ambient d) (L w : ℝ) (hw : 0 < w) (hwL : w < L) :
    ((immersion d center L w hw hwL).boundaryMap : Boundary d → Ambient d) =
      radialBoundaryMap d center L w := physicalMap_boundaryInclusion d center L w

def normal (center : Ambient d) (L w : ℝ) (hw : 0 < w) (hwL : w < L) :
    (immersion d center L w hw hwL).UnitNormal :=
  unitNormal d _ center L w (immersion_boundaryMap d center L w hw hwL)

def collar (center : Ambient d) (L w κ : ℝ) (hw : 0 < w) (hwL : w < L)
    (hκ : κ ≤ w/2) :
    (immersion d center L w hw hwL).InnerNormalCollar (normal d center L w hw hwL) κ where
  chart := RadialCollar.chart d w κ hw hκ
  source_eq := rfl
  smooth := (ProductHalfSpaceModel.contMDiff_toHalfSpace d (Source d)).comp_contMDiffOn
    (RadialCollar.contMDiffOn_forward d w κ hw hκ)
  smooth_symm := (RadialCollar.contMDiffOn_backward d w κ hw.le hκ).comp
    (ProductHalfSpaceModel.contMDiff_fromHalfSpace d (Source d)).contMDiffOn
    (fun _ h => h)
  boundary_eq := RadialCollar.chart_boundary d w κ hw hκ
  normal_formula p hp := by
    change physicalMap d center L w (RadialCollar.chart d w κ hw hκ p) =
      physicalMap d center L w (boundaryInclusion d p.1) -
        RadialCollar.depth d p • normalMap d p.1
    rw [show physicalMap d center L w (boundaryInclusion d p.1) =
      radialBoundaryMap d center L w p.1 from
        congrFun (physicalMap_boundaryInclusion d center L w) p.1]
    exact RadialCollar.chart_normal_formula d center L w κ hw hκ p hp

/-- An annulus is tame at any positive scale fitting in half its thickness
and no larger than its inner radius. -/
theorem isTame (center : Ambient d) (L w κ : ℝ) (hw : 0 < w) (hwL : w < L)
    (hκ : 0 < κ) (hκw : κ ≤ w/2) (hκL : κ ≤ L-w) :
    (immersion d center L w hw hwL).IsTame κ :=
  ⟨hκ,normal d center L w hw hwL,
    curvature d _ center L w (immersion_boundaryMap d center L w hw hwL) κ hκ.le
      (by linarith) hκL,⟨collar d center L w κ hw hwL hκw⟩⟩

/-- The round terminal annuli used in T9 have the single uniform tame scale
R/4 throughout the full thickness range R≤w≤2R and outer radius L≥4R. -/
theorem isTame_of_width (center : Ambient d) (L w R : ℝ) (hR : 0 < R)
    (hRw : R ≤ w) (hw : w ≤ 2*R) (hL : 4*R ≤ L) :
    (immersion d center L w (by linarith) (by linarith)).IsTame (R/4) :=
  isTame d center L w (R/4) (by linarith) (by linarith) (by positivity)
    (by linarith) (by linarith)

/-- At terminal thickness 2R the two inward collars reach the full scale R;
their open depth domains are disjoint even though their closed endpoints meet. -/
theorem isTame_terminal (center : Ambient d) (L R : ℝ) (hR : 0 < R) (hL : 4*R ≤ L) :
    (immersion d center L (2*R) (by linarith) (by linarith)).IsTame R :=
  isTame d center L (2*R) R (by linarith) (by linarith) hR (by linarith) (by linarith)

def point (center : Ambient d) (L w κ : ℝ) (hw : 0 < w) (hwL : w < L)
    (hκ : 0 < κ) (hκw : κ ≤ w/2) (hκL : κ ≤ L-w) :
    TameParameterSpace.Point (boundary d) κ where
  f := immersion d center L w hw hwL
  boundary_eq := rfl
  normal := normal d center L w hw hwL
  positive := hκ
  curvature := curvature d _ center L w (immersion_boundaryMap d center L w hw hwL) κ hκ.le
    (by linarith) hκL
  collar_exists := ⟨collar d center L w κ hw hwL hκw⟩

/-- The actual terminal annulus is a parameter at the full manuscript scale R. -/
def terminalPoint (center : Ambient d) (L R : ℝ) (hR : 0 < R) (hL : 4*R ≤ L) :
    TameParameterSpace.Point (boundary d) R :=
  point d center L (2*R) R (by linarith) (by linarith) hR (by linarith) (by linarith)

end ExtendibilityPaper.Geometry.RoundAnnulus

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundAnnulus.boundary,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.immersion,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.collar,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.isTame,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.isTame_of_width,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.isTame_terminal,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.point,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.terminalPoint] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
