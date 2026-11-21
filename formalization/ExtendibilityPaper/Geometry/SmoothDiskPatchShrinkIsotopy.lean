import ExtendibilityPaper.Geometry.SmoothDiskPatchShrink
import ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy

/-! # A confined smooth ambient isotopy shrinking the original hemisphere

The family consists of actual ambient diffeomorphisms. Its support is chosen
from the original normal chart before the shrink factor and time, and its
forward map is jointly smooth for all real times.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall CompactFiberShrinkIsotopy
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖=1)
variable {R k : ℝ} (hR : 0<R)
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (hk : 0<k) (hk1 : k≤1)

/-- The actual smooth ambient diffeomorphism at each real time. -/
def patchShrinkIsotopy (u : ℝ) : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞ :=
  F.patchShrink normal n hn hR hc hTube (factor_pos hk hk1 u) (factor_le_one hk1 u)

theorem contDiff_patchShrinkIsotopy :
    ContDiff ℝ ∞ (fun p : ℝ×Ambient d =>
      F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 p.1 p.2) :=
  SmoothChartSupportedMotion.contDiff_ambientDiffeomorph_family
    (F.stereographicNormalChart normal n hn hc hTube)
    (isCompact_patchShrinkCoordinateSupport n R)
    (patchShrinkCoordinateSupport_subset_strip n hR)
    (F.contDiff_stereographicNormalMap normal n hn).contDiffOn
    (F.contDiffOn_stereographicNormalChart_symm normal n hn hc hTube)
    (CompactFiberShrinkIsotopy.diffeomorph (E:=normalHyperplane n) hk hk1 (R/2))
    (fun u p hp => CompactFiberShrinkIsotopy.diffeomorph_eq_of_not_mem hk hk1
      (R/2) (half_pos hR) u
      (by simpa only [patchShrinkCoordinateSupport,neg_div] using hp))
    (CompactFiberShrinkIsotopy.contDiff_diffeomorph_joint hk hk1 (R/2))

theorem patchShrinkIsotopy_apply_normalCoordinates (u : ℝ)
    (p : normalHyperplane n × ℝ) (hp : |p.2|<R) :
    F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 u
        (F.stereographicNormalMap normal n hn p) =
      F.stereographicNormalMap normal n hn (familyMap k (R/2) u p) :=
  F.patchShrink_apply_normalCoordinates normal n hn hR hc hTube
    (factor_pos hk hk1 u) (factor_le_one hk1 u) p hp

theorem patchShrinkIsotopy_fixed (u : ℝ) {z : Ambient d}
    (hz : z∉F.patchShrinkSupport normal n hn R) :
    F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 u z=z :=
  F.patchShrink_fixed normal n hn hR hc hTube
    (factor_pos hk hk1 u) (factor_le_one hk1 u) hz

theorem patchShrinkIsotopy_symm_fixed (u : ℝ) {z : Ambient d}
    (hz : z∉F.patchShrinkSupport normal n hn R) :
    (F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 u).symm z=z :=
  F.patchShrink_symm_fixed normal n hn hR hc hTube
    (factor_pos hk hk1 u) (factor_le_one hk1 u) hz

/-- The family starts at the actual identity ambient map. -/
@[simp] theorem patchShrinkIsotopy_zero (z : Ambient d) :
    F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 0 z=z := by
  by_cases hz : z∈F.patchShrinkSupport normal n hn R
  · obtain ⟨p,hp,rfl⟩ := hz
    have hp' := (patchShrinkCoordinateSupport_subset_strip n hR) hp
    rw [F.patchShrinkIsotopy_apply_normalCoordinates normal n hn hR hc hTube hk hk1
      0 p (abs_lt.mpr hp'.2),familyMap_zero]
  · exact F.patchShrinkIsotopy_fixed normal n hn hR hc hTube hk hk1 0 hz

@[simp] theorem patchShrinkIsotopy_one (z : Ambient d) :
    F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 1 z=
      F.patchShrink normal n hn hR hc hTube hk hk1 z := by
  simp only [patchShrinkIsotopy,factor_one]

theorem patchShrinkIsotopy_image_patch (u : ℝ) :
    F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 u ''
        (F.boundaryMap '' {x : Boundary d | 0≤⟪n,x.val⟫_ℝ}) =
      F.stereographicBoundaryParam n hn ''
        closedBall (0:normalHyperplane n) (factor k u) := by
  rw [← F.image_stereographicBoundaryParam_closedBall n hn]
  exact F.patchShrink_image_patch normal n hn hR hc hTube
    (factor_pos hk hk1 u) (factor_le_one hk1 u)

/-- A containing sphere and its entire exterior are fixed throughout the motion. -/
theorem patchShrinkIsotopy_fixed_outside_ball (c : Ambient d) (L : ℝ)
    (hL : F.patchShrinkSupport normal n hn R ⊆ ball c L) (u : ℝ) {z : Ambient d}
    (hz : L≤dist z c) : F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 u z=z :=
  F.patchShrinkIsotopy_fixed normal n hn hR hc hTube hk hk1 u
    (fun h => (not_lt_of_ge hz) (hL h))

/-- Bundled homotopy with the actual smooth ambient diffeomorphisms as slices. -/
def patchShrinkHomotopy : ContinuousMap.Homotopy (ContinuousMap.id (Ambient d))
    ⟨F.patchShrink normal n hn hR hc hTube hk hk1,
      (F.patchShrink normal n hn hR hc hTube hk hk1).continuous⟩ where
  toFun p := F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 (p.1:ℝ) p.2
  continuous_toFun := by
    have hp : Continuous (fun p : unitInterval×Ambient d => ((p.1:ℝ),p.2)) :=
      continuous_fst.subtype_val.prodMk continuous_snd
    exact Continuous.comp
      (g:=fun p : ℝ×Ambient d => F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 p.1 p.2)
      (f:=fun p : unitInterval×Ambient d => ((p.1:ℝ),p.2))
      (F.contDiff_patchShrinkIsotopy normal n hn hR hc hTube hk hk1).continuous hp
  map_zero_left := F.patchShrinkIsotopy_zero normal n hn hR hc hTube hk hk1
  map_one_left := F.patchShrinkIsotopy_one normal n hn hR hc hTube hk hk1

@[simp] theorem patchShrinkHomotopy_apply (u : unitInterval) (z : Ambient d) :
    F.patchShrinkHomotopy normal n hn hR hc hTube hk hk1 (u,z)=
      F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 (u:ℝ) z := rfl

include hR hc hTube in
/-- The support is fixed before the desired final size: the final hemisphere
fits into any neighborhood of the pole, through a jointly smooth ambient isotopy. -/
theorem exists_confined_hemisphere_isotopy :
    ∀ ε : ℝ, 0<ε →
      ∃ H : ℝ → Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞,
        ContDiff ℝ ∞ (fun p : ℝ×Ambient d => H p.1 p.2) ∧
        (∀ z, H 0 z=z) ∧
        H 1 '' (F.boundaryMap '' {x : Boundary d | 0≤⟪n,x.val⟫_ℝ}) ⊆
          ball (F.stereographicBoundaryParam n hn 0) ε ∧
        (∀ u z, z∉F.patchShrinkSupport normal n hn R → H u z=z) := by
  intro ε hε
  obtain ⟨k,hk,hk1,hsmall⟩ := F.exists_small_stereographicPatch n hn hε
  refine ⟨F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1,
    F.contDiff_patchShrinkIsotopy normal n hn hR hc hTube hk hk1,
    F.patchShrinkIsotopy_zero normal n hn hR hc hTube hk hk1,?_,?_⟩
  · rw [F.patchShrinkIsotopy_image_patch normal n hn hR hc hTube hk hk1,factor_one]
    exact hsmall
  · exact fun u _ hz => F.patchShrinkIsotopy_fixed normal n hn hR hc hTube hk hk1 u hz

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrinkIsotopy,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_patchShrinkIsotopy,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrinkIsotopy_apply_normalCoordinates,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrinkIsotopy_fixed,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrinkIsotopy_symm_fixed,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrinkIsotopy_zero,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrinkIsotopy_one,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrinkIsotopy_image_patch,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrinkIsotopy_fixed_outside_ball,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrinkHomotopy,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrinkHomotopy_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_confined_hemisphere_isotopy] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
