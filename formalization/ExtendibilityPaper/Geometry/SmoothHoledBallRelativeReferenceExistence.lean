import ExtendibilityPaper.Geometry.SmoothHoledBallRelativeReference
import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube
import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelCurvature
import ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation

/-!
# A relative reference derived from a compact regular hole

Smoothness, regularity, and containment of the closed hole in the open outer
ball suffice. A positive radius below any prescribed positive ceiling is
constructed from compact separation, an actual normal tube, and the actual
normal derivative. The resulting reference has the full closed outer collar.
The chosen radius may depend on the supplied geometry.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothHoledBall

variable {d : ℕ} [NeZero d] {g : Ambient d → ℝ} {w L : ℝ} {c : Ambient d}
  (hg : ContDiff ℝ ∞ g) (hL : 0 < L)
  (hhole : {z | g z ≤ w} ⊆ ball c L)
  (hreg : ∀ z : {z : Ambient d | g z = w}, 0 < ‖fderiv ℝ g z.val‖)

include hg hhole in
omit [NeZero d] in
theorem isCompact_innerLevel : IsCompact {z : Ambient d | g z = w} := by
  apply (isCompact_closedBall c L).of_isClosed_subset
    (isClosed_eq hg.continuous continuous_const)
  intro z hz
  exact ball_subset_closedBall (hhole hz.le)

include hg hL hhole hreg in
omit [NeZero d] in
/-- All normal geometry is derived before constructing the actual reference. -/
theorem exists_normal_geometry_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < min ε L ∧
      {z | g z = w} ⊆ closedBall c (L - 2*r) ∧
      InjOn (NormalTube.normalMap (fun z : {z : Ambient d | g z = w} => z.val)
        (fun z => SmoothLevel.normal g z.val)) (univ ×ˢ Ioo (-r) r) ∧
      (∀ z : Ambient d, g z = w → r * ‖fderiv ℝ (SmoothLevel.normal g) z‖ ≤ 1) := by
  have hlevel := isCompact_innerLevel hg hhole
  obtain ⟨s, hs, _, hsep⟩ := CompactSupportedFamilySeparation.exists_margin_of_isCompact
    hlevel c hL (fun _ hz => hhole hz.le)
  let H : ℝ → Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞ :=
    fun _ => Diffeomorph.refl (𝓡 d) (Ambient d) ∞
  have hH : ContDiff ℝ ∞ (fun p : ℝ × Ambient d => H p.1 p.2) := contDiff_snd
  have hregular : ∀ z, g z = w → 0 < ‖fderiv ℝ g z‖ :=
    fun z hz => hreg ⟨z, hz⟩
  obtain ⟨t, ht, hts, htube⟩ :=
    SmoothDiffeomorphMovingLevelTube.exists_uniform_currentLevel_normalMap_le
      H g w hH hg (isCompact_singleton (x := (0 : ℝ))) hlevel hregular hs
  have hcap : 0 < min t (min ε L / 2) :=
    lt_min ht (half_pos (lt_min hε hL))
  obtain ⟨r, hr, hrcap, hcurv⟩ :=
    SmoothDiffeomorphTransportedLevel.exists_uniform_curvatureRadius_le
      H g hH hg (isCompact_singleton (x := (0 : ℝ))) hlevel hregular hcap
  have hrt : r ≤ t := hrcap.trans (min_le_left _ _)
  have hrs : r ≤ s := hrt.trans hts
  have hrmin : r < min ε L :=
    (hrcap.trans (min_le_right _ _)).trans_lt (half_lt_self (lt_min hε hL))
  refine ⟨r, hr, hrmin, hsep.trans (closedBall_subset_closedBall (by linarith)), ?_, ?_⟩
  · have hti := htube (0 : ℝ) (mem_singleton _)
    change InjOn (NormalTube.normalMap
      (fun z : {z : Ambient d | g z = w} => z.val)
      (fun z => SmoothLevel.normal g z.val)) (univ ×ˢ Ioo (-t) t) at hti
    apply hti.mono
    intro p hp
    exact ⟨hp.1, by constructor <;> linarith [hp.2.1, hp.2.2]⟩
  · exact hcurv (0 : ℝ) (mem_singleton _)

/-- A genuine reference with a full closed fixed outer collar exists at an
arbitrarily small positive radius, for the literal original source immersion. -/
theorem exists_relativeReference_lt {ε : ℝ} (hε : 0 < ε) :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    ∃ r : ℝ, 0 < r ∧ r < min ε L ∧
      ∃ ref : TameRelative.Reference (immersedRegion hg hL hhole hreg).boundary r
          (outerBoundary g w c L),
        ref.base.f = immersedRegion hg hL hhole hreg ∧
        (∀ x : Source g w c L, ref.base.f.map x = x.val) ∧
        (fun x : Source g w c L => x.val) '' ref.collar.region =
          {x : Ambient d | L-r ≤ dist x c ∧ dist x c ≤ L} := by
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  obtain ⟨r, hr, hrmin, hdepth, htube, hbound⟩ :=
    exists_normal_geometry_lt hg hL hhole hreg hε
  have hrL : r < L := hrmin.trans_le (min_le_right _ _)
  have hshape : ∀ z : Ambient d, g z = w → ∀ v : Ambient d,
      fderiv ℝ g z v = 0 → r * ‖fderiv ℝ (SmoothLevel.normal g) z v‖ ≤ ‖v‖ := by
    intro z hz v _
    calc
      r * ‖fderiv ℝ (SmoothLevel.normal g) z v‖ ≤
          r * (‖fderiv ℝ (SmoothLevel.normal g) z‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((fderiv ℝ (SmoothLevel.normal g) z).le_opNorm v) hr.le
      _ = (r * ‖fderiv ℝ (SmoothLevel.normal g) z‖) * ‖v‖ := by ring
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (hbound z hz) (norm_nonneg _)
      _ = ‖v‖ := one_mul _
  let ref := relativeReference hg hL hhole hreg hr hrL hdepth htube hshape
  refine ⟨r, hr, hrmin, ref, rfl, fun _ => rfl, ?_⟩
  exact relativeReference_region_image hg hL hhole hreg hr hrL hdepth htube hshape

end ExtendibilityPaper.Geometry.SmoothHoledBall

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.isCompact_innerLevel,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.exists_normal_geometry_lt,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.exists_relativeReference_lt] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
