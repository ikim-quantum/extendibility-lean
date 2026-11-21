import ExtendibilityPaper.Geometry.SmoothDiskPatchShrink

/-!
# A derived thin neighborhood of the actual shrunk hemisphere

First the actual confined ambient diffeomorphism sends the closed hemisphere
into a ball of half the requested radius. Compactness then supplies a positive
closed metric neighborhood whose entire image remains in the requested open
ball. This width may depend on the disk, the requested radius, and the chosen
motion; no uniform width or tameness scale is asserted.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖=1)

include hn in
/-- The literal closed physical hemisphere is compact, including its rim. -/
theorem isCompact_hemispherePatch :
    IsCompact (F.boundaryMap '' {x : Boundary d | 0≤⟪n,x.val⟫_ℝ}) := by
  rw [← F.image_stereographicBoundaryParam_closedBall n hn]
  exact (isCompact_closedBall _ _).image (F.contDiff_stereographicBoundaryParam n hn).continuous

variable {R : ℝ} (hR : 0<R)
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

/-- Both the shrink factor and a sufficient closed-neighborhood width are
constructed, for the same actual static patch motion and original support. -/
theorem exists_patchShrink_neighborhood {ε : ℝ} (hε : 0<ε) :
    ∃ (k : ℝ) (hk : 0<k) (hk1 : k≤1) (δ : ℝ), 0<δ ∧
      (F.patchShrink normal n hn hR hc hTube hk hk1) ''
          (F.boundaryMap '' {x : Boundary d | 0≤⟪n,x.val⟫_ℝ}) ⊆
        ball (F.stereographicBoundaryParam n hn 0) (ε/2) ∧
      (F.patchShrink normal n hn hR hc hTube hk hk1) ''
          cthickening δ (F.boundaryMap '' {x : Boundary d | 0≤⟪n,x.val⟫_ℝ}) ⊆
        ball (F.stereographicBoundaryParam n hn 0) ε ∧
      ∀ z∉F.patchShrinkSupport normal n hn R,
        F.patchShrink normal n hn hR hc hTube hk hk1 z=z := by
  obtain ⟨k,hk,hk1,hsmall⟩ := F.exists_small_stereographicPatch n hn (half_pos hε)
  let H := F.patchShrink normal n hn hR hc hTube hk hk1
  have hpatch : H '' (F.boundaryMap '' {x : Boundary d | 0≤⟪n,x.val⟫_ℝ}) ⊆
      ball (F.stereographicBoundaryParam n hn 0) (ε/2) := by
    change F.patchShrink normal n hn hR hc hTube hk hk1 '' _ ⊆ _
    rw [← F.image_stereographicBoundaryParam_closedBall n hn,
      F.patchShrink_image_patch normal n hn hR hc hTube hk hk1]
    exact hsmall
  have hinside : (F.boundaryMap '' {x : Boundary d | 0≤⟪n,x.val⟫_ℝ}) ⊆
      H ⁻¹' ball (F.stereographicBoundaryParam n hn 0) ε := by
    intro z hz
    change H z ∈ ball (F.stereographicBoundaryParam n hn 0) ε
    have hz' : H z ∈ ball (F.stereographicBoundaryParam n hn 0) (ε/2) :=
      hpatch ⟨z,hz,rfl⟩
    exact ball_subset_ball (half_le_self hε.le) hz'
  obtain ⟨δ,hδ,hthick⟩ := (F.isCompact_hemispherePatch n hn).exists_cthickening_subset_open
    (isOpen_ball.preimage H.continuous) hinside
  refine ⟨k,hk,hk1,δ,hδ,hpatch,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact hthick hz
  · exact fun _ hz => F.patchShrink_fixed normal n hn hR hc hTube hk hk1 hz

include hR hc hTube in
/-- One actual ambient diffeomorphism shrinks a derived positive-width closed
and open neighborhood of the original hemisphere, with the same fixed support. -/
theorem exists_confined_hemisphere_neighborhood_shrink {ε : ℝ} (hε : 0<ε) :
    ∃ (H : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (δ : ℝ),
      0<δ ∧
      H '' (F.boundaryMap '' {x : Boundary d | 0≤⟪n,x.val⟫_ℝ}) ⊆
        ball (F.stereographicBoundaryParam n hn 0) (ε/2) ∧
      H '' cthickening δ (F.boundaryMap '' {x : Boundary d | 0≤⟪n,x.val⟫_ℝ}) ⊆
        ball (F.stereographicBoundaryParam n hn 0) ε ∧
      H '' thickening δ (F.boundaryMap '' {x : Boundary d | 0≤⟪n,x.val⟫_ℝ}) ⊆
        ball (F.stereographicBoundaryParam n hn 0) ε ∧
      ∀ z∉F.patchShrinkSupport normal n hn R, H z=z := by
  obtain ⟨k,hk,hk1,δ,hδ,hpatch,hclosed,hfix⟩ :=
    F.exists_patchShrink_neighborhood normal n hn hR hc hTube hε
  refine ⟨F.patchShrink normal n hn hR hc hTube hk hk1,δ,hδ,hpatch,hclosed,?_,hfix⟩
  exact (image_mono (thickening_subset_cthickening δ _)).trans hclosed

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_hemispherePatch,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_patchShrink_neighborhood,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_confined_hemisphere_neighborhood_shrink] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
