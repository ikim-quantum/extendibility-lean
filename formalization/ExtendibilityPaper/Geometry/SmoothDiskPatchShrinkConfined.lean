import ExtendibilityPaper.Geometry.SmoothDiskPatchShrinkIsotopy
import ExtendibilityPaper.Geometry.SmoothDiskPatchShrinkNeighborhood
import ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse

/-! # A fixed outer ball for the actual hemisphere shrinking isotopy

One outer radius is chosen before the requested final size. The constructed
isotopy has jointly smooth forward and inverse maps, fixes the exterior of
that ball, and preserves the ball throughout. A derived positive-width closed
neighborhood of the original patch ends in the requested small ball.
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

theorem contDiff_patchShrinkIsotopy_symm :
    ContDiff ℝ ∞ (fun p : ℝ×Ambient d =>
      (F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 p.1).symm p.2) :=
  SmoothDiffeomorphFamilyInverse.contDiff_inverse_family
    (F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1)
    (F.contDiff_patchShrinkIsotopy normal n hn hR hc hTube hk hk1)

/-- Every containing open ball is invariant for every real time. -/
theorem patchShrinkIsotopy_image_ball (c : Ambient d) (L : ℝ)
    (hL : F.patchShrinkSupport normal n hn R ⊆ ball c L) (u : ℝ) :
    F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 u '' ball c L = ball c L := by
  let H := F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1 u
  have hfix : ∀ z, z∉ball c L → H z=z := by
    intro z hz
    exact F.patchShrinkIsotopy_fixed normal n hn hR hc hTube hk hk1 u
      (fun hs => hz (hL hs))
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    by_contra h
    have he : H (H z)=H z := hfix (H z) h
    have he' : H z=z := H.injective he
    exact h (he'.symm ▸ hz)
  · intro z hz
    refine ⟨H.symm z,?_,H.apply_symm_apply z⟩
    by_contra h
    have he := hfix (H.symm z) h
    rw [H.apply_symm_apply] at he
    exact h (he ▸ hz)

include hR hc hTube in
/-- Choose the outer ball before the final size; then construct a genuine
smooth isotopy and a positive-width patch neighborhood which it confines. -/
theorem exists_outerBall_hemisphere_neighborhood_isotopy (c : Ambient d) :
    ∃ L : ℝ, 0<L ∧ ∀ ε : ℝ, 0<ε →
      ∃ (H : ℝ → Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (δ : ℝ),
        0<δ ∧
        ContDiff ℝ ∞ (fun p : ℝ×Ambient d => H p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ×Ambient d => (H p.1).symm p.2) ∧
        (∀ z, H 0 z=z) ∧
        H 1 '' cthickening δ (F.boundaryMap '' {x : Boundary d | 0≤⟪n,x.val⟫_ℝ}) ⊆
          ball (F.stereographicBoundaryParam n hn 0) ε ∧
        (∀ u z, L≤dist z c → H u z=z) ∧
        (∀ u, H u '' ball c L=ball c L) := by
  obtain ⟨L,hL,hcontain⟩ := F.exists_patchShrinkSupport_ball normal n hn R c
  refine ⟨L,hL,?_⟩
  intro ε hε
  obtain ⟨k,hk,hk1,δ,hδ,_,hclosed,_⟩ :=
    F.exists_patchShrink_neighborhood normal n hn hR hc hTube hε
  refine ⟨F.patchShrinkIsotopy normal n hn hR hc hTube hk hk1,δ,hδ,
    F.contDiff_patchShrinkIsotopy normal n hn hR hc hTube hk hk1,
    F.contDiff_patchShrinkIsotopy_symm normal n hn hR hc hTube hk hk1,
    F.patchShrinkIsotopy_zero normal n hn hR hc hTube hk hk1,?_,?_,?_⟩
  · simpa only [patchShrinkIsotopy_one] using hclosed
  · exact fun u z hz => F.patchShrinkIsotopy_fixed_outside_ball
      normal n hn hR hc hTube hk hk1 c L hcontain u hz
  · exact fun u => F.patchShrinkIsotopy_image_ball
      normal n hn hR hc hTube hk hk1 c L hcontain u

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_patchShrinkIsotopy_symm,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrinkIsotopy_image_ball,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_outerBall_hemisphere_neighborhood_isotopy] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
