import ExtendibilityPaper.Geometry.SmoothDiskPatchNeighborhoodContraction

/-!
# One outer ball for a fixed patch neighborhood and its contraction

The positive neighborhood width and outer radius are both selected before
the desired endpoint size. Enlarging the support ball to contain the whole
original closed neighborhood preserves the already constructed isotopy.
-/

noncomputable section
open Set Metric
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖ = 1)
variable {R : ℝ} (hR : 0 < R)
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

include hn in
/-- The full closed metric neighborhood is compact, not just the patch itself. -/
theorem isCompact_closedHemisphereNeighborhood (δ : ℝ) :
    IsCompact (cthickening δ
      (F.boundaryMap '' {x : Boundary d | 0 ≤ ⟪n,x.val⟫_ℝ})) :=
  (F.isCompact_hemispherePatch n hn).cthickening

include hR hc hTube in
/-- The same actual smooth contraction has one outer ball containing the
entire fixed closed neighborhood, with both sizes selected before ε. -/
theorem exists_fixed_neighborhood_contraction_outerBall (c : Ambient d) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧
      cthickening δ (F.boundaryMap '' {x : Boundary d | 0 ≤ ⟪n,x.val⟫_ℝ}) ⊆ ball c L ∧
      ∀ ε : ℝ, 0 < ε →
      ∃ H : ℝ → Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞,
        ContDiff ℝ ∞ (fun p : ℝ × Ambient d => H p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ × Ambient d => (H p.1).symm p.2) ∧
        (∀ z, H 0 z = z) ∧
        H 1 '' cthickening δ (F.boundaryMap '' {x : Boundary d | 0 ≤ ⟪n,x.val⟫_ℝ}) ⊆
          ball (F.stereographicBoundaryParam n hn 0) ε ∧
        (∀ u z, L ≤ dist z c → H u z = z) := by
  obtain ⟨δ,L₁,hδ,hL₁,hiso⟩ :=
    F.exists_fixed_neighborhood_contraction_isotopy normal n hn hR hc hTube c
  obtain ⟨L₂,_hL₂,hcontain⟩ :=
    (F.isCompact_closedHemisphereNeighborhood n hn δ).isBounded.subset_ball_lt 0 c
  refine ⟨δ,max L₁ L₂,hδ,hL₁.trans_le (le_max_left _ _),
    hcontain.trans (ball_subset_ball (le_max_right _ _)),?_⟩
  intro ε hε
  obtain ⟨H,hH,hHi,hzero,hsmall,hfixed⟩ := hiso ε hε
  refine ⟨H,hH,hHi,hzero,hsmall,?_⟩
  intro u z hz
  exact hfixed u z ((le_max_left _ _).trans hz)

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_closedHemisphereNeighborhood,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_fixed_neighborhood_contraction_outerBall] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
