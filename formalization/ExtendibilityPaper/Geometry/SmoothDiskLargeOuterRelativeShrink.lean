import ExtendibilityPaper.Geometry.SmoothDiskCompatibleHoleRelativeShrink

/-! # Thin-hole shrinking inside every sufficiently large outer ball

The outer radius may be selected after the patch contraction has been fixed.
This permits several constructed annuli to share one outer sphere. The same
neighborhood works for every larger radius, every regular hole it contains,
and every requested final size.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall TameRelative
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖=1)
variable {R : ℝ} (hR : 0<R)
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

include hR hc hTube in
/-- A single lower bound on the outer radius works uniformly before the hole,
its final size, and the eventual larger outer sphere are chosen. -/
theorem exists_thinHole_relative_shrink_largeOuter (c : Ambient d) :
    ∃ δ L₀ : ℝ, 0<δ ∧ 0<L₀ ∧
      ∀ L : ℝ, L₀≤L → ∃ hL : 0<L,
        ∀ (g : Ambient d → ℝ) (w : ℝ), ContDiff ℝ ∞ g →
          (∀ z, g z=w → 0<‖fderiv ℝ g z‖) →
          {z | g z≤w} ⊆ cthickening δ
            (F.boundaryMap '' {x : Boundary d | 0≤⟪n,x.val⟫_ℝ}) →
          SmoothHoledBall.HasRelativeShrink g w c L hL
            (F.stereographicBoundaryParam n hn 0) := by
  obtain ⟨δ,L₀,hδ,hL₀,hcontain,hcontraction⟩ :=
    F.exists_fixed_neighborhood_contraction_outerBall normal n hn hR hc hTube c
  refine ⟨δ,L₀,hδ,hL₀,?_⟩
  intro L hL₀L
  have hL : 0<L := hL₀.trans_le hL₀L
  refine ⟨hL,?_⟩
  intro g w hg hreg hthin
  let hhole : {z | g z≤w} ⊆ ball c L :=
    hthin.trans (hcontain.trans (ball_subset_ball hL₀L))
  refine ⟨hg,hreg,hhole,?_⟩
  let reg₀ := fun z : {z : Ambient d | g z=w} => hreg z.val z.property
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole reg₀
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole reg₀
  let := SmoothHoledBall.source_isManifold hg hL hhole reg₀
  let := SmoothHoledBall.boundary_isManifold hg hL hhole reg₀
  dsimp only
  intro ε hε
  obtain ⟨H,hH,_hHi,hzero,hsmall,hfixed⟩ := hcontraction ε hε
  have hfix : ∀ t∈Icc (0:ℝ) 1, ∀ z, z∉ball c L → H t z=z := by
    intro t _ z hz
    exact hfixed t z (hL₀L.trans (not_lt.mp hz))
  obtain ⟨r,hr,hrL,ref,href,hcollar,q₁,hq₁,γ,_hγ⟩ :=
    SmoothDiffeomorphMovingHoledBall.exists_relative_tame_path
      H g hH hg hL hhole hreg hfix hzero
  exact ⟨H 1,(image_mono hthin).trans hsmall,r,hr,hrL,ref,href,hcollar,q₁,hq₁,⟨γ⟩⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_thinHole_relative_shrink_largeOuter] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
