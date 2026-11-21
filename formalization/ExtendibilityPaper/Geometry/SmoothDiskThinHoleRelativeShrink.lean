import ExtendibilityPaper.Geometry.SmoothDiskPatchContractionOuterBall
import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallRelativePath

/-! # Actual relative tame shrinking paths for thin regular holes

The original hemisphere chart supplies a positive neighborhood and a fixed
outer ball before the regular hole or desired final size is selected. Every
regular smooth hole inside that neighborhood admits an actual relative tame
path to an arbitrarily small physical image. The ambient isotopy, tame
radius, fixed-source path, and full closed outer collar are all constructed.
No claim of roundness or dimension-uniform tameness is made here.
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
/-- A whole thin regular hole can be shrunk through genuine relative tame
parameters, with no supplied ambient motion, path, radius, or reference. -/
theorem exists_thinHole_relative_shrink (c : Ambient d) :
    ∃ δ : ℝ, 0<δ ∧ ∃ L : ℝ, ∃ hL : 0<L,
      ∀ (g : Ambient d → ℝ) (w : ℝ) (hg : ContDiff ℝ ∞ g)
        (hreg : ∀ z, g z=w → 0<‖fderiv ℝ g z‖),
        {z | g z≤w} ⊆ cthickening δ
          (F.boundaryMap '' {x : Boundary d | 0≤⟪n,x.val⟫_ℝ}) →
        ∃ hhole : {z | g z≤w} ⊆ ball c L,
          let reg₀ := fun z : {z : Ambient d | g z=w} => hreg z.val z.property
          letI := SmoothHoledBall.sourceChartedSpace hg hL hhole reg₀
          letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole reg₀
          letI := SmoothHoledBall.source_isManifold hg hL hhole reg₀
          letI := SmoothHoledBall.boundary_isManifold hg hL hhole reg₀
          ∀ ε : ℝ, 0<ε →
          ∃ e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞,
            e '' {z | g z≤w} ⊆ ball (F.stereographicBoundaryParam n hn 0) ε ∧
            ∃ r : ℝ, 0<r ∧ r<L ∧
              ∃ ref : Reference (SmoothHoledBall.immersedRegion hg hL hhole reg₀).boundary r
                  (SmoothHoledBall.outerBoundary g w c L),
                ref.base.f=SmoothHoledBall.immersedRegion hg hL hhole reg₀ ∧
                (fun x : SmoothHoledBall.Source g w c L => x.val) '' ref.collar.region =
                  {x : Ambient d | L-r≤dist x c ∧ dist x c≤L} ∧
                ∃ q₁ : Region ref, (∀ x, q₁.val.f.map x=e x.val) ∧
                  Nonempty (Path (Region.basePoint ref) q₁) := by
  obtain ⟨δ,L,hδ,hL,hcontain,hcontraction⟩ :=
    F.exists_fixed_neighborhood_contraction_outerBall normal n hn hR hc hTube c
  refine ⟨δ,hδ,L,hL,?_⟩
  intro g w hg hreg hthin
  let hhole : {z | g z≤w} ⊆ ball c L := hthin.trans hcontain
  refine ⟨hhole,?_⟩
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
    exact hfixed t z (not_lt.mp hz)
  obtain ⟨r,hr,hrL,ref,href,hcollar,q₁,hq₁,γ,_hγ⟩ :=
    SmoothDiffeomorphMovingHoledBall.exists_relative_tame_path
      H g hH hg hL hhole hreg hfix hzero
  exact ⟨H 1,(image_mono hthin).trans hsmall,r,hr,hrL,ref,href,hcollar,q₁,hq₁,⟨γ⟩⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_thinHole_relative_shrink] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
