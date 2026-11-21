import ExtendibilityPaper.Geometry.SmoothDiskThinHoleRelativeShrink
import ExtendibilityPaper.MainRelativeFamilyGuard

/-! # Finite guards for constructed relative shrinking paths

The actual shrinking path of a sufficiently thin regular hole has a finite
geometric guard and a positive microscopic scale ceiling. These bounds are
chosen before any spin system, state, or microscopic radii. The full original
outer ball is included in the guard. The terminal small ball is not asserted
to equal the image of the hole.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall TameRelative TameRelativeFiniteSource
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖=1)
variable {R : ℝ} (hR : 0<R)
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

include hR hc hTube in
/-- Both the relative path and its finite guard are constructed from geometry.
The neighborhood and outer radius precede the hole and its final size. -/
theorem exists_thinHole_guarded_relative_shrink (c : Ambient d) :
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
          letI : CompactSpace (SmoothHoledBall.Source g w c L) :=
            isCompact_iff_compactSpace.mp (SmoothHoledBall.isCompact_source hg hL hhole)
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
                  ∃ γ : Path (Region.basePoint ref) q₁,
                    Nonempty (UniformFamilyGuard ref γ (closedBall c L)) := by
  obtain ⟨δ,hδ,L,hL,hshrink⟩ :=
    F.exists_thinHole_relative_shrink normal n hn hR hc hTube c
  refine ⟨δ,hδ,L,hL,?_⟩
  intro g w hg hreg hthin
  obtain ⟨hhole,hpath⟩ := hshrink g w hg hreg hthin
  refine ⟨hhole,?_⟩
  let reg₀ := fun z : {z : Ambient d | g z=w} => hreg z.val z.property
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole reg₀
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole reg₀
  let := SmoothHoledBall.source_isManifold hg hL hhole reg₀
  let := SmoothHoledBall.boundary_isManifold hg hL hhole reg₀
  let : CompactSpace (SmoothHoledBall.Source g w c L) :=
    isCompact_iff_compactSpace.mp (SmoothHoledBall.isCompact_source hg hL hhole)
  dsimp only
  intro ε hε
  obtain ⟨e,he,r,hr,hrL,ref,href,hcollar,q₁,hq₁,⟨γ⟩⟩ := hpath ε hε
  exact ⟨e,he,r,hr,hrL,ref,href,hcollar,q₁,hq₁,γ,
    nonempty_uniformFamilyGuard ref γ γ.continuous (closedBall c L)
      (isBounded_closedBall (x:=c) (r:=L))⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_thinHole_guarded_relative_shrink] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
