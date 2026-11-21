import ExtendibilityPaper.Geometry.SmoothDiffeomorphRestoredRelativePathOuter
import ExtendibilityPaper.Geometry.SmoothLevelRoundSublevel

/-! The literal round terminal sublevel supplies all terminal normal-tube
and curvature geometry. A common outer threshold is retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall
open TameParameterSpace TameRelative SmoothDiffeomorphTransportedLevel
open SmoothDiffeomorphMovingHoledBall
variable {d : ℕ} [NeZero d]

theorem exists_round_terminal_relative_path_all_outer
    (H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d) (g : Ambient d→ℝ)
    (hH : ContDiff ℝ ∞ (fun p : ℝ×Ambient d => H p.1 p.2))
    (hg : ContDiff ℝ ∞ g) {a B : ℝ} {c : Ambient d} (hB : 0<B)
    (hhole : {z | g z≤a} ⊆ ball c B)
    (hreg : ∀z, g z=a → 0<‖fderiv ℝ g z‖)
    (hfix : ∀t∈Icc (0:ℝ) 1, ∀z, z∉ball c B → H t z=z)
    (hzero : ∀z, H 0 z=z) {Q : ℝ} (hQ : 0<Q)
    (htube : InjOn (NormalTube.normalMap Subtype.val
      (fun z : {z:Ambient d // g z=a} => SmoothLevel.normal g z.val))
      (univ ×ˢ Ioo (-Q) Q))
    (hshape : ∀z:Ambient d, g z=a → ∀v:Ambient d,
      fderiv ℝ g z v=0 → Q*‖fderiv ℝ (SmoothLevel.normal g) z v‖≤‖v‖)
    {ρ : ℝ} (hρ : 0<ρ) (hQρ : Q≤ρ)
    (hround : {z | function H g 1 z≤a}=closedBall c ρ) :
    ∃A : ℝ, ∃_hA : 0<A, B+Q<A ∧ ∃s : ℝ, ∃_hs : 1≤s,
      ∃L₀ : ℝ, 0<L₀ ∧ ∀L : ℝ, L₀≤L → 2*s*A+2*Q<L ∧ ∃hL : 0<L,
        ∃hholeL : {z | g z≤a} ⊆ ball c L,
          let reg₀ := fun z : {z:Ambient d | g z=a} => hreg z.val z.property
          letI := SmoothHoledBall.sourceChartedSpace hg hL hholeL reg₀
          letI := SmoothHoledBall.boundaryChartedSpace hg hL hholeL reg₀
          letI := SmoothHoledBall.source_isManifold hg hL hholeL reg₀
          letI := SmoothHoledBall.boundary_isManifold hg hL hholeL reg₀
          ∃ref : Reference (SmoothHoledBall.immersedRegion hg hL hholeL reg₀).boundary Q
              (SmoothHoledBall.outerBoundary g a c L),
            (∀x, ref.base.f.map x=x.val) ∧
            ref.base.f.map '' ref.collar.region={x:Ambient d | L-Q≤dist x c ∧ dist x c≤L} ∧
            ∃q₁ : Region ref, ∃γ : Path (Region.basePoint ref) q₁,
              (∀x, q₁.val.f.map x=H 1 x.val) ∧
              (∀u x, L-Q≤dist x.val c → (γ u).val.f.map x=x.val) := by
  have hg₁ := contDiff_function H g hg 1
  have hreg₁ : ∀z, function H g 1 z=a → 0<‖fderiv ℝ (function H g 1) z‖ :=
    fun z hz => level_regular H g hg hreg 1 ⟨z,hz⟩
  exact exists_restored_relative_path_all_outer H g hH hg hB hhole hreg hfix hzero hQ
    htube hshape
    (SmoothLevel.roundSublevel_normalMap_injOn hg₁ hρ hreg₁ hround hQρ)
    (fun z hz v hv => SmoothLevel.roundSublevel_curvature hg₁ hρ hreg₁ hround hQ.le hQρ hz v hv)

end ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall
open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall.exists_round_terminal_relative_path_all_outer
  unless (←getEnv).contains decl do
    throwError "Missing required declaration {decl}"
  for ax in ←Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
