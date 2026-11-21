import ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall
import ExtendibilityPaper.Geometry.TameClampedAmbientFamily

/-! The prescribed-radius amplified middle family is an actual continuous
path in the original-source tame parameter space. Its physical maps are the
same confined dilation composed with the original motion. The endpoints here
are the amplified endpoints; separate endpoint corrections restore them. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall
open TameParameterSpace SmoothDiffeomorphMovingHoledBall
variable {d : ℕ} [NeZero d]

theorem exists_fixedSource_amplified_path
    (H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d) (g : Ambient d→ℝ)
    (hH : ContDiff ℝ ∞ (fun p : ℝ×Ambient d => H p.1 p.2))
    (hg : ContDiff ℝ ∞ g) {a B : ℝ} {c : Ambient d} (hB : 0<B)
    (hhole : {z | g z≤a} ⊆ ball c B)
    (hreg : ∀z, g z=a → 0<‖fderiv ℝ g z‖)
    (hfix : ∀t∈Icc (0:ℝ) 1, ∀z, z∉ball c B → H t z=z)
    {Q : ℝ} (hQ : 0<Q) :
    ∃A : ℝ, ∃hA : 0<A, B+Q<A ∧ ∃s : ℝ, ∃hs : 1≤s,
      ∃L : ℝ, 2*s*A+2*Q<L ∧ ∃hL : 0<L,
        ∃hholeL : {z | g z≤a} ⊆ ball c L,
          let reg₀ := fun z : {z:Ambient d | g z=a} => hreg z.val z.property
          letI := SmoothHoledBall.sourceChartedSpace hg hL hholeL reg₀
          letI := SmoothHoledBall.boundaryChartedSpace hg hL hholeL reg₀
          letI := SmoothHoledBall.source_isManifold hg hL hholeL reg₀
          letI := SmoothHoledBall.boundary_isManifold hg hL hholeL reg₀
          ∃p₀ p₁ : Point (SmoothHoledBall.immersedRegion hg hL hholeL reg₀).boundary Q,
            ∃γ : Path p₀ p₁,
              (∀u x, (γ u).f.map x=ConfinedDilation.isotopy c hA hs 1
                (H (Real.smoothTransition u.val) x.val)) ∧
              (∀u x, L-Q≤dist x.val c → (γ u).f.map x=x.val) := by
  obtain ⟨A,hA,hBA,s,hs,L,hgap,hL,hholeL,htame,hfixed,_hlevels⟩ :=
    exists_fixedSource_amplification H g hH hg isCompact_Icc hB hhole hreg hfix hQ
  let reg₀ := fun z : {z:Ambient d | g z=a} => hreg z.val z.property
  let := SmoothHoledBall.sourceChartedSpace hg hL hholeL reg₀
  let := SmoothHoledBall.boundaryChartedSpace hg hL hholeL reg₀
  let := SmoothHoledBall.source_isManifold hg hL hholeL reg₀
  let := SmoothHoledBall.boundary_isManifold hg hL hholeL reg₀
  let f₀ := SmoothHoledBall.immersedRegion hg hL hholeL reg₀
  let F := ConfinedDilation.postcomposeFamily H c hA hs
  have hF : ContDiff ℝ ∞ (fun p : ℝ×Ambient d => F p.1 p.2) :=
    ConfinedDilation.contDiff_postcomposeFamily H c hA hs hH
  have ht : ∀t∈Icc (0:ℝ) 1, (f₀.postcompose (F t)).IsTame Q := htame
  refine ⟨A,hA,hBA,s,hs,L,hgap,hL,hholeL,
    TameClampedAmbientFamily.point f₀ F ht 0,TameClampedAmbientFamily.point f₀ F ht 1,
    TameClampedAmbientFamily.path f₀ F hF ht,?_,?_⟩
  · exact fun _ _ => rfl
  · intro u x hx
    exact hfixed _ (SmoothDiffeomorphClampedFamily.parameter_mem u.val) x.val hx

end ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall.exists_fixedSource_amplified_path
  unless (← getEnv).contains decl do
    throwError "Missing required declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
