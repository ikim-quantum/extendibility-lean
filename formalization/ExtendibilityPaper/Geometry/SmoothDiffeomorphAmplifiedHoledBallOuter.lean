import ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall

/-! # Prescribed-radius amplification with a distant fixed outer sphere

For a compact smooth family moving a regular hole inside a fixed support,
the same amplification choices work for EVERY sufficiently distant outer sphere.
first amplify the actual inner-level tube and curvature. Choose the outer
ball afterward. Pulling its actual collar back onto the original source
gives tameness at the prescribed radius for the same confined ambient maps.
Restoring unamplified endpoints remains a separate path assembly.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall
open SmoothDiffeomorphTransportedLevel SmoothDiffeomorphMovingHoledBall
variable {d : ℕ} [NeZero d] {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The inner radius and core are obtained from the actual raw family;
the outer threshold is chosen after the desired radius is given, and all larger
outer radii work with the same core and amplification.
Every resulting immersion uses the unchanged original source and fixes the
whole closed outer collar of the prescribed depth. -/
theorem exists_fixedSource_amplification_all_outer
    (H : P → Ambient d ≃ₘ[ℝ] Ambient d) (g : Ambient d→ℝ)
    (hH : ContDiff ℝ ∞ (fun p : P×Ambient d => H p.1 p.2))
    (hg : ContDiff ℝ ∞ g) {K : Set P} (hK : IsCompact K)
    {a B : ℝ} {c : Ambient d} (hB : 0<B)
    (hhole : {z | g z≤a} ⊆ ball c B)
    (hreg : ∀z, g z=a → 0<‖fderiv ℝ g z‖)
    (hfix : ∀t∈K, ∀z, z∉ball c B → H t z=z)
    {Q : ℝ} (hQ : 0<Q) :
    ∃A : ℝ, ∃hA : 0<A, B+Q<A ∧ ∃s : ℝ, ∃hs : 1≤s,
      ∃L₀ : ℝ, 0<L₀ ∧ ∀L : ℝ, L₀≤L → 2*s*A+2*Q<L ∧ ∃hL : 0<L,
        ∃hholeL : {z | g z≤a} ⊆ ball c L,
          letI := SmoothHoledBall.sourceChartedSpace hg hL hholeL (fun z => hreg z.val z.property)
          letI := SmoothHoledBall.boundaryChartedSpace hg hL hholeL (fun z => hreg z.val z.property)
          (∀t∈K, (familyImmersion (ConfinedDilation.postcomposeFamily H c hA hs)
            g hg hL hholeL hreg t).IsTame Q) ∧
          (∀t∈K, ∀z, L-Q≤dist z c →
            ConfinedDilation.postcomposeFamily H c hA hs t z=z) ∧
          (∀t∈K,
            let q := function (ConfinedDilation.postcomposeFamily H c hA hs) g t
            ContDiff ℝ ∞ q ∧ (∀z, q z=a → 0<‖fderiv ℝ q z‖) ∧
              InjOn (NormalTube.normalMap Subtype.val
                (fun z : {z:Ambient d // q z=a} => SmoothLevel.normal q z.val))
                (univ ×ˢ Ioo (-Q) Q) ∧
              (∀z, q z=a → Q*‖fderiv ℝ (SmoothLevel.normal q) z‖≤1) ∧
              {z | q z≤a} ⊆ ball c (s*A)) := by
  have hsub : IsCompact {z | g z≤a} := isCompact_initialHole g hg hhole
  obtain ⟨r,A,_,hA,hBA,_,hamp⟩ :=
    SmoothDiffeomorphAmplifiedLevel.exists_amplification H g hH hg hK a hsub hreg c (B+Q)
  obtain ⟨s,hs,_,hdata⟩ := hamp Q hQ
  have hs0 : 0<s := zero_lt_one.trans_le hs
  have hAA : A≤s*A := by nlinarith [hA]
  let L₀ := 2*s*A+2*Q+1
  have hL₀ : 0<L₀ := by dsimp [L₀]; nlinarith [mul_pos hs0 hA]
  refine ⟨A,hA,hBA,s,hs,L₀,hL₀,?_⟩
  intro L hLlarge
  have hgap : 2*s*A+2*Q<L := by dsimp [L₀] at hLlarge; linarith
  have hL : 0<L := by nlinarith [mul_pos hs0 hA]
  have hBL : B≤L := by nlinarith
  have hBQ : B≤L-Q := by nlinarith
  have hAL : 2*(s*A)≤L := by nlinarith
  have hAQ : 2*(s*A)≤L-Q := by nlinarith
  have hQL : Q≤L := by nlinarith [mul_pos hs0 hA]
  have hdepth : s*A≤L-2*Q := by nlinarith [mul_pos hs0 hA]
  have hholeL : {z | g z≤a} ⊆ ball c L := hhole.trans (ball_subset_ball hBL)
  let F := ConfinedDilation.postcomposeFamily H c hA hs
  have hFfix : ∀t∈K, ∀z, z∉ball c L → F t z=z :=
    fun t ht z hz => ConfinedDilation.postcomposeFamily_fixed H c hA hs hfix hBL hAL t ht hz
  refine ⟨hgap,hL,hholeL,?_⟩
  let := SmoothHoledBall.sourceChartedSpace hg hL hholeL (fun z => hreg z.val z.property)
  let := SmoothHoledBall.boundaryChartedSpace hg hL hholeL (fun z => hreg z.val z.property)
  constructor
  · intro t ht
    have hd := hdata t ht
    change ContDiff ℝ ∞ (function F g t) ∧
      (∀z, function F g t z=a → 0<‖fderiv ℝ (function F g t) z‖) ∧
      InjOn (NormalTube.normalMap Subtype.val
        (fun z : {z:Ambient d // function F g t z=a} => SmoothLevel.normal (function F g t) z.val))
        (univ ×ˢ Ioo (-Q) Q) ∧
      (∀z, function F g t z=a → Q*‖fderiv ℝ (SmoothLevel.normal (function F g t)) z‖≤1) ∧
      {z | function F g t z≤a} ⊆ ball c (s*A) at hd
    let := SmoothHoledBall.sourceChartedSpace (contDiff_function F g hg t) hL
      (hole_subset_ball F g hholeL hFfix t ht) (level_regular F g hg hreg t)
    let := SmoothHoledBall.boundaryChartedSpace (contDiff_function F g hg t) hL
      (hole_subset_ball F g hholeL hFfix t ht) (level_regular F g hg hreg t)
    have htame := SmoothHoledBall.isTame_of_normal_fderiv_bound
      (contDiff_function F g hg t) hL (hole_subset_ball F g hholeL hFfix t ht)
      (level_regular F g hg hreg t) hQ hQL
      (show {z | function F g t z=a} ⊆ closedBall c (L-2*Q) from fun z hz =>
        (hd.2.2.2.2 hz.le).le.trans hdepth) hd.2.2.1 hd.2.2.2.1
    have hpull := (sourceReparametrization F g hg hL hholeL hreg hFfix t ht).isTame_immersedRegion
      (SmoothHoledBall.immersedRegion (contDiff_function F g hg t) hL
        (hole_subset_ball F g hholeL hFfix t ht) (level_regular F g hg hreg t)) rfl htame
    rw [sourceReparametrization_immersedRegion F g hg hL hholeL hreg hFfix t ht] at hpull
    exact hpull
  · constructor
    · intro t ht z hz
      exact ConfinedDilation.postcomposeFamily_fixed_closedCollar H c hA hs hfix hBQ hAQ t ht hz
    · exact hdata

end ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall.exists_fixedSource_amplification_all_outer
  unless (← getEnv).contains decl do
    throwError "Missing required declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
