import ExtendibilityPaper.Geometry.TameGrowthSelectedRoundBranch
import ExtendibilityPaper.Quantum.TameRoundBranch

/-!
# Actual round comparison witnesses over moving boundary components

The entire physical ball section is constructed on its moving source
component. Its full branch lies in the selected width-six host and its
round outer witness lies in the selected width-two host. The same complete
working buffer admits the reference ball and every round-witness data ball.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff ENNReal

namespace ExtendibilityPaper.TameSelectedRoundBranch
open Geometry Geometry.TameGrowth Geometry.TameParameterSpace Geometry.WorkingCollar
open TameStateFamily ImmersedConstraints TameRoundBranch

universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}

/-- A genuine admitted round comparison branch with no exterior witness
over the fixed components. The raw source containment adapter is unchanged. -/
theorem exists_admitted_causalRound_branch (p : Point b R) (y : N)
    {fixed : Set N} (hfixed : IsClopen fixed) (hy : y ∉ fixed)
    {D K r : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D K*r ≤ R)
    (hbuffer : p.HasDataBuffer U (8*r)) :
    letI : CompactSpace N := b.compactSpace
    letI : T2Space N := b.embedding.t2Space
    let s := workingSource H p (8*r) (by positivity) (working_width_lt hr hscale)
    let center := causalRoundCenter (p.f.boundaryMap y) (p.normal.map y) D K r
    let S := causalRoundFactor D K*r
    let q := (causalRoundFactor D K+6)*r
    ∃ branch : BallSection s center q,
      ball center R ⊆ U ∧
      branch.patch ⊆ selectedWitnessRegion b (8*r) fixed (6*r) ∧
      branch.patch ∩ s.map ⁻¹' ball center (S+2*r) ⊆
        selectedWitnessRegion b (8*r) fixed (2*r) ∧
      closedBall center (S+3*r) ⊆ ball center q ∧
      q ≤ R ∧ r ≤ S ∧
      (∀ x ∈ ball center (S+2*r), ball x R ⊆ U) ∧
      (∀ (depth : ℝ) (A : Set (N × ℝ)),
        (∀ z ∈ A, p.f.boundaryEDist y z.1 < ENNReal.ofReal (R/32)) →
        A ⊆ Set.univ ×ˢ Icc (-R/32) (R/32) →
        p.f.sourceOffsetMap p.normal '' A ⊆ ball center q →
        placedSourceSet p (8*r) depth A ⊆ branch.patch) := by
  dsimp only
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  obtain ⟨B,hopen,hright,hfull,hsmall,hclosed,hqR,hrS,hcontains⟩ :=
    hc.exists_causalRound_selected_branch hu.some y hfixed hy hr hscale
  let p : Point f.boundary R := ⟨f,rfl,n,hR,hc,hu⟩
  let s := workingSource H p (8*r) (by positivity) (working_width_lt hr hscale)
  let center := causalRoundCenter (f.boundaryMap y) (n.map y) D K r
  let S := causalRoundFactor D K*r
  let q := (causalRoundFactor D K+6)*r
  let branch : BallSection s center q := ⟨B,hopen,hright⟩
  have hq : 0 < q := by
    have hL := causalRoundFactor_pos D K
    dsimp [q]
    positivity
  refine ⟨branch, branch_data_admitted (8*r) (by positivity) (working_width_lt hr hscale)
    hq p hbuffer branch, hfull, hsmall, hclosed, hqR, hrS, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ ball center q :=
      hclosed ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hx)
    exact ballSection_data_buffer p (by positivity) (working_width_lt hr hscale)
      hbuffer branch x hx'
  · intro depth A hsource hheight hphysical
    exact hcontains depth A hsource hheight hphysical

end ExtendibilityPaper.TameSelectedRoundBranch

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.TameSelectedRoundBranch.exists_admitted_causalRound_branch
  unless (← getEnv).contains decl do
    throwError "Unknown audited declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
