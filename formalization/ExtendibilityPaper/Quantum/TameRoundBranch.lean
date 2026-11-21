import ExtendibilityPaper.Geometry.TameGrowthRoundEnclosure
import ExtendibilityPaper.Quantum.TameStateFamily

/-!
# Actual admitted round-enclosure branches on the tame working source

Curvature constructs the local graph and its inverse physical ball section.
The tame parameter's actual collar places that branch in the width-eight
completion. Its complete comparison ball fits the width-six witness, while
its precise round outer witness stays inside the original width-two witness.
The full working data buffer supplies every required original-radius data
ball, including the buffer throughout the round witness.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff ENNReal

namespace ExtendibilityPaper.TameRoundBranch

open Geometry Geometry.TameGrowth Geometry.TameParameterSpace Geometry.WorkingCollar
open TameStateFamily ImmersedConstraints

universe u v w

/-- The round-enclosure scale leaves room for the entire width-eight source. -/
theorem working_width_lt {D K r R : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D K*r ≤ R) : 8*r < R := by
  have hbox := causalRound_scale_large_box hr hscale
  have hL := causalRoundFactor_pos D K
  nlinarith [mul_pos hL hr]

variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- The actual signed source set placed in the fixed-boundary completion.
This only transports the original collar construction across boundary equality. -/
def placedSourceSet (p : Point b R) (a depth : ℝ) (A : Set (N × ℝ)) :
    Set (Completion b a) :=
  p.boundary_eq ▸
    outwardPlacement p.collar a depth '' (bandProjection a depth ⁻¹' A)

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}

/-- The completed physical data buffer admits every original-radius ball
centered anywhere in a genuine ball section. -/
theorem ballSection_data_buffer (p : Point b R) {a : ℝ} (ha : 0 ≤ a) (haR : a < R)
    (hbuffer : p.HasDataBuffer U a) {center : Ambient d} {q : ℝ}
    (branch : BallSection (workingSource H p a ha haR) center q) :
    ∀ x ∈ ball center q, ball x R ⊆ U := by
  intro x hx
  have he : p.completedMap a (branch.section ⟨x,hx⟩) = x := branch.right_inverse ⟨x,hx⟩
  simpa only [he] using hbuffer (branch.section ⟨x,hx⟩)

/-- Construct an actual comparison branch from a tame point alone. Its
inner round witness has the precise strict width-two containment required
by round uniqueness; the full branch is an admitted larger local witness.
The final clause preserves the source-bound adapter for actual causal sets. -/
theorem exists_admitted_causalRound_branch (p : Point b R) (y : N)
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
      branch.patch ⊆ witnessRegion b (8*r) (6*r) ∧
      branch.patch ∩ s.map ⁻¹' ball center (S+2*r) ⊆ witnessRegion b (8*r) (2*r) ∧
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
    hc.exists_causalRound_branch hu.some y hr hscale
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

end ExtendibilityPaper.TameRoundBranch

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.TameRoundBranch.working_width_lt,
      ``ExtendibilityPaper.TameRoundBranch.ballSection_data_buffer,
      ``ExtendibilityPaper.TameRoundBranch.exists_admitted_causalRound_branch] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
