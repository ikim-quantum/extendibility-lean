import ExtendibilityPaper.AmplifiedTransport
import ExtendibilityPaper.Geometry.RawFamilyParametricInterval
import ExtendibilityPaper.Quantum.RoundBallExistence
import ExtendibilityPaper.Quantum.RoundBallUniqueness
import ExtendibilityPaper.Quantum.TameStateFamilyWidth

/-! Uniqueness on an immersed ball given a deformation on the standard ball
source. The deformation may use any positive tame radius. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionSeven.ImmersedBallUniqueness
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe
open TameStateFamily TameNearbyBidirectional

universe u
variable {d : ℕ} [NeZero d] {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {R r micro : ℝ} (D : BallData H R)

/-- At a geometric ball, the canonical fiber and the radial fiber agree
on the original spin occurrences, including occurrences on the boundary. -/
theorem round_fiber_eq (center : Ambient d) (hR : 0 < R) (hr : 0 < r)
    (hw : 8*r < R) (hrR : r ≤ R) :
    states D hr hw hrR (RoundBall.point d center R hR) =
      RoundBallStateFamily.stateSet D center R r hr hrR hrR := by
  change TameStateFamily.stateSet D (8*r) _ _ _ _ _ _ = _
  rw [TameStateFamily.stateSet_width_eq (c := 3*r) _ _ (by positivity)
    (by linarith) D hr hrR _ (by linarith)]
  rfl

/-- A deformation at a smaller positive tame radius to the radius-`R`
round ball gives exactly one density on the original immersed source. -/
theorem existsUnique_of_deformation (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
    (hscale : r ≤ (MainScales.constants d).macroscopic*R)
    (hD : Admission.IsReferenceExtendible D (standardScheduledConfigurations d micro r))
    (p : Point (RoundBall.boundary d) R) (center : Ambient d)
    {ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    (h : Joined (p.restrictScale hε hεR)
      ((RoundBall.point d center R p.positive).restrictScale hε hεR)) :
    ∃! ρ, ρ ∈ states D hr (MainScales.constants_working_width_lt hr hscale)
      (MainScales.constants_reference_le_data hr hscale) p := by
  have hrR := MainScales.constants_reference_le_data hr hscale
  have hw := MainScales.constants_working_width_lt hr hscale
  have hmic := MainScales.microscopic_bound hsmall
  obtain ⟨e⟩ := TameTransport.exists_comparison_of_smaller_scale_joined
    hr hmicro hsmall hscale D hD hε hεR h
  have half : r ≤ MainScales.macroscopic d * (R/2) := by
    change r ≤ (MainScales.macroscopic d / 2)*R at hscale
    linarith
  have hex := (RoundBallStateFamily.stateSet_nonempty_iff D center R r hr hrR hrR).2
    (RoundBallExistence.witnessSet_nonempty D center hr (MainScales.curvature_bound half)
      hmicro hmic hD R hrR)
  have hsub := RoundBallUniqueness.stateSet_subsingleton D center R r hr hrR hrR
    hmicro hmic hD
  rw [← round_fiber_eq D center p.positive hr hw hrR] at hex hsub
  obtain ⟨ρ, hρ⟩ := e.nonempty_iff.mpr hex
  exact ⟨ρ, hρ, fun _ hτ => (e.subsingleton_iff.mpr hsub) hτ hρ⟩

/-- The radius for an ordinary smooth regular homotopy is constructed
from compactness of the source and of the closed parameter interval. -/
theorem existsUnique_of_regularHomotopy (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
    (hscale : r ≤ (MainScales.constants d).macroscopic*R)
    (hD : Admission.IsReferenceExtendible D (standardScheduledConfigurations d micro r))
    (p : Point (RoundBall.boundary d) R) (center : Ambient d)
    (g : unitInterval → ImmersedRegion d (RoundBall.Source d) (RoundBall.Boundary d))
    (hb : ∀ t, p.f.boundary = (g t).boundary)
    (hF : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun x : unitInterval × RoundBall.Source d => (g x.1).map x.2))
    (h₀ : g 0 = p.f) (h₁ : g 1 = (RoundBall.point d center R p.positive).f) :
    ∃! ρ, ρ ∈ states D hr (MainScales.constants_working_width_lt hr hscale)
      (MainScales.constants_reference_le_data hr hscale) p := by
  obtain ⟨δ, hδ, ht⟩ := p.collar.exists_uniform_isTame
    (IP := 𝓡∂ 1) p.positive g hb hF
  let q (t : unitInterval) := Point.ofTame (g t) ((hb t).symm.trans p.boundary_eq) (ht t)
  have hq : Continuous q := Point.continuous_ofTame_family g _ ht hF
  let ε := min δ R
  have hε : 0 < ε := lt_min hδ p.positive
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεR : ε ≤ R := min_le_right _ _
  apply existsUnique_of_deformation D hr hmicro hsmall hscale hD p center hε hεR
  refine ⟨{ toFun := fun t => (q t).restrictScale hε hεδ
            continuous_toFun := (Point.continuous_restrictScale hε hεδ).comp hq
            source' := ?_, target' := ?_ }⟩
  · exact Point.eq_of_immersion_eq _ _ h₀
  · exact Point.eq_of_immersion_eq _ _ h₁

end ExtendibilityPaper.SectionSeven.ImmersedBallUniqueness
