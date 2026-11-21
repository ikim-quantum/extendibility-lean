import ExtendibilityPaper.AmplifiedTransport
import ExtendibilityPaper.Geometry.RawFamilyParametricInterval
import ExtendibilityPaper.Geometry.TamePointMapExt

/-! Global transport for raw regular homotopies on fixed material sources.
The curvature and collar hypotheses are imposed at the endpoints. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionSeven.RegularHomotopy
open _root_.ExtendibilityPaper.Geometry Geometry.TameParameterSpace Geometry.MicroRecipe
open TameNearbyBidirectional
universe u
variable {d : ℕ} [NeZero d]
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r micro : ℝ}

/-- A common tame radius for an entire compact family of physical maps.
The initial point supplies a collar for the source manifold. -/
theorem compact_family (p : Point b R)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type*} [TopologicalSpace V] {I : ModelWithCorners ℝ E V}
    {P : Type*} [TopologicalSpace P] [ChartedSpace V P] [IsManifold I ∞ P]
    [CompactSpace P] [T2Space P]
    (f : P → ImmersedRegion d M N)
    (hs : ContMDiff (I.prod (𝓡∂ d)) (𝓡 d) ∞ (fun x : P × M => (f x.1).map x.2)) :
    ∃ ε, 0 < ε ∧ ε ≤ R ∧ ∃ q : P → Point b ε,
      Continuous q ∧ ∀ t x, (q t).f.map x = (f t).map x := by
  have : CompactSpace N := b.compactSpace
  have : T2Space N := b.embedding.t2Space
  let g (t : P) : ImmersedRegion d M N := { f t with boundary := b }
  obtain ⟨δ, hδ, ht⟩ := p.collar.exists_uniform_isTame (IP := I) p.positive g
    (fun _ => p.boundary_eq) hs
  let w (t : P) : Point b δ := Point.ofTame (g t) rfl (ht t)
  have hw : Continuous w := Point.continuous_ofTame_family g (fun _ => rfl) ht hs
  have hε := lt_min hδ p.positive
  refine ⟨min δ R, hε, min_le_right _ _, fun t => (w t).restrictScale hε (min_le_left _ _),
    (Point.continuous_restrictScale hε (min_le_left _ _)).comp hw, fun _ _ => rfl⟩

/-- A raw regular homotopy between two tame endpoints gives a uniformly
controlled path, before amplification, with exactly the original maps. -/
theorem path_lift (p₀ p₁ : Point b R) (f : unitInterval → ImmersedRegion d M N)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun x : unitInterval × M => (f x.1).map x.2))
    (h₀ : ∀ x, (f 0).map x = p₀.f.map x) (h₁ : ∀ x, (f 1).map x = p₁.f.map x) :
    ∃ ε, ∃ hε : 0 < ε, ∃ hεR : ε ≤ R,
      ∃ γ : Path (p₀.restrictScale hε hεR) (p₁.restrictScale hε hεR),
        ∀ t x, (γ t).f.map x = (f t).map x := by
  obtain ⟨ε, hε, hεR, q, hq, hf⟩ := compact_family p₀ f hs
  let γ : Path (p₀.restrictScale hε hεR) (p₁.restrictScale hε hεR) :=
    { toFun := q
      continuous_toFun := hq
      source' := Point.eq_of_map_eq _ _ (fun x => (hf 0 x).trans (h₀ x))
      target' := Point.eq_of_map_eq _ _ (fun x => (hf 1 x).trans (h₁ x)) }
  exact ⟨ε, hε, hεR, γ, hf⟩

variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable (D : BallData H R) (hr : 0 < r) (hmicro : 0 < micro)
  (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
  (hscale : r ≤ (MainScales.constants d).macroscopic*R)
  (hD : Admission.IsReferenceExtendible D (standardScheduledConfigurations d micro r))

include hmicro hsmall hD in
/-- CPTP isomorphism for any two tame endpoints joined by a smooth
regular homotopy on the original source, including untame intermediates
at the data radius. -/
theorem comparison (p₀ p₁ : Point b R) (f : unitInterval → ImmersedRegion d M N)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun x : unitInterval × M => (f x.1).map x.2))
    (h₀ : ∀ x, (f 0).map x = p₀.f.map x) (h₁ : ∀ x, (f 1).map x = p₁.f.map x) :
    Nonempty (ChannelIso
      (states D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) p₀)
      (states D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) p₁)) := by
  obtain ⟨_, hε, hεR, γ, _⟩ := path_lift p₀ p₁ f hs h₀ h₁
  exact TameTransport.exists_comparison_of_smaller_scale_joined hr hmicro hsmall hscale D hD
    hε hεR ⟨γ⟩

end ExtendibilityPaper.SectionSeven.RegularHomotopy
