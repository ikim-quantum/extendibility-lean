import ExtendibilityPaper.Geometry.NormalTubeShortChordCover
import ExtendibilityPaper.Geometry.NormalTubeStability

/-! A stability atlas constructed from an actual tame embedded boundary.
The original curvature bound and embedded tube give charts at fixed fractions
of the tame radius. Explicit estimates on a later perturbation guarantee its
global tube remains injective. No chart coverage or local/global injectivity
of that perturbation is included among the perturbation hypotheses. -/

noncomputable section
open Set Metric
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace N] [T2Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- Charts are constructed before the perturbation. Their scale is a fixed
fraction of the original tame radius; all new tube injectivity follows from
position, graph, and normal estimates. The theorem does not itself construct
a smoothed hypersurface satisfying those estimates. -/
theorem CurvatureBound.exists_uniform_tube_stability_atlas
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R)) :
    ∃ g : ∀ x : N,f.LocalBoundaryGraph normal x (R/8),
      ∀ (F₁ n₁ : N → Ambient d) (ε h α β L : ℝ),
        0 ≤ α → 0 ≤ β → 0 ≤ L → 0 ≤ h →
        (∀ x,dist (F₁ x) (f.boundaryMap x) ≤ ε) → (∀ x,‖n₁ x‖ ≤ 1) →
        2*ε+2*h < R/512 → α+h*L+β < 1 →
        (∀ i,∀ v ∈ ball (f.projectedBoundary normal i i) (R/32),
          ∀ w ∈ ball (f.projectedBoundary normal i i) (R/32),
            ‖(F₁ ((g i).map v)-(v:Ambient d))-
              (F₁ ((g i).map w)-(w:Ambient d))‖ ≤ α*‖v-w‖) →
        (∀ i,∀ v ∈ ball (f.projectedBoundary normal i i) (R/32),
          ‖n₁ ((g i).map v)-normal.map i‖ ≤ β) →
        (∀ i,∀ v ∈ ball (f.projectedBoundary normal i i) (R/32),
          ∀ w ∈ ball (f.projectedBoundary normal i i) (R/32),
            ‖n₁ ((g i).map v)-n₁ ((g i).map w)‖ ≤ L*‖v-w‖) →
        InjOn (fun p : N × ℝ => F₁ p.1+p.2 • n₁ p.1) (univ ×ˢ Icc (-h) h) := by
  obtain ⟨g,hcover⟩ := hc.exists_uniform_short_chord_graph_family hR hTube
  refine ⟨g,?_⟩
  intro F₁ n₁ ε h α β L hα hβ hL hh hclose hn₁ hscale hsmall hres hcap hLip
  exact normalTube_injOn_of_quantitative_graph_charts f.boundaryMap F₁ n₁
    hα hβ hL hh hclose hn₁ hscale hsmall normal.map normal.norm_one
    (fun i => (g i).map) (fun i => ball (f.projectedBoundary normal i i) (R/32))
    hcover hres hcap hLip

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_uniform_tube_stability_atlas do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in constructed tame tube stability"
