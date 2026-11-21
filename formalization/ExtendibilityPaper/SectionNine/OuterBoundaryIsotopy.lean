import ExtendibilityPaper.Geometry.SmoothDiskAmbientDiffeomorph
import ExtendibilityPaper.Geometry.TameParameterSpace
import Mathlib.Topology.Connected.PathConnected

/-! Restriction of a deformation through standard bridges to a marked outer
sphere (Section 9). The restriction uses only the injectivity of the physical
map on the material annulus. A smooth filling is transported separately, when
an ambient diffeomorphism extending the endpoint correspondence is given. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff unitInterval
namespace ExtendibilityPaper.SectionNine.OuterBoundaryIsotopy
open Geometry Geometry.TameParameterSpace

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- A parametrization of the marked sphere in the material boundary, followed
by the genuine boundary inclusion. -/
def mark (b : SmoothBoundary d M N)
    (s : C^∞⟮𝓡 (d-1), RoundBall.Boundary d; 𝓡 (d-1), N⟯) :
    C^∞⟮𝓡 (d-1), RoundBall.Boundary d; 𝓡∂ d, M⟯ :=
  b.inclusion.comp s

/-- Joint smoothness of an actual regular homotopy passes to its fixed
material sphere, including when the immersion self-intersects elsewhere. -/
theorem smooth_restriction (g : ℝ → ImmersedRegion d M N)
    (hg : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun z : ℝ × M => (g z.1).map z.2))
    (s : C^∞⟮𝓡 (d-1), RoundBall.Boundary d; 𝓡 (d-1), N⟯) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 (d-1))) (𝓡 d) ∞
      (fun z : ℝ × RoundBall.Boundary d => (g z.1).map (mark b s z.2)) :=
  hg.comp (contMDiff_fst.prodMk ((mark b s).contMDiff.comp contMDiff_snd))

/-- With an immersed material marking, the restricted smooth map has
injective differential, including at attachments to the tube. -/
theorem restriction_differential_injective (g : ImmersedRegion d M N)
    (s : C^∞⟮𝓡 (d-1), RoundBall.Boundary d; 𝓡 (d-1), N⟯)
    (hs : ∀ x, Function.Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) s x))
    (x : RoundBall.Boundary d) :
    Function.Injective (mfderiv (𝓡 (d-1)) (𝓡 d) (g.map ∘ mark b s) x) := by
  rw [mfderiv_comp x (g.map.contMDiff.mdifferentiable (by simp) _)
    ((mark b s).contMDiff.mdifferentiable (by simp) _)]
  apply (g.differential_injective _).comp
  change Function.Injective (mfderiv (𝓡 (d-1)) (𝓡∂ d) (b.inclusion ∘ s) x)
  rw [mfderiv_comp x (b.inclusion.contMDiff.mdifferentiable (by simp) _)
    (s.contMDiff.mdifferentiable (by simp) _)]
  exact (b.differential_injective _).comp (hs x)

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
  [LocallyCompactSpace M]

/-- The track of the outer sphere is a closed embedding in spacetime, with
the prescribed starting map and the terminal map up to its given marking.
An independent endpoint parametrization need not extend over a disk. -/
theorem outerSphereTrack {p q : Point b R} (γ : Path p q)
    (s : C^∞⟮𝓡 (d-1), RoundBall.Boundary d; 𝓡 (d-1), N⟯)
    (hs : Function.Injective s) (A : Set M) (hA : range (mark b s) ⊆ A)
    (hemb : ∀ t, InjOn (γ t).f.map A)
    (e₀ e₁ : RoundBall.Boundary d → Ambient d)
    (θ : Diffeomorph (𝓡 (d-1)) (𝓡 (d-1)) (RoundBall.Boundary d) (RoundBall.Boundary d) ∞)
    (h₀ : ∀ x, p.f.map (mark b s x) = e₀ x)
    (h₁ : ∀ x, q.f.map (mark b s x) = e₁ (θ x)) :
    ∃ H : I × RoundBall.Boundary d → Ambient d,
      (∀ t x, H (t,x) = (γ t).f.map (mark b s x)) ∧ Continuous H ∧
      IsClosedEmbedding (fun z => (z.1,H z)) ∧
      (∀ t : I, IsClosedEmbedding (fun x => H (t,x))) ∧
      (∀ x, H (0,x) = e₀ x) ∧ (∀ x, H (1,x) = e₁ (θ x)) ∧
      range (fun x => H (1,x)) = range e₁ := by
  let H := fun z : I × RoundBall.Boundary d => (γ z.1).f.map (mark b s z.2)
  have hH : Continuous H :=
    ((Point.continuous_mapContinuous.comp γ.continuous).comp continuous_fst).eval
      ((mark b s).contMDiff.continuous.comp continuous_snd)
  have hi (t : I) : Function.Injective (fun x => H (t,x)) := by
    intro x y hxy
    apply hs
    apply b.embedding.injective
    exact hemb t (hA ⟨x,rfl⟩) (hA ⟨y,rfl⟩) hxy
  have hstop (x) : H (1,x) = e₁ (θ x) := by simpa [H] using h₁ x
  refine ⟨H,fun _ _ => rfl,hH,(continuous_fst.prodMk hH).isClosedEmbedding ?_,
    fun t => (hH.comp (continuous_const.prodMk continuous_id)).isClosedEmbedding (hi t),
    fun x => ?_,hstop,?_⟩
  · rintro ⟨t,x⟩ ⟨u,y⟩ h
    obtain rfl : t = u := congrArg Prod.fst h
    exact Prod.ext rfl (hi t (congrArg Prod.snd h))
  · simpa [H] using h₀ x
  · ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨θ x,(hstop x).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨θ.symm x,(hstop (θ.symm x)).trans (congrArg e₁ (θ.apply_symm_apply x))⟩

/-- Given the endpoint of an ambient isotopy taking the initial sphere
onto the boundary of a smooth disk, pull that disk back to a smooth filling
of the initial physical sphere, without fixing a boundary parametrization. -/
theorem smoothFilling_of_ambientEndpoint (S : Set (Ambient d))
    (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
    (D : SmoothDiskEmbedding d) (he : e '' S = range D.boundaryMap) :
    ∃ F : SmoothDiskEmbedding d, range F.boundaryMap = S ∧ F.image = e.symm '' D.image := by
  refine ⟨D.postcompose e.symm,?_,D.postcompose_image e.symm⟩
  change range (e.symm ∘ D.boundaryMap) = S
  rw [Set.range_comp,← he,Set.image_image]
  simp

/-- Specializing to the round target identifies the entire physical disk
as the inverse image of the round filling. -/
theorem roundFilling_of_ambientEndpoint (S : Set (Ambient d))
    (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
    (he : e '' S = Metric.sphere 0 1) :
    ∃ F : SmoothDiskEmbedding d, range F.boundaryMap = S ∧
      F.image = e.symm '' Metric.closedBall 0 1 := by
  refine ⟨SmoothDiskEmbedding.ofAmbientDiffeomorph e.symm,?_,
    SmoothDiskEmbedding.ofAmbientDiffeomorph_image _⟩
  rw [SmoothDiskEmbedding.ofAmbientDiffeomorph_boundary_range,← he,Set.image_image]
  simp

end ExtendibilityPaper.SectionNine.OuterBoundaryIsotopy

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.OuterBoundaryIsotopy.smooth_restriction,
      ``ExtendibilityPaper.SectionNine.OuterBoundaryIsotopy.restriction_differential_injective,
      ``ExtendibilityPaper.SectionNine.OuterBoundaryIsotopy.outerSphereTrack,
      ``ExtendibilityPaper.SectionNine.OuterBoundaryIsotopy.smoothFilling_of_ambientEndpoint,
      ``ExtendibilityPaper.SectionNine.OuterBoundaryIsotopy.roundFilling_of_ambientEndpoint] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
