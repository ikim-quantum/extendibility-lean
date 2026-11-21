import ExtendibilityPaper.SectionNine.BridgeUnmarkedFilledDeformation

/-! An exact source criterion for deforming a bridge to a given smoothly
presented bridge. The converse uses the diffeomorphism of the material
sources supplied by the deformation. The ambient position of the tube
plays no role in this implication. -/
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace BridgeFrame

variable {d : ℕ} [NeZero d]
  {M N M' N' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  {b : SmoothBoundary d M N} {b' : SmoothBoundary d M' N'}

def PuncturedPresentation.pullback (P : PuncturedPresentation d M N)
    (e : SmoothBoundaryReparametrization b' b) : PuncturedPresentation d M' N' where
  j := e.immersedRegion P.j
  injective := P.injective.comp e.source.injective
  body := P.body
  hole := P.hole
  inside := P.inside
  apart := P.apart
  occupied := by
    change range (P.j.map ∘ e.source) = _
    have onto : Surjective (fun x => e.source x) := e.source.surjective
    exact (onto.range_comp P.j.map).trans P.occupied

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  [IsManifold (𝓡∂ d) ∞ M'] [IsManifold (𝓡 (d-1)) ∞ N'] [CompactSpace M'] [T2Space M']
  {R δ : ℝ}

/-- For fixed physical endpoints with standard annular ends, once the source
of the first is smoothly presented, the full labeled deformation at radius
`R` and separation `δ` exists exactly when the second material source also
admits a smooth presentation as a disk with two holes. -/
theorem filled_deformation_iff_punctured_presentation (hd : 2 ≤ d) (p : Point b R) (q : Point b' R)
    (P : PuncturedPresentation d M N)
    (a : Bool → MarkedAnnularEnd p.f) (c : Bool → MarkedAnnularEnd q.f)
    (apart : Disjoint (a false).source (a true).source)
    (apart' : Disjoint (c false).source (c true).source)
    (near : ∀ i n, (a i).mark (n,1) ∈ interior (a i).source)
    (near' : ∀ i n, (c i).mark (n,1) ∈ interior (c i).source)
    (tame : ∀ i, (a i).outer.toImmersedRegion.IsTame R)
    (tame' : ∀ i, (c i).outer.toImmersedRegion.IsTame R)
    (pos : 0 ≤ δ) (gap : ∀ x ∈ (a false).outer.image, ∀ y ∈ (a true).outer.image, δ ≤ dist x y)
    (gap' : ∀ x ∈ (c false).outer.image, ∀ y ∈ (c true).outer.image, δ ≤ dist x y) :
    (∃ (e : SmoothBoundaryReparametrization b b') (labels : Bool → RoundBall.Boundary d → N),
      (∀ i, range (labels i) = b.inclusion ⁻¹' (a i).outerSource) ∧
      (∀ i, e.boundary '' range (labels i) = b'.inclusion ⁻¹' (c i).outerSource) ∧
      FilledOuterConnection labels δ p (e.point q)) ↔ Nonempty (PuncturedPresentation d M' N') := by
  constructor
  · rintro ⟨e, -, -⟩
    exact ⟨P.pullback e.symm⟩
  · rintro ⟨Q⟩
    exact unmarked_filled_bridge_deformation hd p q P Q a c apart apart' near near'
      tame tame' pos gap gap'

end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.SectionNine.BridgeSpine.filled_deformation_iff_punctured_presentation do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
