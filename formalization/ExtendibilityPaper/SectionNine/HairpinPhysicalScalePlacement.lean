import ExtendibilityPaper.SectionNine.HairpinPhysicalScaleSector
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorSeed

/-! Scale covariance of the placement of a bridge in a host source. A
placement of the similar point, at working width `s*a` and reference radius
`s*r`, in a host of the moved system is a placement of the original point,
at width `a` and radius `r`, in the pulled-back host of the original
system, and conversely for the pushed-forward host. The map is composed
with the scaling of the completion, the marked set of the host and the
labels of the half-collars are unchanged. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.HairpinPhysicalScale
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameStateFamily ImmersedConstraints
open GeometricCollar
universe u z
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ}
  {H : AmbientSpinSystem.{0,u} (Ambient d)}
  (c : Ambient d) (s : ℝ) (hs : 0 < s) (L : Ambient d ≃ₗᵢ[ℝ] Ambient d)
  (S : MetricSimilarity (Ambient d)) (hS : ∀ x, S x = c + s • L x)
  (p : Point b R) {a r : ℝ} {ends : Bool → Set N} {Q : Type z} [TopologicalSpace Q] {rings : Set Q}

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] in
private theorem scale_mem_witness {z : Completion b a} (hz : z ∈ witnessRegion b a (2*r)) :
    scaleHomeomorph b s hs a z ∈ witnessRegion b (s*a) (2*(s*r)) := by
  rw [← scaleHomeomorph_image_witness s hs r]
  exact mem_image_of_mem _ hz

include hS in
omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] in
/-- A placement of the similar point in a host of the moved system gives a
placement of the original point in the pulled-back host. -/
def seedGeometryOfSimilar {t' : Source (moveSystem H S) Q}
    (G : SeedGeometry (Point.similarity c s hs L p) (s*a) (s*r) ends t' rings) :
    SeedGeometry p a r ends (pullSource t') rings where
  map z := G.map (scaleHomeomorph b s hs a z)
  continuousOn := G.continuousOn.comp (scaleHomeomorph b s hs a).continuous.continuousOn
    (fun _ hz => scale_mem_witness s hs hz)
  injOn x hx y hy e := (scaleHomeomorph b s hs a).injective
    (G.injOn (scale_mem_witness s hs hx) (scale_mem_witness s hs hy) e)
  physical z hz := by
    change S.symm (t'.map (G.map (scaleHomeomorph b s hs a z))) = p.completedMap a z
    rw [G.physical _ (scale_mem_witness s hs hz), Point.similarity_completedMap, ← hS,
      S.symm_apply_apply]
  labels i := by
    have h := G.labels i
    rw [← scaleHomeomorph_image_occurrence c s hs L p (ends i), image_image] at h
    exact h

include hS in
omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] in
/-- A placement of the original point in a host gives a placement of the
similar point in the pushed-forward host of the moved system. -/
def seedGeometryToSimilar {t : Source H Q} (G : SeedGeometry p a r ends t rings) :
    SeedGeometry (Point.similarity c s hs L p) (s*a) (s*r) ends (pushSource t S) rings where
  map z := G.map ((scaleHomeomorph b s hs a).symm z)
  continuousOn := G.continuousOn.comp (scaleHomeomorph b s hs a).symm.continuous.continuousOn
    (fun z hz => by
      rw [← scaleHomeomorph_image_witness s hs r] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      rwa [Homeomorph.symm_apply_apply])
  injOn x hx y hy e := by
    rw [← scaleHomeomorph_image_witness s hs r] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    simp only [Homeomorph.symm_apply_apply] at e
    rw [G.injOn hx hy e]
  physical z hz := by
    rw [← scaleHomeomorph_image_witness s hs r] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    change S (t.map (G.map ((scaleHomeomorph b s hs a).symm (scaleHomeomorph b s hs a x)))) = _
    rw [Homeomorph.symm_apply_apply, G.physical x hx, Point.similarity_completedMap, hS]
  labels i := by
    rw [← scaleHomeomorph_image_occurrence c s hs L p (ends i), image_image]
    simp only [Homeomorph.symm_apply_apply]
    exact G.labels i

include hS in
omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] in
/-- The pulled-back placement with the scaled width and radius named
separately. -/
def seedGeometryOfSimilarOfEq {a' r' : ℝ} (hae : a' = s*a) (hre : r' = s*r)
    {t' : Source (moveSystem H S) Q}
    (G : SeedGeometry (Point.similarity c s hs L p) a' r' ends t' rings) :
    SeedGeometry p a r ends (pullSource t') rings := by
  subst hae
  subst hre
  exact seedGeometryOfSimilar c s hs L S hS p G

end ExtendibilityPaper.SectionNine.HairpinPhysicalScale

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.seedGeometryOfSimilar,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.seedGeometryToSimilar,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.seedGeometryOfSimilarOfEq] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
