import ExtendibilityPaper.Geometry.NormalOffsetCurvature
import ExtendibilityPaper.Geometry.NormalTubeNearestPoint

/-! Embedded parallel hypersurfaces and their remaining two-sided tube.
The offset is the actual formula on the original boundary source. Global
normal-tube injectivity, rather than curvature alone, supplies embeddedness.
The remaining tube radius and curvature radius are both `R - |t|`. -/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

theorem normalOffset_contMDiff (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (t : ℝ) :
    ContMDiff (𝓡 (d - 1)) (𝓡 d) ∞ (f.normalOffset normal t) :=
  f.boundaryMap.contMDiff.add
    ((contMDiff_const : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ, ℝ) ∞ (fun _ : N => t)).smul
      normal.map.contMDiff)

/-- Every parallel hypersurface inside the actual embedded tube is injective. -/
theorem normalOffset_injective (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) {R t : ℝ}
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R))
    (ht : |t| < R) : Function.Injective (f.normalOffset normal t) := by
  intro x y hxy
  have hpair : (x,t) = (y,t) := hTube ⟨mem_univ _,abs_lt.mp ht⟩
    ⟨mem_univ _,abs_lt.mp ht⟩ hxy
  exact congrArg Prod.fst hpair

/-- Compact parallel hypersurfaces are actual closed embeddings. -/
theorem normalOffset_isClosedEmbedding [CompactSpace N] (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) {R t : ℝ}
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R))
    (ht : |t| < R) : IsClosedEmbedding (f.normalOffset normal t) :=
  (f.normalOffset_contMDiff normal t).continuous.isClosedEmbedding
    (f.normalOffset_injective normal hTube ht)

/-- The original normal gives an embedded two-sided tube of radius
`R - |t|` around the actual parallel hypersurface. -/
theorem normalOffset_normalTube_injOn (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) {R : ℝ}
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R))
    (t : ℝ) :
    InjOn (fun p : N × ℝ => f.normalOffset normal t p.1 + p.2 • normal.map p.1)
      (univ ×ˢ Ioo (-(R-|t|)) (R-|t|)) := by
  rintro ⟨x,s⟩ hs ⟨y,u⟩ hu heq
  have hsR : |t+s| < R := (abs_add_le t s).trans_lt (by linarith [abs_lt.mpr hs.2])
  have huR : |t+u| < R := (abs_add_le t u).trans_lt (by linarith [abs_lt.mpr hu.2])
  have heq' : WorkingCollar.normalTube f normal (x,t+s) =
      WorkingCollar.normalTube f normal (y,t+u) := by
    simpa only [WorkingCollar.normalTube,normalOffset,add_smul,add_assoc] using heq
  have hpair := hTube ⟨mem_univ _,abs_lt.mp hsR⟩ ⟨mem_univ _,abs_lt.mp huR⟩ heq'
  have hxy : x = y := congrArg Prod.fst hpair
  have hsu : t+s = t+u := congrArg Prod.snd hpair
  exact Prod.ext hxy (add_left_cancel hsu)

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normalOffset_contMDiff,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normalOffset_injective,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normalOffset_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normalOffset_normalTube_injOn] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
