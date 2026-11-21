import ExtendibilityPaper.SectionNine.ReversePhysicalGlobalSector
import ExtendibilityPaper.SectionNine.BridgeFrameReadoutChannels

/-! A bounded physical window for a prescribed compact bridge deformation at
the original data radius, carrying the restriction of its global reference. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar MicroRecipe
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ}

theorem finite_reference_window (p : C(unitInterval,Point b R)) {a : ℝ} (ha : 0≤a)
    (H : AmbientSpinSystem (Ambient d)) (σ : GlobalState H.siteBasis)
    (tests : Set (Configuration (Ambient d)))
    (admit : ∀ q∈tests, ∀ hb : Bornology.IsBounded q.support,
      (q.ambientConfiguration H hb).GlobalReferenceExtendible H.siteBasis σ) :
    ∃ (U : Set (Ambient d)) (hU : Bornology.IsBounded U), (∀ t, (p t).HasDataBuffer U a) ∧
      FiniteSource.IsExtendible hU (σ.state (H.regionSites U hU)) tests := by
  let f (z : unitInterval × Completion b a) := (p z.1).completedMap a z.2
  have hf : Continuous f := (Point.continuous_completedMap_joint ha).comp
    ((p.continuous.comp continuous_fst).prodMk continuous_snd)
  let U := cthickening R (range f)
  have hU : Bornology.IsBounded U := (isCompact_range hf).isBounded.cthickening
  refine ⟨U,hU,fun t x y hy => ?_,ReversePhysical.finiteLocal_of_global σ hU tests admit⟩
  exact mem_cthickening_of_dist_le y (f (t,x)) _ _ (mem_range_self _) (le_of_lt hy)

end ExtendibilityPaper.SectionNine.GeometricCollar
