import ExtendibilityPaper.Geometry.WorkingCollarStationarySupport
import ExtendibilityPaper.Geometry.WorkingCollarNearbyCompletion

/-! A chosen nearby lift fixes stationary compact subsets of the original
source. The uniform neighborhood is constructed before imposing pointwise
stationarity, so the result applies to any stationary parameter subfamily. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
open WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

theorem exists_open_completed_lift_stationary (p : Point b R)
    (a c : ℝ) (ha : 0 ≤ a) (hca : c ≤ a) (haR : a < R)
    (W : Set (Point b R)) (hW : IsOpen W) (hpW : p ∈ W)
    (E : W × Completion b c → Completion b a) (hE : Continuous E)
    (hphysical : ∀ q x, p.completedMap a (E (q,x)) = q.val.completedMap c x)
    (hbase : ∀ x, E (⟨p,hpW⟩,x) = inclusion hca x)
    (K : Set M) (hK : IsCompact K) :
    ∃ V : Set (Point b R), IsOpen V ∧ p ∈ V ∧ ∃ hVW : V ⊆ W,
      ∀ q : V, ∀ m ∈ K, q.val.f.map m = p.f.map m →
        E (⟨q.val,hVW q.property⟩,original b c m) = original b a m := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g : W → K → Completion b a := fun q m => E (q,original b c m.val)
  let h : W → K → Completion b a := fun _ m => original b a m.val
  have hg : Continuous (fun qm : W × K => g qm.1 qm.2) :=
    hE.comp (continuous_fst.prodMk
      ((continuous_original b c).comp (continuous_subtype_val.comp continuous_snd)))
  have hh : Continuous (fun qm : W × K => h qm.1 qm.2) :=
    (continuous_original b a).comp (continuous_subtype_val.comp continuous_snd)
  let pW : W := ⟨p,hpW⟩
  have hevent := eventually_eq_of_compact_lifts_of_comp_eq (p.completedMap a)
    (p.completedMap_isLocallyInjective a ha haR) g h hg hh pW
    (fun m => by
      change E (⟨p,hpW⟩,original b c m.val) = original b a m.val
      rw [hbase,inclusion_original])
  obtain ⟨B,hBsub,hBo,hpB⟩ := mem_nhds_iff.mp hevent
  let V : Set (Point b R) := Subtype.val '' B
  have hVW : V ⊆ W := by rintro q ⟨qW,_,rfl⟩; exact qW.property
  refine ⟨V,hW.isOpenEmbedding_subtypeVal.isOpenMap _ hBo,⟨pW,hpB,rfl⟩,hVW,?_⟩
  intro q m hm hstationary
  obtain ⟨qW,hqW,hqeq⟩ := q.property
  have heq : qW = (⟨q.val,hVW q.property⟩ : W) := Subtype.ext hqeq
  subst qW
  apply hBsub hqW ⟨m,hm⟩
  change p.completedMap a (E (⟨q.val,hVW q.property⟩,original b c m)) =
    p.completedMap a (original b a m)
  rw [hphysical,q.val.completedMap_original,p.completedMap_original]
  exact hstationary

/-- One neighborhood fixes every stationary boundary point. The choice of
this neighborhood is independent of later inward depths or protected sets. -/
theorem exists_open_stationary_boundary (p : Point b R)
    (a c : ℝ) (ha : 0 ≤ a) (hca : c ≤ a) (haR : a < R)
    (W : Set (Point b R)) (hW : IsOpen W) (hpW : p ∈ W)
    (E : W × Completion b c → Completion b a) (hE : Continuous E)
    (hphysical : ∀ q x, p.completedMap a (E (q,x)) = q.val.completedMap c x)
    (hbase : ∀ x, E (⟨p,hpW⟩,x) = inclusion hca x) :
    ∃ V : Set (Point b R), IsOpen V ∧ p ∈ V ∧ ∃ hVW : V ⊆ W,
      ∀ (q : V) (n : N), q.val.f.map (b.inclusion n) = p.f.map (b.inclusion n) →
        E (⟨q.val,hVW q.property⟩,original b c (b.inclusion n)) =
          original b a (b.inclusion n) := by
  let : CompactSpace N := b.compactSpace
  obtain ⟨V,hV,hpV,hVW,hfixed⟩ := p.exists_open_completed_lift_stationary
    a c ha hca haR W hW hpW E hE hphysical hbase (range b.inclusion)
    (isCompact_range b.inclusion.contMDiff.continuous)
  exact ⟨V,hV,hpV,hVW,fun q n h => hfixed q _ ⟨n,rfl⟩ h⟩

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_completed_lift_stationary,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_stationary_boundary] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in stationarity of the chosen nearby lift"
