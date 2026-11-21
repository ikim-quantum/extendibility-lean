import ExtendibilityPaper.SectionNine.BridgeGlobalSectorRingPlacement
import ExtendibilityPaper.Geometry.WorkingCollarSmallEmbeddedCompletion

/-! # Extending a material placement across the exterior witness collar

The map into material distinguishes physical sheets even when their images
coincide. A compact embedded material placement extends injectively to a
positive exterior width when each placed point has a section over a ball
of fixed positive radius. The width is chosen on the normalized model. -/
noncomputable section
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GlobalSeed
open ExtendibilityPaper.Geometry WorkingCollar TameParameterSpace
open HairpinSeedGeometry.Shoulder
variable {d : ℕ} {X N : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (d+2)) X]
  [TopologicalSpace N] [ChartedSpace (Ambient ((d+2)-1)) N]
  [IsManifold (𝓡∂ (d+2)) ∞ X] [IsManifold (𝓡 ((d+2)-1)) ∞ N] [CompactSpace X] [T2Space X]
  {b : SmoothBoundary (d+2) X N} {R : ℝ} (p : Point b R)
  {Q : Type*} [TopologicalSpace Q] [T2Space Q]
  (π : Q → Ambient (d+2)) (cπ : Continuous π) (lπ : IsLocallyInjective π)

include cπ lπ in
/-- Each narrower closed completion embeds in the material with the exact
physical positions and with the original placement on its depth-zero set. -/
theorem exists_small_material_completion
    (place : X → Q) (cp : Continuous place) (inj : Injective place)
    (physical : ∀ x, π (place x)=p.f.map x) {η : ℝ} (hη : 0<η)
    (buffer : ∀ x, ∃ σ : C(closedBall (p.f.map x) η,Q),
      (∀ y, π (σ y)=y.val) ∧ σ ⟨p.f.map x,mem_closedBall_self hη.le⟩=place x) :
    ∃ ε : ℝ, 0<ε ∧ ε<R ∧ ∀ w : ℝ, 0≤w → w≤ε →
      ∃ f : Completion b w → Q, IsClosedEmbedding f ∧
        (∀ z, π (f z)=p.completedMap w z) ∧ ∀ x, f (original b w x)=place x := by
  let a := min R η / 2
  have ha : 0<a := half_pos (lt_min p.positive hη)
  have haR : a<R := (half_lt_self (lt_min p.positive hη)).trans_le (min_le_left _ _)
  have haη : a<η := (half_lt_self (lt_min p.positive hη)).trans_le (min_le_right _ _)
  let height (z : Completion b a) := -z.val.2
  have hh : Continuous height := (continuous_snd.comp continuous_subtype_val).neg
  have depth (z : Completion b a) : height z ∈ Icc 0 a := by
    rcases z.property with h | h
    · simpa [height,h] using ha.le
    · exact ⟨neg_nonneg.mpr h.2.2,neg_le.mp h.2.1⟩
  let base (z : Completion b a) := z.val.1
  have cb : Continuous base := continuous_fst.comp continuous_subtype_val
  have near (z : Completion b a) : dist (p.completedMap a z) (p.f.map (base z)) < η := by
    rw [completedMap_dist_base]
    exact (depth z).2.trans_lt haη
  choose σ section_eq center using buffer
  let f (z : Completion b a) := σ (base z) ⟨p.completedMap a z,mem_closedBall.mpr (near z).le⟩
  have smoothBase : Continuous f := continuous_assembled_section π cπ lπ (p.completedMap a)
    (p.continuous_completedMap a) (place ∘ base) (cp.comp cb) (p.f.map ∘ base)
    (fun z => physical _) near (fun z => σ (base z)) (fun _ => section_eq _) (fun _ _ => center _)
  have phys (z : Completion b a) : π (f z)=p.completedMap a z := section_eq _ _
  have atBase (x : X) : f (original b a x)=place x := by
    refine (congrArg (σ x) (Subtype.ext (p.completedMap_original a x))).trans (center x)
  have localInj : IsLocallyInjective f := by
    intro z
    obtain ⟨U,op,hz,hi⟩ := p.completedMap_isLocallyInjective a ha.le haR z
    exact ⟨U,op,hz,fun x hx y hy eq => hi hx hy ((phys x).symm.trans ((congrArg π eq).trans (phys y)))⟩
  have zero : InjOn f {z | height z=0} := by
    intro x hx y hy same
    have x0 : x.val.2=0 := neg_eq_zero.mp hx
    have y0 : y.val.2=0 := neg_eq_zero.mp hy
    have xb : x=original b a x.val.1 := Subtype.ext (Prod.ext rfl x0)
    have yb : y=original b a y.val.1 := Subtype.ext (Prod.ext rfl y0)
    have eq := (atBase x.val.1).symm.trans ((congrArg f xb.symm).trans
      (same.trans ((congrArg f yb).trans (atBase y.val.1))))
    exact Subtype.ext (Prod.ext (inj eq) (x0.trans y0.symm))
  obtain ⟨δ,hδ,embed⟩ := exists_injective_small_sublevel smoothBase localInj height hh
    (fun z => (depth z).1) zero
  refine ⟨min δ a,lt_min hδ ha,(min_le_right _ _).trans_lt haR,?_⟩
  intro w hw hwε
  have hwa := hwε.trans (min_le_right δ a)
  have image (z : Completion b w) : height (inclusion hwa z) ≤ δ := by
    have hz : -z.val.2≤w := by
      rcases z.property with h | h
      · simpa [h] using hw
      · linarith [h.2.1]
    exact hz.trans (hwε.trans (min_le_left _ _))
  refine ⟨f ∘ inclusion hwa,(smoothBase.comp (continuous_inclusion hwa)).isClosedEmbedding ?_,
    fun z => (phys _).trans (p.completedMap_inclusion hwa z),fun x => atBase x⟩
  exact fun x y eq => inclusion_injective hwa (embed (image x) (image y) eq)

end ExtendibilityPaper.SectionNine.GlobalSeed
#print axioms ExtendibilityPaper.SectionNine.GlobalSeed.exists_small_material_completion
