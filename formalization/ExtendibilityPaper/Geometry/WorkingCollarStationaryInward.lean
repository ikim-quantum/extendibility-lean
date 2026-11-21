import ExtendibilityPaper.Geometry.WorkingCollarStationary
import ExtendibilityPaper.Geometry.WorkingCollarTransportedInward

/-!
# Stationarity along the entire inward collar

Once a physical lift fixes a boundary source point, equality of the boundary
position and normal forces it to identify the two inward normal segments.
Uniqueness along a connected interval requires no further parameter shrink;
the boundary neighborhood therefore works for every depth below the collar
radius simultaneously.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
open WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- Deterministic continuation of boundary stationarity along any inward
normal segment. The lift itself is unchanged and no closeness condition is
imposed on the depth. -/
theorem completed_lift_stationary_inward (p q : Point b R)
    (a c : ℝ) (ha : 0 ≤ a) (haR : a < R)
    (E : Completion b c → Completion b a) (hE : Continuous E)
    (hphysical : ∀ x, p.completedMap a (E x) = q.completedMap c x)
    (n : N)
    (hboundary : E (original b c (b.inclusion n)) = original b a (b.inclusion n))
    (hmap : q.f.map (b.inclusion n) = p.f.map (b.inclusion n))
    (hnormal : q.normal.map n = p.normal.map n)
    {T : ℝ} (hT : 0 ≤ T) (hTR : T < R) (t : Icc (0:ℝ) T) :
    E (original b c (q.inwardStrip T (n,t))) =
      original b a (p.inwardStrip T (n,t)) := by
  let : PreconnectedSpace (Icc (0:ℝ) T) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let zero : Icc (0:ℝ) T := ⟨0,le_rfl,hT⟩
  have heq :
      (fun t : Icc (0:ℝ) T => E (original b c (q.inwardStrip T (n,t)))) =
      (fun t : Icc (0:ℝ) T => original b a (p.inwardStrip T (n,t))) := by
    refine (T2Space.isSeparatedMap (p.completedMap a)).eq_of_comp_eq
      (p.completedMap_isLocallyInjective a ha haR) ?_ ?_ ?_ zero ?_
    · exact hE.comp ((continuous_original b c).comp
        ((q.continuous_inwardStrip hTR).comp (continuous_const.prodMk continuous_id)))
    · exact (continuous_original b a).comp
        ((p.continuous_inwardStrip hTR).comp (continuous_const.prodMk continuous_id))
    · funext t
      simp only [Function.comp_apply,hphysical,q.completedMap_original,p.completedMap_original]
      rw [q.map_inwardStrip hTR,p.map_inwardStrip hTR]
      simp only [inwardPhysical,hmap,hnormal]
    · simpa only [zero,q.inwardStrip_zero hT,p.inwardStrip_zero hT] using hboundary
  exact congrFun heq t

/-- A single open parameter neighborhood gives stationarity on every inward
normal segment at every depth `T < R`, whenever its boundary position and
normal are stationary. This is the same neighborhood used at the boundary. -/
theorem exists_open_stationary_inward (p : Point b R)
    (a c : ℝ) (ha : 0 ≤ a) (hca : c ≤ a) (haR : a < R)
    (W : Set (Point b R)) (hW : IsOpen W) (hpW : p ∈ W)
    (E : W × Completion b c → Completion b a) (hE : Continuous E)
    (hphysical : ∀ q x, p.completedMap a (E (q,x)) = q.val.completedMap c x)
    (hbase : ∀ x, E (⟨p,hpW⟩,x) = inclusion hca x) :
    ∃ V : Set (Point b R), IsOpen V ∧ p ∈ V ∧ ∃ hVW : V ⊆ W,
      ∀ q : V, ∀ n : N,
        q.val.f.map (b.inclusion n) = p.f.map (b.inclusion n) →
        q.val.normal.map n = p.normal.map n →
        ∀ T : ℝ, 0 ≤ T → T < R → ∀ t : Icc (0:ℝ) T,
          E (⟨q.val,hVW q.property⟩,original b c (q.val.inwardStrip T (n,t))) =
            original b a (p.inwardStrip T (n,t)) := by
  obtain ⟨V,hV,hp,hVW,hboundary⟩ :=
    p.exists_open_stationary_boundary a c ha hca haR W hW hpW E hE hphysical hbase
  refine ⟨V,hV,hp,hVW,?_⟩
  intro q n hmap hnormal T hT hTR t
  exact p.completed_lift_stationary_inward q.val a c ha haR
    (fun x => E (⟨q.val,hVW q.property⟩,x))
    (hE.comp (show Continuous (fun x : Completion b c =>
      ((⟨q.val,hVW q.property⟩ : W),x)) from continuous_const.prodMk continuous_id))
    (hphysical ⟨q.val,hVW q.property⟩) n (hboundary q n hmap) hmap hnormal hT hTR t

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.completed_lift_stationary_inward,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_stationary_inward] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
