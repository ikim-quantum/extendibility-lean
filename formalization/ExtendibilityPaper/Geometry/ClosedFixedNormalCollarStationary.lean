import ExtendibilityPaper.Geometry.ClosedFixedNormalCollar
import ExtendibilityPaper.Geometry.WorkingCollarStationary

/-! Physical lifts fixing the boundary preserve the genuine closed inward
collar, including its derived endpoint at the full tame radius. -/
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

/-- Equality continues over the whole closed interval; no strict upper bound
on the collar depth, nor global physical injectivity, is required. -/
theorem completed_lift_stationary_closed_collar (p q : Point b R)
    (a c : ℝ) (ha : 0 ≤ a) (haR : a < R)
    (E : Completion b c → Completion b a) (hE : Continuous E)
    (hphysical : ∀ x, p.completedMap a (E x) = q.completedMap c x)
    {K : Set N} (cp : ClosedFixedNormalCollar p K) (cq : ClosedFixedNormalCollar q K)
    (n : K)
    (hboundary : E (original b c (b.inclusion n.val)) = original b a (b.inclusion n.val))
    (hmap : q.f.map (b.inclusion n.val) = p.f.map (b.inclusion n.val))
    (hnormal : q.normal.map n.val = p.normal.map n.val)
    (t : Icc (0 : ℝ) R) :
    E (original b c (cq.map (n,t))) = original b a (cp.map (n,t)) := by
  let : PreconnectedSpace (Icc (0 : ℝ) R) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let zero : Icc (0 : ℝ) R := ⟨0,le_rfl,p.positive.le⟩
  have heq :
      (fun t : Icc (0 : ℝ) R => E (original b c (cq.map (n,t)))) =
      (fun t : Icc (0 : ℝ) R => original b a (cp.map (n,t))) := by
    refine (T2Space.isSeparatedMap (p.completedMap a)).eq_of_comp_eq
      (p.completedMap_isLocallyInjective a ha haR) ?_ ?_ ?_ zero ?_
    · exact hE.comp ((continuous_original b c).comp
        (cq.continuous_map.comp (continuous_const.prodMk continuous_id)))
    · exact (continuous_original b a).comp
        (cp.continuous_map.comp (continuous_const.prodMk continuous_id))
    · funext t
      simp only [Function.comp_apply,hphysical,q.completedMap_original,p.completedMap_original]
      rw [cq.normal_formula,cp.normal_formula,hmap,hnormal]
    · simpa only [zero,cq.boundary_eq,cp.boundary_eq] using hboundary
  exact congrFun heq t

/-- In particular, the entire closed reference region is carried exactly,
not merely pointwise on its open-depth part. -/
theorem completed_lift_image_closed_collar (p q : Point b R)
    (a c : ℝ) (ha : 0 ≤ a) (haR : a < R)
    (E : Completion b c → Completion b a) (hE : Continuous E)
    (hphysical : ∀ x, p.completedMap a (E x) = q.completedMap c x)
    {K : Set N} (cp : ClosedFixedNormalCollar p K) (cq : ClosedFixedNormalCollar q K)
    (hboundary : ∀ n : K, E (original b c (b.inclusion n.val)) = original b a (b.inclusion n.val))
    (hmap : ∀ n : K, q.f.map (b.inclusion n.val) = p.f.map (b.inclusion n.val))
    (hnormal : ∀ n : K, q.normal.map n.val = p.normal.map n.val) :
    E '' (original b c '' cq.region) = original b a '' cp.region := by
  have heq : E ∘ original b c ∘ cq.map = original b a ∘ cp.map := by
    funext z
    exact p.completed_lift_stationary_closed_collar q a c ha haR E hE hphysical
      cp cq z.1 (hboundary z.1) (hmap z.1) (hnormal z.1) z.2
  change E '' (original b c '' range cq.map) = original b a '' range cp.map
  simp only [← range_comp]
  exact congrArg range heq

/-- One open parameter neighborhood fixes all closed collar depths
simultaneously. The collar maps themselves need no choice-dependent
continuity in the parameter. -/
theorem exists_open_stationary_closed_collar (p : Point b R)
    (a c : ℝ) (ha : 0 ≤ a) (hca : c ≤ a) (haR : a < R)
    (W : Set (Point b R)) (hW : IsOpen W) (hpW : p ∈ W)
    (E : W × Completion b c → Completion b a) (hE : Continuous E)
    (hphysical : ∀ q x, p.completedMap a (E (q,x)) = q.val.completedMap c x)
    (hbase : ∀ x, E (⟨p,hpW⟩,x) = inclusion hca x) :
    ∃ V : Set (Point b R), IsOpen V ∧ p ∈ V ∧ ∃ hVW : V ⊆ W,
      ∀ q : V, ∀ K : Set N,
        ∀ cp : ClosedFixedNormalCollar p K, ∀ cq : ClosedFixedNormalCollar q.val K,
        ∀ n : K,
          q.val.f.map (b.inclusion n.val) = p.f.map (b.inclusion n.val) →
          q.val.normal.map n.val = p.normal.map n.val →
          ∀ t : Icc (0 : ℝ) R,
            E (⟨q.val,hVW q.property⟩,original b c (cq.map (n,t))) =
              original b a (cp.map (n,t)) := by
  obtain ⟨V,hV,hp,hVW,hboundary⟩ :=
    p.exists_open_stationary_boundary a c ha hca haR W hW hpW E hE hphysical hbase
  refine ⟨V,hV,hp,hVW,?_⟩
  intro q K cp cq n hmap hnormal t
  exact p.completed_lift_stationary_closed_collar q.val a c ha haR
    (fun x => E (⟨q.val,hVW q.property⟩,x))
    (hE.comp (show Continuous (fun x : Completion b c =>
      ((⟨q.val,hVW q.property⟩ : W),x)) from continuous_const.prodMk continuous_id))
    (hphysical ⟨q.val,hVW q.property⟩) cp cq n (hboundary q n.val hmap) hmap hnormal t

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.completed_lift_stationary_closed_collar,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_stationary_closed_collar,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.completed_lift_image_closed_collar] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
