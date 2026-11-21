import ExtendibilityPaper.Geometry.WorkingCollarStationary
import ExtendibilityPaper.Geometry.WorkingCollarAnchoredTransition
import ExtendibilityPaper.Geometry.SelectedWitness

/-! # Actual nearby lifts preserve selected exterior witnesses

Stationarity at the boundary continues along its exterior normal segments by
uniqueness of lifts. Injectivity then prevents other source points from
entering the fixed exterior. Together with the existing height estimate this
gives selected-witness containment for the unchanged anchored transitions.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N}

namespace WorkingCollar

/-- An injective map fixing the fixed exterior cannot map any other point
into it. The output height bound ensures the comparison point is in its domain. -/
theorem image_selectedWitness_subset_of_stationary_outer
    {a c w v : ℝ} (hca : c ≤ a) (hvc : v ≤ c)
    (E : Completion b c → Completion b a) (hinj : Function.Injective E)
    (K : Set N)
    (hfixed : ∀ n ∈ K, ∀ t : Icc (-c) 0,
      E (outer b c (n,t)) = inclusion hca (outer b c (n,t)))
    (hheight : ∀ x ∈ selectedWitnessRegion b c K w, -v < (E x).val.2) :
    E '' selectedWitnessRegion b c K w ⊆ selectedWitnessRegion b a K v := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,hz⟩ := cover_surjective b a (E x)
  cases z with
  | inl m =>
    rw [← hz]
    exact original_mem_selectedWitnessRegion b a K v m
  | inr z =>
    change outer b a z = E x at hz
    have ht : -v < z.2.val := by simpa only [← hz,outer_val] using hheight x hx
    by_cases htzero : z.2.val = 0
    · rw [← hz]
      exact (outer_mem_selectedWitnessRegion_iff b a K v z).mpr (Or.inl htzero)
    have hn : z.1 ∉ K := by
      intro hn
      let t : Icc (-c) 0 := ⟨z.2.val,(neg_le_neg hvc).trans ht.le,z.2.property.2⟩
      have he : E (outer b c (z.1,t)) = E x :=
        (hfixed z.1 hn t).trans hz
      have hxin := hinj he
      have hmem : outer b c (z.1,t) ∈ selectedWitnessRegion b c K w := hxin.symm ▸ hx
      rcases (outer_mem_selectedWitnessRegion_iff b c K w (z.1,t)).mp hmem with h | h
      · exact htzero h
      · exact h.1 hn
    rw [← hz]
    exact (outer_mem_selectedWitnessRegion_iff b a K v z).mpr (Or.inr ⟨hn,ht⟩)

variable {P : Type*} {r : ℝ}
variable (E : P → Completion b (4*r) → Completion b (8*r))
variable (hr : 0 < r)
variable (hcover : ∀ q, range (inclusion (b := b) (show 7*r/2 ≤ 8*r by linarith)) ⊆ range (E q))
variable (hheight : ∀ q x, |(E q x).val.2-x.val.2| < r/4)

/-- If both anchored charts fix a normal segment, their actual transition
fixes that segment in the original source coordinates. -/
theorem anchoredTransition_outer_of_stationary
    (hinj : ∀ q, Function.Injective (E q)) (q s : P) (n : N)
    (hq : ∀ t : Icc (-(4*r)) 0, E q (outer b (4*r) (n,t)) =
      inclusion (by linarith : 4*r≤8*r) (outer b (4*r) (n,t)))
    (hs : ∀ t : Icc (-(4*r)) 0, E s (outer b (4*r) (n,t)) =
      inclusion (by linarith : 4*r≤8*r) (outer b (4*r) (n,t)))
    (t : Icc (-(3*r)) 0) :
    anchoredTransition E hr hcover hheight q s (outer b (3*r) (n,t)) =
      inclusion (by linarith : 3*r≤4*r) (outer b (3*r) (n,t)) := by
  apply hinj q
  rw [anchoredTransition_right E]
  rw [inclusion_outer,hs,hq]

/-- The unchanged anchored transition sends the selected strict `2r` witness
into the selected strict `3r` host. No source collar stationarity is assumed. -/
theorem anchoredTransition_selectedWitness
    (hinj : ∀ q, Function.Injective (E q)) (q s : P) (K : Set N)
    (hq : ∀ n ∈ K, ∀ t : Icc (-(4*r)) 0, E q (outer b (4*r) (n,t)) =
      inclusion (by linarith : 4*r≤8*r) (outer b (4*r) (n,t)))
    (hs : ∀ n ∈ K, ∀ t : Icc (-(4*r)) 0, E s (outer b (4*r) (n,t)) =
      inclusion (by linarith : 4*r≤8*r) (outer b (4*r) (n,t))) :
    (inclusion (by linarith : 4*r≤8*r) ∘ anchoredTransition E hr hcover hheight q s) ''
      selectedWitnessRegion b (3*r) K (2*r) ⊆ selectedWitnessRegion b (8*r) K (3*r) := by
  apply image_selectedWitness_subset_of_stationary_outer (by linarith : 3*r≤8*r)
    le_rfl _ ((inclusion_injective (by linarith : 4*r≤8*r)).comp
      (anchoredTransition_injective E hr hcover hheight hinj q s)) K
  · intro n hn t
    change inclusion _ (anchoredTransition E hr hcover hheight q s (outer b (3*r) (n,t))) = _
    rw [anchoredTransition_outer_of_stationary E hr hcover hheight hinj q s n (hq n hn) (hs n hn),
      inclusion_trans]
  · intro x hx
    have hxheight := selectedWitnessRegion_subset_witnessRegion b (3*r) K (by linarith : 0<2*r) hx
    have hclose := (abs_lt.mp (anchoredTransition_height E hr hcover hheight q s x)).1
    change -(2*r)<x.val.2 at hxheight
    change -(3*r)<(anchoredTransition E hr hcover hheight q s x).val.2
    linarith

end WorkingCollar

namespace TameParameterSpace.Point
open WorkingCollar
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M] {R : ℝ}

/-- Boundary lift stationarity continues along the entire exterior segment
when the physical boundary map and normal are fixed. -/
theorem completed_lift_stationary_outer (p q : Point b R)
    (a c : ℝ) (hc : 0 ≤ c) (hca : c ≤ a) (haR : a < R)
    (E : Completion b c → Completion b a) (hE : Continuous E)
    (hphysical : ∀ x, p.completedMap a (E x) = q.completedMap c x)
    (n : N)
    (hboundary : E (original b c (b.inclusion n)) = original b a (b.inclusion n))
    (hmap : q.f.map (b.inclusion n) = p.f.map (b.inclusion n))
    (hnormal : q.normal.map n = p.normal.map n)
    (t : Icc (-c) 0) : E (outer b c (n,t)) = inclusion hca (outer b c (n,t)) := by
  let : PreconnectedSpace (Icc (-c) 0) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let zero : Icc (-c) 0 := ⟨0,neg_nonpos.mpr hc,le_rfl⟩
  have heq :
      (fun t : Icc (-c) 0 => E (outer b c (n,t))) =
      (fun t : Icc (-c) 0 => inclusion hca (outer b c (n,t))) := by
    refine (T2Space.isSeparatedMap (p.completedMap a)).eq_of_comp_eq
      (p.completedMap_isLocallyInjective a (hc.trans hca) haR) ?_ ?_ ?_ zero ?_
    · exact hE.comp ((continuous_outer b c).comp (continuous_const.prodMk continuous_id))
    · exact (WorkingCollar.continuous_inclusion hca).comp
        ((continuous_outer b c).comp (continuous_const.prodMk continuous_id))
    · funext t
      simp only [Function.comp_apply,hphysical,p.completedMap_inclusion]
      rw [q.completedMap_outer,p.completedMap_outer,hmap,hnormal]
    · exact hboundary
  exact congrFun heq t

/-- An actual open neighborhood makes the given lift stationary on every
fixed exterior normal segment. Only boundary values and normals are tested. -/
theorem exists_open_stationary_outer (p : Point b R)
    (a c : ℝ) (hc : 0 ≤ c) (hca : c ≤ a) (haR : a < R)
    (W : Set (Point b R)) (hW : IsOpen W) (hpW : p ∈ W)
    (E : W × Completion b c → Completion b a) (hE : Continuous E)
    (hphysical : ∀ q x, p.completedMap a (E (q,x)) = q.val.completedMap c x)
    (hbase : ∀ x, E (⟨p,hpW⟩,x) = inclusion hca x) :
    ∃ V : Set (Point b R), IsOpen V ∧ p ∈ V ∧ ∃ hVW : V ⊆ W,
      ∀ q : V, ∀ n : N,
        q.val.f.map (b.inclusion n) = p.f.map (b.inclusion n) →
        q.val.normal.map n = p.normal.map n →
        ∀ t : Icc (-c) 0, E (⟨q.val,hVW q.property⟩,outer b c (n,t)) =
          inclusion hca (outer b c (n,t)) := by
  obtain ⟨V,hV,hpV,hVW,hboundary⟩ := p.exists_open_stationary_boundary
    a c (hc.trans hca) hca haR W hW hpW E hE hphysical hbase
  refine ⟨V,hV,hpV,hVW,?_⟩
  intro q n hmap hnormal t
  exact p.completed_lift_stationary_outer q.val a c hc hca haR
    (fun x => E (⟨q.val,hVW q.property⟩,x))
    (hE.comp (continuous_const.prodMk continuous_id))
    (hphysical ⟨q.val,hVW q.property⟩) n (hboundary q n hmap) hmap hnormal t

/-- Restricting an existing common anchor to an actual open neighborhood
proves selected-witness containment for every stationary pair. The transition
and hence its physical readout channel remain exactly the original ones. -/
theorem exists_open_anchored_selectedWitness (p : Point b R)
    {r : ℝ} (hr : 0<r) (hw : 8*r<R)
    (W : Set (Point b R)) (hW : IsOpen W) (hpW : p∈W)
    (E : W → Completion b (4*r) → Completion b (8*r))
    (hE : Continuous (fun qx : W × Completion b (4*r) => E qx.1 qx.2))
    (hinj : ∀ q, Function.Injective (E q))
    (hphysical : ∀ q x, p.completedMap (8*r) (E q x) = q.val.completedMap (4*r) x)
    (hbase : ∀ x, E ⟨p,hpW⟩ x = inclusion (by linarith : 4*r≤8*r) x)
    (hcover : ∀ q, range (inclusion (b:=b) (show 7*r/2≤8*r by linarith)) ⊆ range (E q))
    (hheight : ∀ q x, |(E q x).val.2-x.val.2|<r/4) :
    ∃ V : Set (Point b R), IsOpen V ∧ p∈V ∧ ∃ hVW : V⊆W,
      ∀ q s : V, ∀ K : Set N,
        (∀ n∈K, q.val.f.map (b.inclusion n)=p.f.map (b.inclusion n) ∧
          q.val.normal.map n=p.normal.map n) →
        (∀ n∈K, s.val.f.map (b.inclusion n)=p.f.map (b.inclusion n) ∧
          s.val.normal.map n=p.normal.map n) →
        (WorkingCollar.inclusion (by linarith : 4*r≤8*r) ∘
          anchoredTransition E hr hcover hheight ⟨q.val,hVW q.property⟩ ⟨s.val,hVW s.property⟩) ''
          selectedWitnessRegion b (3*r) K (2*r) ⊆ selectedWitnessRegion b (8*r) K (3*r) := by
  obtain ⟨V,hV,hpV,hVW,hfixed⟩ := p.exists_open_stationary_outer (8*r) (4*r)
    (by linarith) (by linarith) hw W hW hpW
    (fun qx => E qx.1 qx.2) hE hphysical hbase
  refine ⟨V,hV,hpV,hVW,?_⟩
  intro q s K hq hs
  apply anchoredTransition_selectedWitness E hr hcover hheight hinj
    ⟨q.val,hVW q.property⟩ ⟨s.val,hVW s.property⟩ K
  · intro n hn t
    exact hfixed q n (hq n hn).1 (hq n hn).2 t
  · intro n hn t
    exact hfixed s n (hs n hn).1 (hs n hn).2 t

end TameParameterSpace.Point
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.WorkingCollar.image_selectedWitness_subset_of_stationary_outer,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchoredTransition_outer_of_stationary,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchoredTransition_selectedWitness,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.completed_lift_stationary_outer,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_stationary_outer,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_anchored_selectedWitness] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
