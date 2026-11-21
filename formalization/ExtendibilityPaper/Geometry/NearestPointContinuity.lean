import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Maps.Proper.Basic
import Lean.Util.CollectAxioms

/-!
# Continuity of nearest points on a compact set with reach

Compactness supplies the actual nearest point. Uniqueness identifies its
graph with a closed distance equation, and the compact-target closed graph
theorem gives continuity. No global nonemptiness hypothesis is needed: a
point of the metric thickening itself supplies a point of the compact set.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [MetricSpace E] {S : Set E}

/-- A compact set has an actual nearest point at every point of its thickening. -/
theorem exists_nearest (hS : IsCompact S) (R : ℝ) (x : thickening R S) :
    ∃ y : S, dist x.val y.val = infDist x.val S := by
  obtain ⟨y,hy,_⟩ := mem_thickening_iff.mp x.property
  obtain ⟨z,hz,hd⟩ := hS.exists_infDist_eq_dist ⟨y,hy⟩ x.val
  exact ⟨⟨z,hz⟩,hd.symm⟩

/-- The canonical choice of a nearest point; this definition needs compactness
only, and does not assume a pre-existing continuous projection. -/
def map (hS : IsCompact S) (R : ℝ) : thickening R S → S :=
  fun x => (exists_nearest hS R x).choose

theorem map_dist (hS : IsCompact S) (R : ℝ) (x : thickening R S) :
    dist x.val (map hS R x).val = infDist x.val S :=
  (exists_nearest hS R x).choose_spec

/-- The defining metric projection property against every point of the set. -/
theorem map_dist_le (hS : IsCompact S) (R : ℝ) (x : thickening R S)
    (y : E) (hy : y ∈ S) :
    dist x.val (map hS R x).val ≤ dist x.val y := by
  rw [map_dist]
  exact infDist_le_dist_of_mem hy

/-- Unique nearest points vary continuously. The uniqueness assumption is
only metric reach, with no continuity or graph regularity premise. -/
theorem continuous_map (hS : IsCompact S) (R : ℝ)
    (hunique : ∀ x ∈ thickening R S, ∀ y ∈ S, ∀ z ∈ S,
      dist x y = infDist x S → dist x z = infDist x S → y = z) :
    Continuous (map hS R) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  apply continuous_of_isClosed_graph
  have hgraph : (map hS R).graph =
      {p : thickening R S × S | dist p.1.val p.2.val = infDist p.1.val S} := by
    ext p
    change map hS R p.1 = p.2 ↔ dist p.1.val p.2.val = infDist p.1.val S
    constructor
    · intro h
      simpa only [h] using map_dist hS R p.1
    · intro h
      apply Subtype.ext
      exact hunique p.1.val p.1.property _ (map hS R p.1).property _ p.2.property
        (map_dist hS R p.1) h
  rw [hgraph]
  exact isClosed_eq
    ((continuous_subtype_val.comp continuous_fst).dist
      (continuous_subtype_val.comp continuous_snd))
    ((continuous_infDist_pt S).comp (continuous_subtype_val.comp continuous_fst))

/-- Reach stated with an existence-and-uniqueness quantifier, matching the
nearest-point statements for closed hemispheres and equators. -/
theorem continuous_map_of_existsUnique (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ x ∈ thickening R S,
      ∃! y : E, y ∈ S ∧ dist x y = infDist x S) :
    Continuous (map hS R) := by
  apply continuous_map hS R
  intro x hx y hy z hz hyd hzd
  obtain ⟨w,_,huniq⟩ := hreach x hx
  exact (huniq y ⟨hy,hyd⟩).trans (huniq z ⟨hz,hzd⟩).symm

/-- The ambient-valued nearest-point map is continuous as well. -/
theorem continuous_coe_map_of_existsUnique (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ x ∈ thickening R S,
      ∃! y : E, y ∈ S ∧ dist x y = infDist x S) :
    Continuous (fun x : thickening R S => (map hS R x).val) :=
  continuous_subtype_val.comp (continuous_map_of_existsUnique hS R hreach)

/-- On the compact set itself the nearest-point map fixes the point,
including points on the boundary of the set. -/
theorem map_eq_self (hS : IsCompact S) {R : ℝ} (hR : 0 < R)
    (x : E) (hx : x ∈ S) :
    (map hS R ⟨x,mem_thickening_iff.mpr ⟨x,hx,by simpa using hR⟩⟩).val = x := by
  apply (dist_eq_zero.mp ?_).symm
  exact (map_dist hS R
    ⟨x,mem_thickening_iff.mpr ⟨x,hx,by simpa using hR⟩⟩).trans (infDist_zero_of_mem hx)

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.exists_nearest,
      ``ExtendibilityPaper.Geometry.NearestPoint.map,
      ``ExtendibilityPaper.Geometry.NearestPoint.map_dist,
      ``ExtendibilityPaper.Geometry.NearestPoint.map_dist_le,
      ``ExtendibilityPaper.Geometry.NearestPoint.continuous_map,
      ``ExtendibilityPaper.Geometry.NearestPoint.continuous_map_of_existsUnique,
      ``ExtendibilityPaper.Geometry.NearestPoint.continuous_coe_map_of_existsUnique,
      ``ExtendibilityPaper.Geometry.NearestPoint.map_eq_self] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
