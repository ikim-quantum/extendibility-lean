import ExtendibilityPaper.Geometry.NormalGraphAmbientHomeomorph
import ExtendibilityPaper.Geometry.SmoothDistanceLevelHomeomorph
import ExtendibilityPaper.Geometry.SmoothDistanceSublevel

/-!
# Ambient equivalence of the original and smoothed distance neighborhoods

The actual smoothed-level height determines the ambient normal graph motion.
The proven order of smoothed distance on short original normal rays, together
with the global approximation bound, identifies both sides of the entire
level. Consequently the ambient map carries the literal closed and open
metric neighborhoods onto the actual smoothed closed and strict sublevels.
-/

noncomputable section
open Set Metric MeasureTheory Topology

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)] {S : Set E}
variable (hS : IsCompact S) (R : ℝ)
  (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
  {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
  (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)

/-- The actual ambient motion induced by the uniquely proved smoothed-level
height. No ambient extension or region equivalence is assumed. -/
def smoothDistanceAmbientHomeomorph : E ≃ₜ E :=
  NormalGraph.ambientHomeomorph hS R hreach hw (by linarith) hρ hρw
    (fun x => (smoothDistanceNormalHeight hS R hreach hw (by linarith) ρ hρ hρw x).val)
    (continuous_subtype_val.comp
      (continuous_smoothDistanceNormalHeight hS R hreach hw (by linarith) ρ hρ hρw))
    (abs_smoothDistanceNormalHeight_le hS R hreach hw (by linarith) ρ hρ hρw)

/-- The sign of the actual smoothed sublevel along each entire original
normal segment is determined by its unique graph height. -/
theorem smoothDistance_compare_normalHeight (x : {x : E // infDist x S = w})
    (t : ℝ) (ht : t ∈ Ioo (-w) (R-w)) :
    let u := (smoothDistanceNormalHeight hS R hreach hw (by linarith) ρ hρ hρw x).val
    (smoothDistance S ρ hρ (x.val+t • NearestPoint.levelNormal hS R w x.val) ≤ w ↔ t ≤ u) ∧
    (smoothDistance S ρ hρ (x.val+t • NearestPoint.levelNormal hS R w x.val) < w ↔ t < u) := by
  let u := smoothDistanceNormalHeight hS R hreach hw (by linarith) ρ hρ hρw x
  have hu := abs_smoothDistanceNormalHeight_le hS R hreach hw (by linarith) ρ hρ hρw x
  have hub := abs_le.mp hu
  have hd := (NearestPoint.level_offset_spec hS R hreach hw (by linarith) x.property ht).1
  have he := abs_le.mp (smoothDistance_error_le S ρ hρ
    (x.val+t • NearestPoint.levelNormal hS R w x.val))
  rw [hd] at he
  by_cases hlo : t < -(2*ρ)
  · constructor <;> constructor <;> intro <;> linarith
  by_cases hhi : 2*ρ < t
  · constructor <;> constructor <;> intro <;> linarith
  have hti : t ∈ Icc (-(2*ρ)) (2*ρ) := ⟨le_of_not_gt hlo,le_of_not_gt hhi⟩
  have hm := strictMonoOn_smoothDistance_normal hS R hreach hw (by linarith) ρ hρ hρw x.property
  have hle := hm.le_iff_le hti u.property
  have hlt := hm.lt_iff_lt hti u.property
  have huspec := smoothDistanceNormalHeight_spec hS R hreach hw (by linarith) ρ hρ hρw x
  rw [huspec] at hle hlt
  exact ⟨hle,hlt⟩

/-- Exact normal-coordinate formula for the ambient map. -/
theorem smoothDistanceAmbientHomeomorph_apply_offset (x : {x : E // infDist x S = w})
    (t : ℝ) (ht : t ∈ Ioo (-w) (R-w)) :
    smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw
      (x.val+t • NearestPoint.levelNormal hS R w x.val) =
    x.val+NormalGraphReparametrization.reparametrize (w/2)
      (smoothDistanceNormalHeight hS R hreach hw (by linarith) ρ hρ hρw x).val t •
        NearestPoint.levelNormal hS R w x.val :=
  NormalGraph.ambientHomeomorph_apply_offset hS R hreach hw (by linarith) hρ hρw _ _ _ x t ht

theorem smoothDistanceAmbientHomeomorph_apply_level (x : {x : E // infDist x S = w}) :
    smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw x.val =
      (smoothDistanceLevelHomeomorph hS R hreach hw (by linarith) ρ hρ hρw x).val :=
  NormalGraph.ambientHomeomorph_apply_level hS R hreach hw (by linarith) hρ hρw _ _ _ x

theorem smoothDistanceAmbientHomeomorph_eq_self {z : E} (hz : w/2 ≤ |infDist z S-w|) :
    smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw z = z :=
  NormalGraph.ambientHomeomorph_eq_self hS R hreach hw (by linarith) hρ hρw _ _ _ hz

theorem smoothDistanceAmbientHomeomorph_dist_le (z : E) :
    dist (smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw z) z ≤ ρ :=
  NormalGraph.ambientHomeomorph_dist_le hS R hreach hw (by linarith) hρ hρw _ _ _ z

theorem smoothDistanceAmbientHomeomorph_image_level :
    smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw '' {x : E | infDist x S = w} =
      {z : E | smoothDistance S ρ hρ z = w} := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [smoothDistanceAmbientHomeomorph_apply_level hS R hreach hw hwR ρ hρ hρw ⟨x,hx⟩]
    exact (smoothDistanceLevelHomeomorph hS R hreach hw (by linarith) ρ hρ hρw ⟨x,hx⟩).property
  · intro hz
    let e := smoothDistanceLevelHomeomorph hS R hreach hw (by linarith) ρ hρ hρw
    refine ⟨(e.symm ⟨z,hz⟩).val,(e.symm ⟨z,hz⟩).property,?_⟩
    rw [smoothDistanceAmbientHomeomorph_apply_level hS R hreach hw hwR ρ hρ hρw]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)

/-- Both sides of the entire level are preserved by the actual ambient
motion, including the equality case needed for closed boundary points. -/
theorem smoothDistanceAmbientHomeomorph_sublevel_iff (z : E) :
    (smoothDistance S ρ hρ (smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw z) ≤ w ↔
      infDist z S ≤ w) ∧
    (smoothDistance S ρ hρ (smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw z) < w ↔
      infDist z S < w) := by
  by_cases hband : w/2 ≤ |infDist z S-w|
  · rw [smoothDistanceAmbientHomeomorph_eq_self hS R hreach hw hwR ρ hρ hρw hband]
    have he := abs_le.mp (smoothDistance_error_le S ρ hρ z)
    by_cases hlo : infDist z S ≤ w
    · rw [abs_of_nonpos (sub_nonpos.mpr hlo)] at hband
      constructor <;> constructor <;> intro <;> linarith
    · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hlo))] at hband
      constructor <;> constructor <;> intro <;> linarith
  have hz : z ∈ NormalGraph.positiveTube S R :=
    NormalGraph.closedGraphBand_subset_positiveTube hw (by linarith)
      (show z ∈ NormalGraph.closedGraphBand S w from (lt_of_not_ge hband).le)
  let e := NearestPoint.levelTubeHomeomorph hS R hreach hw (by linarith : w < R)
  let p := e.symm ⟨z,hz⟩
  let h : {x : E // infDist x S = w} → ℝ := fun x =>
    (smoothDistanceNormalHeight hS R hreach hw (by linarith) ρ hρ hρw x).val
  have hh : Continuous h := continuous_subtype_val.comp
    (continuous_smoothDistanceNormalHeight hS R hreach hw (by linarith) ρ hρ hρw)
  have hbound : ∀ x, |h x| < w/2 := by
    intro x
    have hh := abs_smoothDistanceNormalHeight_le hS R hreach hw (by linarith) ρ hρ hρw x
    change |h x| ≤ ρ at hh
    linarith
  let q := NormalGraph.fiberHomeomorph (by linarith : 0 < w/2)
    (by linarith : -w ≤ -(w/2)) (by linarith : w/2 ≤ R-w) h hh hbound p
  have hcompare := smoothDistance_compare_normalHeight hS R hreach hw hwR ρ hρ hρw
    p.1 q.2.val q.2.property
  change
    (smoothDistance S ρ hρ (p.1.val+
      NormalGraphReparametrization.reparametrize (w/2) (h p.1) p.2.val •
        NearestPoint.levelNormal hS R w p.1.val) ≤ w ↔
      NormalGraphReparametrization.reparametrize (w/2) (h p.1) p.2.val ≤ h p.1) ∧
    (smoothDistance S ρ hρ (p.1.val+
      NormalGraphReparametrization.reparametrize (w/2) (h p.1) p.2.val •
        NearestPoint.levelNormal hS R w p.1.val) < w ↔
      NormalGraphReparametrization.reparametrize (w/2) (h p.1) p.2.val < h p.1) at hcompare
  have he : p.1.val+p.2.val • NearestPoint.levelNormal hS R w p.1.val = z :=
    congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
  rw [← he,smoothDistanceAmbientHomeomorph_apply_offset hS R hreach hw hwR ρ hρ hρw
    p.1 p.2.val p.2.property,
    (NearestPoint.level_offset_spec hS R hreach hw (by linarith) p.1.property p.2.property).1]
  constructor
  · exact hcompare.1.trans ((NormalGraphReparametrization.reparametrize_le_height_iff
      (by linarith : 0 < w/2) (hbound p.1) p.2.val).trans (by constructor <;> intro <;> linarith))
  · exact hcompare.2.trans ((NormalGraphReparametrization.reparametrize_lt_height_iff
      (by linarith : 0 < w/2) (hbound p.1) p.2.val).trans (by constructor <;> intro <;> linarith))

/-- The actual closed metric neighborhood, including its boundary, maps
exactly onto the closed sublevel of the concrete smoothed distance. -/
theorem smoothDistanceAmbientHomeomorph_image_cthickening (hne : S.Nonempty) :
    smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw '' cthickening w S =
      smoothDistanceSublevel S w ρ hρ := by
  let H := smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw
  have hmem (x : E) : x ∈ cthickening w S ↔ infDist x S ≤ w := by
    rw [mem_cthickening_iff]
    exact ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hne) hw.le
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (smoothDistanceAmbientHomeomorph_sublevel_iff hS R hreach hw hwR ρ hρ hρw x).1.mpr
      ((hmem x).mp hx)
  · intro hz
    refine ⟨H.symm z,(hmem _).mpr ?_,H.apply_symm_apply z⟩
    apply (smoothDistanceAmbientHomeomorph_sublevel_iff hS R hreach hw hwR ρ hρ hρw (H.symm z)).1.mp
    change smoothDistance S ρ hρ (H (H.symm z)) ≤ w
    rw [H.apply_symm_apply]
    exact hz

/-- Open neighborhoods map onto the strict smoothed sublevel exactly. -/
theorem smoothDistanceAmbientHomeomorph_image_thickening (hne : S.Nonempty) :
    smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw '' thickening w S =
      {z : E | smoothDistance S ρ hρ z < w} := by
  let H := smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (smoothDistanceAmbientHomeomorph_sublevel_iff hS R hreach hw hwR ρ hρ hρw x).2.mpr
      ((mem_thickening_iff_infDist_lt hne).mp hx)
  · intro hz
    refine ⟨H.symm z,(mem_thickening_iff_infDist_lt hne).mpr ?_,H.apply_symm_apply z⟩
    apply (smoothDistanceAmbientHomeomorph_sublevel_iff hS R hreach hw hwR ρ hρ hρw (H.symm z)).2.mp
    change smoothDistance S ρ hρ (H (H.symm z)) < w
    rw [H.apply_symm_apply]
    exact hz

/-- The open image is also precisely the interior of the closed smoothed
region, by the independently proved regular-level frontier theorem. -/
theorem smoothDistanceAmbientHomeomorph_image_thickening_interior (hne : S.Nonempty) :
    smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw '' thickening w S =
      interior (smoothDistanceSublevel S w ρ hρ) := by
  rw [interior_smoothDistanceSublevel hS R hreach hw hwR ρ hρ hρw]
  exact smoothDistanceAmbientHomeomorph_image_thickening hS R hreach hw hwR ρ hρ hρw hne

/-- The literal closed regions are homeomorphic by restriction of the
constructed ambient homeomorphism. -/
def smoothDistanceClosedRegionHomeomorph (hne : S.Nonempty) :
    cthickening w S ≃ₜ smoothDistanceSublevel S w ρ hρ :=
  (smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw).subtype (fun x => by
    rw [mem_cthickening_iff]
    change infEDist x S ≤ ENNReal.ofReal w ↔
      smoothDistance S ρ hρ (smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw x) ≤ w
    exact (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hne) hw.le).trans
      (smoothDistanceAmbientHomeomorph_sublevel_iff hS R hreach hw hwR ρ hρ hρw x).1.symm)

@[simp] theorem smoothDistanceClosedRegionHomeomorph_apply (hne : S.Nonempty)
    (x : cthickening w S) :
    (smoothDistanceClosedRegionHomeomorph hS R hreach hw hwR ρ hρ hρw hne x).val =
      smoothDistanceAmbientHomeomorph hS R hreach hw hwR ρ hρ hρw x.val := rfl

open Lean Elab Command in
run_cmd do
  for decl in #[``smoothDistanceAmbientHomeomorph, ``smoothDistance_compare_normalHeight,
      ``smoothDistanceAmbientHomeomorph_apply_offset, ``smoothDistanceAmbientHomeomorph_apply_level,
      ``smoothDistanceAmbientHomeomorph_eq_self, ``smoothDistanceAmbientHomeomorph_dist_le,
      ``smoothDistanceAmbientHomeomorph_image_level, ``smoothDistanceAmbientHomeomorph_sublevel_iff,
      ``smoothDistanceAmbientHomeomorph_image_cthickening, ``smoothDistanceAmbientHomeomorph_image_thickening,
      ``smoothDistanceAmbientHomeomorph_image_thickening_interior,
      ``smoothDistanceClosedRegionHomeomorph, ``smoothDistanceClosedRegionHomeomorph_apply] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry
