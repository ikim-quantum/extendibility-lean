import ExtendibilityPaper.Geometry.RoundSphereCoordinateLayers
import ExtendibilityPaper.Geometry.RoundSphereBudgets
import ExtendibilityPaper.Geometry.RoundSpherePointRecipe
import ExtendibilityPaper.Geometry.TameGrowthScheduleProvenance

/-!
# Canonical microscopic provenance of actual scheduled sphere sheets

The finite spherical tents supply the slopes, heights, strict interior gap,
and boundary equality. Every resulting physical gate is exactly the gate of
a configuration in the fixed Euclidean standard family, including ambient
dimension one. The macro-scale specialization obtains every numerical
hypothesis from the proved round schedule budgets.
-/

noncomputable section
open Set Metric
open scoped NNReal

namespace ExtendibilityPaper.Geometry.RoundSphere
open TameGrowth MicroRecipe

variable {d : ℕ} {S : ℝ} {I : Type*} [Fintype I] {m : ℕ}

/-- The actual shifted scheduled lower sheet in the tangent chart at a center. -/
def scheduledLower (hS : 0 < S) (center : I → Sphere d S) (color : I → Fin m)
    (a growth micro start : ℝ) (i : I)
    (v : normalHyperplane (unitNormal hS (center i))) : ℝ :=
  start + lowerSurface m growth micro
    (normalizedLayerWeight (tentFamily hS center (2*a)) color) (color i).val
    (capMap hS (center i) v)

/-- The corresponding actual shifted scheduled upper sheet. -/
def scheduledUpper (hS : 0 < S) (center : I → Sphere d S) (color : I → Fin m)
    (a growth micro start : ℝ) (i : I)
    (v : normalHyperplane (unitNormal hS (center i))) : ℝ :=
  start + upperSurface m growth micro
    (normalizedLayerWeight (tentFamily hS center (2*a)) color) (color i).val
    (capMap hS (center i) v)

omit [Fintype I] in
/-- Reparameterizing the actual recipe identifies it with the fixed standard
family without changing any physical set. The point case uses its endpoint gap. -/
theorem physicalGate_has_canonical_configuration [NeZero d]
    (hS : 0 < S) (y : Sphere d S) {s micro : ℝ}
    (hs : 0 < s) (hsR : s ≤ 7*S/40) (hmicro : 0 < micro) (hmicros : micro ≤ 3*s)
    (lower upper : normalHyperplane (unitNormal hS y) → ℝ)
    (hlower : LipschitzOnWith (1/48 : ℝ≥0) lower (closedBall 0 (7*S/40)))
    (hupper : LipschitzOnWith (1/48 : ℝ≥0) upper (closedBall 0 (7*S/40)))
    (hlheight : ∀ v ∈ closedBall 0 (7*S/40), |lower v| ≤ S/128)
    (huheight : ∀ v ∈ closedBall 0 (7*S/40), |upper v| ≤ S/128)
    (hboundary : ∀ v, dist v 0 = s → lower v = upper v)
    (hinterior : ∀ v, dist v 0 < s → lower v < upper v)
    (hgapEnclosed : upper 0 - lower 0 + micro ≤ 6*s) :
    ∃ cfg ∈ standardScheduledConfigurations d micro (6*s),
      cfg.toGate = physicalGraphGate (offsetCoordinateHomeomorph hS y)
        (closedBall 0 s) lower upper micro ∧
      ∃ c ∈ cfg.support, cfg.support ⊆ ball c (6*s) := by
  by_cases hd : d = 1
  · subst d
    let : Subsingleton (normalHyperplane (unitNormal hS y)) :=
      normalHyperplane_subsingleton _ (norm_unitNormal hS y)
    have hgap : 0 < upper 0-lower 0 := sub_pos.mpr (hinterior 0 (by simpa using hs))
    let recipe := pointRecipe hS y hs hsR hmicro lower upper hlheight huheight hgap hgapEnclosed
    let coordinates : Ambient 0 ≃ₗᵢ[ℝ] normalHyperplane (unitNormal hS y) :=
      (normalHyperplaneCoordinates _ (norm_unitNormal hS y)).symm
    let canonical := recipe.reparametrize coordinates
    have hmem : canonical.configuration ∈ standardScheduledConfigurations 1 micro (6*s) := by
      simp only [standardScheduledConfigurations]
      exact ⟨canonical, rfl⟩
    refine ⟨canonical.configuration, hmem, ?_, standardScheduledConfigurations_support_bounded hmem⟩
    simpa only [canonical, StandardPointNearIdentityRecipe.configuration_reparametrize] using
      pointRecipe_configuration_toGate hS y hs hsR hmicro lower upper hlheight huheight hgap hgapEnclosed
  · have hd₂ : 2 ≤ d := by have := NeZero.ne d; omega
    obtain ⟨equator, hequator⟩ := exists_unit_normalHyperplane hd₂ _ (norm_unitNormal hS y)
    let recipe := standardRecipe hS y hs hsR hmicro hmicros lower upper hlower hupper
      hlheight huheight hboundary hinterior equator hequator
    let canonical := recipe.reparametrize
      (normalHyperplaneCoordinates _ (norm_unitNormal hS y)).symm
    have hmem : canonical.configuration ∈ standardScheduledConfigurations d micro (6*s) := by
      simp only [standardScheduledConfigurations, ite_eq_right hd]
      exact ⟨canonical, rfl⟩
    refine ⟨canonical.configuration, hmem, ?_, standardScheduledConfigurations_support_bounded hmem⟩
    simpa only [canonical, StandardNearIdentityRecipe.configuration_reparametrize] using
      standardRecipe_configuration_toGate hS y hs hsR hmicro hmicros lower upper hlower hupper
        hlheight huheight hboundary hinterior equator hequator

/-- The actual separated tent schedule supplies every analytic and topological
hypothesis needed for canonical physical gate provenance. -/
theorem scheduled_physicalGate_has_canonical_configuration [NeZero d]
    (hS : 0 < S) (center : I → Sphere d S) (color : I → Fin m)
    {a growth micro start : ℝ} (ha : 0 < a) (hgrowth : 0 ≤ growth) (hmicro : 0 < micro)
    (hmicros : micro ≤ 6*a) (hsize : 2*a ≤ 7*S/40)
    (hslope : (growth+4*m*micro)*(8*(m:ℝ)/a) ≤ 1/48)
    (hdepth : |start|+growth+4*m*micro+4*micro ≤ S/128)
    (htotal : ∀ x, a ≤ weightTotal (tentFamily hS center (2*a)) x)
    (hoverlap : ∀ x, (activeWeights (tentFamily hS center (2*a)) x).card ≤ m)
    (hsep : ∀ i j, i ≠ j → color i = color j → 16*a ≤ dist (center i) (center j))
    (hgapBudget : growth+4*m*micro+micro ≤ 12*a) (i : I) :
    ∃ cfg ∈ standardScheduledConfigurations d micro (12*a),
      cfg.toGate = physicalGraphGate (offsetCoordinateHomeomorph hS (center i))
        (closedBall 0 (2*a))
        (scheduledLower hS center color a growth micro start i)
        (scheduledUpper hS center color a growth micro start i) micro ∧
      ∃ c ∈ cfg.support, cfg.support ⊆ ball c (12*a) := by
  let q := tentFamily hS center (2*a)
  let lower := scheduledLower hS center color a growth micro start i
  let upper := scheduledUpper hS center color a growth micro start i
  have hq : ∀ j x, 0 ≤ q j x := fun j x => tent_nonneg hS (center j) (2*a) x
  have hLip : ∀ j, LipschitzWith 1 (q j) := fun j =>
    tent_lipschitzWith hS (center j) (by linarith : 2*a ≤ S)
  obtain ⟨hlower, hupper⟩ := normalized_shifted_surfaces_lipschitzOnWith hS color
    (center i) q ha hq htotal hLip hoverlap hgrowth hmicro.le start (color i).val
    (K:=1/48) (by simpa using hslope)
  have hheight : ∀ v : normalHyperplane (unitNormal hS (center i)),
      |lower v| ≤ S/128 ∧ |upper v| ≤ S/128 := by
    intro v
    have h := normalized_shifted_surfaces_abs_le color q hq (color i).isLt.le
      hgrowth hmicro.le start (capMap hS (center i) v) (ha.trans_le (htotal _))
    change |lower v| ≤ _ ∧ |upper v| ≤ _ at h
    constructor <;> linarith [h.1, h.2]
  have hboundary : ∀ v, dist v 0 = 2*a → lower v = upper v := by
    intro v hv
    have h := tentFamily_schedule_eq_on_sphere hS center color ha hsize hsep growth micro i hv
    exact congrArg (fun t => start+t) h.symm
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (color i).isLt)
  have hamp : 0 < growth+4*m*micro := by positivity
  have hinterior : ∀ v, dist v 0 < 2*a → lower v < upper v := by
    intro v hv
    have h := tentFamily_schedule_strict_on_disk hS center color ha hsize hsep hamp i hv
    change start+_ < start+_
    linarith
  have hs : 0 < 2*a := by positivity
  have hgapEq := tentFamily_schedule_gap_on_closedDisk hS center color ha hsize hsep
    growth micro i (Metric.mem_closedBall_self hs.le)
  have hweight := normalizedWeight_le_one q hq i (capMap hS (center i) 0)
    (ha.trans_le (htotal _))
  have hgapEnclosed : upper 0-lower 0+micro ≤ 6*(2*a) := by
    change (start+_) - (start+_) + micro ≤ _
    rw [add_sub_add_left_eq_sub, hgapEq]
    have hbound := mul_le_mul_of_nonneg_left hweight hamp.le
    nlinarith
  have h := physicalGate_has_canonical_configuration hS (center i) hs hsize hmicro
    (by linarith : micro ≤ 3*(2*a)) lower upper hlower hupper
    (fun v _ => (hheight v).1) (fun v _ => (hheight v).2) hboundary hinterior hgapEnclosed
  simpa only [show 6*(2*a) = 12*a by ring] using h

/-- At the fixed reference radius, all chart and recipe budgets follow from
the prescribed microscopic scale. Only the actual finite tent partition
and its color separation remain as inputs. -/
theorem macro_scheduled_physicalGate_has_canonical_configuration [NeZero d]
    (hS : 0 < S) (center : I → Sphere d S) (color : I → Fin (packingBound d 32))
    {r micro start : ℝ} (hr : 0 < r) (hrS : r ≤ S) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ scheduleMicro (packingBound d 32) (macroNetScale r))
    (hstart : |start| ≤ scheduleGrowth (packingBound d 32) (macroNetScale r))
    (htotal : ∀ x, macroNetScale r ≤ weightTotal (tentFamily hS center (2*macroNetScale r)) x)
    (hoverlap : ∀ x, (activeWeights (tentFamily hS center (2*macroNetScale r)) x).card ≤ packingBound d 32)
    (hsep : ∀ i j, i ≠ j → color i = color j → 16*macroNetScale r ≤ dist (center i) (center j))
    (i : I) :
    ∃ cfg ∈ standardScheduledConfigurations d micro r,
      cfg.toGate = physicalGraphGate (offsetCoordinateHomeomorph hS (center i))
        (closedBall 0 (2*macroNetScale r))
        (scheduledLower hS center color (macroNetScale r)
          (scheduleGrowth (packingBound d 32) (macroNetScale r)) micro start i)
        (scheduledUpper hS center color (macroNetScale r)
          (scheduleGrowth (packingBound d 32) (macroNetScale r)) micro start i) micro ∧
      ∃ c ∈ cfg.support, cfg.support ⊆ ball c r := by
  obtain ⟨ha,hg,_,hslope,_,hsize,hdepth,hgap,hmicros,_,_⟩ :=
    round_schedule_budgets (one_le_packingBound_thirtyTwo d) hr hrS hmicro.le hmicroMax hstart
  have h := scheduled_physicalGate_has_canonical_configuration hS center color ha hg.le hmicro
    hmicros (by linarith) hslope hdepth htotal hoverlap hsep hgap i
  simpa only [macroNetScale, show 12*(r/12) = r by ring] using h

end ExtendibilityPaper.Geometry.RoundSphere

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundSphere.physicalGate_has_canonical_configuration,
      ``ExtendibilityPaper.Geometry.RoundSphere.scheduled_physicalGate_has_canonical_configuration,
      ``ExtendibilityPaper.Geometry.RoundSphere.macro_scheduled_physicalGate_has_canonical_configuration] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
