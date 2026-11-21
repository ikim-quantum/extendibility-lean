import ExtendibilityPaper.Geometry.RoundSphereSourceCircuit
import ExtendibilityPaper.Geometry.RoundSpherePhysicalStep
import ExtendibilityPaper.Geometry.RoundSphereScheduleProvenance

/-!
# An actual standard microscopic circuit for one round growth step

Compactness chooses the source partition. Its concrete gates have canonical
microscopic provenance and retain that provenance on physical placement.
The same reference center supplied by each recipe gives a supporting ball
inside the prescribed outer host ball.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.RoundSphere
open TameGrowth MicroRecipe

variable {d : ℕ} {S : ℝ}

/-- The whole signed support of a fixed-radius pass lies strictly within one
reference radius; both endpoint heights lie in the injective radial band. -/
theorem standard_step_height_bounds {m : ℕ} (hm : 1 ≤ m)
    {r micro start : ℝ} (hr : 0 < r) (hrS : r ≤ S)
    (hmicro : 0 ≤ micro) (hmicroMax : micro ≤ scheduleMicro m (macroNetScale r))
    (hstart : |start| ≤ scheduleGrowth m (macroNetScale r)) :
    let growth := scheduleGrowth m (macroNetScale r)
    |start|+growth+4*m*micro+4*micro < r ∧
      start ∈ Icc (-(S/64)) (S/64) ∧
      start+growth ∈ Icc (-(S/64)) (S/64) := by
  dsimp only
  obtain ⟨_,hg,_,_,_,_,hdepth,_,_,_,hsmall⟩ :=
    round_schedule_budgets hm hr hrS hmicro hmicroMax hstart
  have hprod : 0 ≤ 4*m*micro := by positivity
  have hgsmall : scheduleGrowth m (macroNetScale r) ≤ macroNetScale r/512 := by
    linarith
  have hstartabs := abs_le.mp hstart
  have hS : 0 < S := hr.trans_le hrS
  refine ⟨?_,?_,?_⟩
  · change scheduleGrowth m (macroNetScale r)+4*m*micro+4*micro ≤ (r/12)/512 at hsmall
    change scheduleGrowth m (macroNetScale r) ≤ (r/12)/512 at hgsmall
    linarith
  · constructor <;> linarith [abs_nonneg start]
  · constructor <;> linarith [abs_nonneg start]

/-- The canonical reference center of an actual scheduled gate has a
supporting ball contained in the requested outer host ball. -/
theorem coordinateSourceGate_has_hosted_configuration [NeZero d]
    {I : Type*} [Fintype I] (hS : 0 < S) (center : I → Sphere d S)
    (color : I → Fin (packingBound d 32)) {r micro start target : ℝ}
    (hr : 0 < r) (hrS : r ≤ S) (hST : S ≤ target) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ scheduleMicro (packingBound d 32) (macroNetScale r))
    (hstart : |start| ≤ scheduleGrowth (packingBound d 32) (macroNetScale r))
    (htotal : ∀ x, macroNetScale r ≤ weightTotal (tentFamily hS center (2*macroNetScale r)) x)
    (hoverlap : ∀ x, (activeWeights (tentFamily hS center (2*macroNetScale r)) x).card ≤ packingBound d 32)
    (hsep : ∀ i j, i ≠ j → color i = color j → 16*macroNetScale r ≤ dist (center i) (center j))
    (i : I) :
    ∃ cfg ∈ standardScheduledConfigurations d micro r,
      (coordinateSourceGate hS center color (macroNetScale r)
        (scheduleGrowth (packingBound d 32) (macroNetScale r)) micro start i).image (sourceOffset hS) =
        cfg.toGate ∧
      ∃ c ∈ cfg.support, cfg.support ⊆ ball c r ∧ ball c r ⊆ ball 0 (target+2*r) := by
  let m := packingBound d 32
  let a := macroNetScale r
  let growth := scheduleGrowth m a
  obtain ⟨ha,hg,_,_,_,hsize,hdepth,_⟩ :=
    round_schedule_budgets (one_le_packingBound_thirtyTwo d) hr hrS hmicro.le hmicroMax hstart
  obtain ⟨cfg,hcfg,hgate,c,hc,hsupport⟩ :=
    macro_scheduled_physicalGate_has_canonical_configuration hS center color hr hrS hmicro
      hmicroMax hstart htotal hoverlap hsep i
  have himage : (coordinateSourceGate hS center color a growth micro start i).image
      (sourceOffset hS) = cfg.toGate := by
    rw [coordinateSourceGate_physical_image hS center color ha hg.le hmicro.le
      hsize hdepth htotal i]
    exact hgate.symm
  refine ⟨cfg,hcfg,himage,c,hc,hsupport,?_⟩
  have hcsource : c ∈ ((coordinateSourceGate hS center color a growth micro start i).image
      (sourceOffset hS)).support := by rw [himage]; exact hc
  obtain ⟨p,hp,rfl⟩ := hcsource
  have ht := coordinateSourceGate_support_height hS center color ha hg.le hmicro.le htotal i hp
  have hsmall := (standard_step_height_bounds (one_le_packingBound_thirtyTwo d)
    hr hrS hmicro.le hmicroMax hstart).1
  have htlt : |p.2| < r := ht.trans_lt hsmall
  have hpt := abs_lt.mp htlt
  have hnorm : ‖sourceOffset hS p‖ = S+p.2 :=
    sourceOffset_norm_of_nonneg hS p (by linarith [hpt.1])
  intro z hz
  have hz' : dist z (sourceOffset hS p) < r := hz
  have hc0 : dist (sourceOffset hS p) 0 < target+r := by
    rw [dist_zero_right,hnorm]
    linarith [hpt.2]
  change dist z 0 < target+2*r
  linarith [dist_triangle z (sourceOffset hS p) 0]

/-- One complete physical pass with actual canonical standard gates, each
admitted in a radius-`r` ball inside the outer host. No circuit or partition
is supplied as an assumption. -/
theorem exists_standard_closedBall_step [NeZero d] (hS : 0 < S)
    {r micro start target : ℝ} (hr : 0 < r) (hrS : r ≤ S) (hST : S ≤ target)
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ scheduleMicro (packingBound d 32) (macroNetScale r))
    (hstart : |start| ≤ scheduleGrowth (packingBound d 32) (macroNetScale r)) :
    ∃ C : Circuit (Ambient d), C.length = packingBound d 32 ∧
      C.Transforms (closedBall (0 : Ambient d) (S+start))
        (closedBall 0 (S+start+scheduleGrowth (packingBound d 32) (macroNetScale r))) ∧
      ∀ L ∈ C, ∀ j : Fin L.count,
        ∃ cfg ∈ standardScheduledConfigurations d micro r,
          L.gate j = cfg.toGate ∧
          ∃ c ∈ cfg.support, cfg.support ⊆ ball c r ∧ ball c r ⊆ ball 0 (target+2*r) := by
  classical
  obtain ⟨centers,color,htotal,hoverlap,hsep,C,hlen,hrun,hgates⟩ :=
    exists_source_circuit hS hr hrS hmicro hmicroMax hstart
  have hstrip : ∀ L ∈ C, ∀ j, ∀ p ∈ (L.gate j).support, |p.2| ≤ S/128 := by
    intro L hL j p hp
    obtain ⟨i,heq,hinj,hsupp⟩ := hgates L hL j
    exact abs_le.mpr (hsupp hp).2
  obtain ⟨_,hstartband,hstopband⟩ := standard_step_height_bounds
    (one_le_packingBound_thirtyTwo d) hr hrS hmicro.le hmicroMax hstart
  refine ⟨physicalCircuit hS C,(physicalCircuit_length hS C).trans hlen,?_,?_⟩
  · simpa only [add_assoc] using
      physicalCircuit_transforms_closedBall hS C hrun hstrip hstartband hstopband
  · apply physicalCircuit_gate_property hS C hstrip
      (fun G => ∃ cfg ∈ standardScheduledConfigurations d micro r,
        G = cfg.toGate ∧ ∃ c ∈ cfg.support,
        cfg.support ⊆ ball c r ∧ ball c r ⊆ ball 0 (target+2*r))
    intro L hL j
    obtain ⟨i,heq,_,_⟩ := hgates L hL j
    rw [heq]
    exact coordinateSourceGate_has_hosted_configuration hS
      (fun i : centers => (i : Sphere d S)) color hr hrS hST hmicro hmicroMax hstart
      htotal hoverlap hsep i

end ExtendibilityPaper.Geometry.RoundSphere

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundSphere.standard_step_height_bounds,
      ``ExtendibilityPaper.Geometry.RoundSphere.coordinateSourceGate_has_hosted_configuration,
      ``ExtendibilityPaper.Geometry.RoundSphere.exists_standard_closedBall_step] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
