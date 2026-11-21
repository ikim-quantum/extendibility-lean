import ExtendibilityPaper.Geometry.RoundBallGrowthCircuit
import ExtendibilityPaper.Geometry.RoundBallTranslate

/-!
# Actual standard ball-growth circuits at arbitrary centers

Physical translation preserves the complete canonical microscopic recipe,
each parallel layer, and every containing reference ball. Thus the origin
construction supplies the same exact reconstruction for every ambient center.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.RoundBall
open TameGrowth MicroRecipe

variable {d : ℕ} [NeZero d]

/-- Translation preserves the complete open reference ball. -/
theorem image_ball_translate (center base : Ambient d) (r : ℝ) :
    (fun x => center+x) '' ball base r = ball (center+base) r := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    simpa only [mem_ball,dist_add_left] using hz
  · intro hx
    refine ⟨x-center,?_,by abel⟩
    have hd : dist (x-center) base = dist x (center+base) := by
      rw [dist_eq_norm,dist_eq_norm]
      congr 1
      abel
    change dist (x-center) base < r
    rwa [hd]

/-- Translation also preserves closed-ball boundaries exactly. -/
theorem image_closedBall_translate (center base : Ambient d) (r : ℝ) :
    (fun x => center+x) '' closedBall base r = closedBall (center+base) r := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    simpa only [mem_closedBall,dist_add_left] using hz
  · intro hx
    refine ⟨x-center,?_,by abel⟩
    have hd : dist (x-center) base = dist x (center+base) := by
      rw [dist_eq_norm,dist_eq_norm]
      congr 1
      abel
    change dist (x-center) base ≤ r
    rwa [hd]

/-- A canonical standard gate with its full reference ball admitted inside
the outer witness about an arbitrary ambient center. -/
def StandardGateInCenteredBall (center : Ambient d) (micro r target : ℝ)
    (gate : Gate (Ambient d)) : Prop :=
  ∃ cfg ∈ standardScheduledConfigurations d micro r, gate = cfg.toGate ∧
    ∃ c ∈ cfg.support, cfg.support ⊆ ball c r ∧ ball c r ⊆ ball center (target+2*r)

/-- The same recipe reference center transports with the gate; no new
supporting ball or weakened gate sets are substituted. -/
theorem StandardGateInBall.translate {micro r target : ℝ} {gate : Gate (Ambient d)}
    (h : StandardGateInBall micro r target gate) (center : Ambient d) :
    StandardGateInCenteredBall center micro r target (gate.image (fun x => center+x)) := by
  obtain ⟨cfg,hcfg,rfl,c,hc,hsupport,hhost⟩ := h
  refine ⟨cfg.translate center,standardScheduledConfigurations_translate hcfg center,
    (cfg.toGate_translate center).symm,center+c,?_,?_,?_⟩
  · rw [Configuration.support_translate]
    exact ⟨c,hc,rfl⟩
  · rw [Configuration.support_translate,← image_ball_translate center c r]
    exact Set.image_mono hsupport
  · rw [← image_ball_translate center c r]
    have h := Set.image_mono (f := fun x : Ambient d => center+x) hhost
    simpa only [image_ball_translate,add_zero] using h

/-- Construct a nonempty finite circuit growing a strictly interior closed
seed to the desired closed ball at any center. Every actual gate remains a
member of the fixed canonical family and has a full admitted reference ball. -/
theorem exists_standard_growth_circuit_center (center : Ambient d) {r target micro : ℝ}
    (hr : 0 < r) (hrtarget : r ≤ target) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) :
    let step := scheduleGrowth (packingBound d 32) (macroNetScale r)
    0 < r-step ∧ r-step < r ∧
    closedBall center (r-step) ⊆ ball center r ∧
    ∃ C : Circuit (Ambient d), 0 < C.length ∧
      C.Transforms (closedBall center (r-step)) (closedBall center target) ∧
      ∀ L ∈ C, ∀ j, StandardGateInCenteredBall center micro r target (L.gate j) := by
  dsimp only
  obtain ⟨hseedpos,hseedr,hseed,C,hlen,hrun,hgates⟩ :=
    exists_standard_growth_circuit (d:=d) hr hrtarget hmicro hmicroMax
  refine ⟨hseedpos,hseedr,closedBall_subset_ball hseedr,
    C.image (fun x => center+x) (add_right_injective center),?_,?_,?_⟩
  · simpa only [Circuit.image_length] using hlen
  · have h := hrun.image (fun x => center+x) (add_right_injective center)
    simpa only [image_closedBall_translate,add_zero] using h
  · intro L hL j
    obtain ⟨L₀,hL₀,rfl⟩ := List.mem_map.mp hL
    exact (hgates L₀ hL₀ j).translate center

/-- An explicit-witness form of the arbitrary-center result for geometric
and quantum circuit compilers. -/
theorem exists_standard_growth_circuit_center_explicit (center : Ambient d)
    {r target micro : ℝ} (hr : 0 < r) (hrtarget : r ≤ target) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) :
    let step := scheduleGrowth (packingBound d 32) (macroNetScale r)
    0 < r-step ∧ r-step < r ∧
    closedBall center (r-step) ⊆ ball center r ∧
    ∃ C : Circuit (Ambient d), 0 < C.length ∧
      C.Transforms (closedBall center (r-step)) (closedBall center target) ∧
      ∀ L ∈ C, ∀ j,
        ∃ cfg ∈ standardScheduledConfigurations d micro r, L.gate j = cfg.toGate ∧
          ∃ c ∈ cfg.support, cfg.support ⊆ ball c r ∧ ball c r ⊆ ball center (target+2*r) :=
  exists_standard_growth_circuit_center center hr hrtarget hmicro hmicroMax

end ExtendibilityPaper.Geometry.RoundBall

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundBall.StandardGateInBall.translate,
      ``ExtendibilityPaper.Geometry.RoundBall.exists_standard_growth_circuit_center,
      ``ExtendibilityPaper.Geometry.RoundBall.exists_standard_growth_circuit_center_explicit] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
