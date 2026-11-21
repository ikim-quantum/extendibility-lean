import ExtendibilityPaper.SectionTen.RoundPreparationDepth

/-! Radial support of the actual gates used in round ground-state preparation. -/
noncomputable section
open Set Metric
namespace ExtendibilityPaper.SectionTen
open Geometry Geometry.RoundSphere Geometry.TameGrowth Geometry.RoundBall Geometry.MicroRecipe
variable {d : ℕ} [NeZero d]

/-- Every physical gate of a pass lies within four advances of the initial sphere of
that pass. This width is independent of the radius reached by the growing ball. -/
theorem exists_radially_supported_pass {S r micro start target : ℝ} (hr : 0 < r)
    (hrS : r ≤ S) (hST : S ≤ target) (hμ : 0 < micro)
    (hμmax : micro ≤ scheduleMicro (packingBound d 32) (macroNetScale r))
    (hstart : |start| ≤ scheduleGrowth (packingBound d 32) (macroNetScale r)) :
    let m := packingBound d 32
    let step := scheduleGrowth m (macroNetScale r)
    ∃ C : Circuit (Ambient d), C.length = m ∧
      C.Transforms (closedBall 0 (S+start)) (closedBall 0 (S+start+step)) ∧
      ∀ L ∈ C, ∀ j, StandardGateInBall micro r target (L.gate j) ∧
        ∀ x ∈ (L.gate j).support, |‖x‖-(S+start)| ≤ 4*step := by
  classical
  let m := packingBound d 32
  let step := scheduleGrowth m (macroNetScale r)
  have hm : 1 ≤ m := one_le_packingBound_thirtyTwo d
  have hS := hr.trans_le hrS
  have ha := macroNetScale_pos hr
  have hs : 0 < step := scheduleGrowth_pos hm ha
  obtain ⟨centers,color,total,overlap,sep,C,depth,run,gates⟩ :=
    exists_source_circuit hS hr hrS hμ hμmax hstart
  have strip : ∀ L ∈ C, ∀ j, ∀ p ∈ (L.gate j).support, |p.2| ≤ S/128 := by
    intro L hL j p hp
    obtain ⟨i,_,_,support⟩ := gates L hL j
    exact abs_le.mpr (support hp).2
  obtain ⟨small,first,last⟩ := standard_step_height_bounds hm hr hrS hμ.le hμmax hstart
  refine ⟨physicalCircuit hS C,(physicalCircuit_length hS C).trans depth,?_,?_⟩
  · simpa only [add_assoc] using physicalCircuit_transforms_closedBall hS C run strip first last
  · apply physicalCircuit_gate_property hS C strip
      (fun G => StandardGateInBall micro r target G ∧ ∀ x ∈ G.support, |‖x‖-(S+start)| ≤ 4*step)
    intro L hL j
    obtain ⟨i,eq,_,_⟩ := gates L hL j
    rw [eq]
    refine ⟨coordinateSourceGate_has_hosted_configuration hS
      (fun i : centers => (i : Sphere d S)) color hr hrS hST hμ hμmax hstart total overlap sep i,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    have ht := coordinateSourceGate_support_height hS (fun i : centers => (i : Sphere d S))
      color ha hs.le hμ.le total i hp
    have hnorm := sourceOffset_norm_of_nonneg hS p (by linarith [(abs_lt.mp (ht.trans_lt small)).1])
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have mpos : 0 < (m:ℝ) := by linarith
    have budget : micro*(24*(m:ℝ)) ≤ step := by
      apply (le_div_iff₀ (by positivity : 0 < 24*(m:ℝ))).mp
      simpa [scheduleMicro,step,div_div,mul_comm,mul_left_comm,mul_assoc] using hμmax
    have μle : micro ≤ m*micro := by nlinarith
    change |p.2| ≤ |start|+step+4*m*micro+4*micro at ht
    rw [hnorm]
    have startBound : |start| ≤ step := hstart
    rw [abs_le] at ht ⊢
    obtain ⟨startLo,startHi⟩ := abs_le.mp startBound
    constructor <;> linarith

end ExtendibilityPaper.SectionTen
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionTen.exists_radially_supported_pass do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in the physical pass support theorem"
