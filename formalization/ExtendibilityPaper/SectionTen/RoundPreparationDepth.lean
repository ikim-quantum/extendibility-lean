import ExtendibilityPaper.Geometry.RoundBallGrowthTranslated
import ExtendibilityPaper.Quantum.GeometricCircuitRecovery
import ExtendibilityPaper.Quantum.GeometricGlobalSource

/-! Parallel depth of the round-ball construction with the original local
physical gates. Length is counted before compiling the quantum channels. -/
noncomputable section
namespace ExtendibilityPaper.SectionTen
open Geometry Geometry.TameGrowth Geometry.MicroRecipe Geometry.RoundBall Set Metric
variable {d : ℕ} [NeZero d]

theorem round_preparation_depth (center : Ambient d) {r target micro : ℝ}
    (hr : 0<r) (hT : r≤target) (hμ : 0<micro)
    (hμ' : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) :
    let m := packingBound d 32
    let step := scheduleGrowth m (macroNetScale r)
    0<step ∧ step<r ∧ ∃ C : Circuit (Ambient d),
      C.length = (⌈(target-r)/step⌉₊+1)*m ∧
      C.Transforms (closedBall center (r-step)) (closedBall center target) ∧
      ∀ L∈C, ∀ j, StandardGateInCenteredBall center micro r target (L.gate j) := by
  let m := packingBound d 32
  let step := scheduleGrowth m (macroNetScale r)
  have hm : 1≤m := one_le_packingBound_thirtyTwo d
  have hs : 0<step := scheduleGrowth_pos hm (macroNetScale_pos hr)
  have hμ'' : micro ≤ scheduleMicro m (macroNetScale r) := by rwa [scheduleMicro_macroNetScale_eq]
  have hbudget := RoundSphere.round_schedule_budgets hm hr (le_refl r) hμ.le hμ''
    (start:=(0:ℝ)) (by simpa using hs.le)
  have hsr : step<r := hbudget.2.2.2.2.2.2.2.2.2.1
  let N := ⌈(target-r)/step⌉₊
  let Y (k : ℕ) := closedBall (0:Ambient d) (r-step+k*step)
  let P := StandardGateInBall (d:=d) micro r target
  have passes (k : Fin (N+1)) : ∃ C : Circuit (Ambient d), C.length=m ∧
      C.Transforms (Y k.val) (Y (k.val+1)) ∧ ∀ L∈C, ∀ j, P (L.gate j) := by
    by_cases hk : k.val=0
    · obtain ⟨C,hlen,hC,hg⟩ := RoundSphere.exists_standard_closedBall_step (d:=d) hr hr
        (le_refl r) hT hμ hμ'' (start:= -step) (by simpa only [abs_neg,abs_of_pos hs] using le_refl step)
      refine ⟨C,hlen,?_,hg⟩
      convert hC using 1 <;> simp [Y,hk,step] <;> congr 1 <;> ring
    · let j := k.val-1
      have he : k.val=j+1 := by dsimp [j]; omega
      have hj : j<N := by have := k.isLt; omega
      have hlow : r ≤ r+(j:ℝ)*step := le_add_of_nonneg_right (by positivity)
      have hhigh := (lt_div_iff₀ hs).mp (Nat.lt_ceil.mp hj)
      obtain ⟨C,hlen,hC,hg⟩ := RoundSphere.exists_standard_closedBall_step (d:=d)
        (hr.trans_le hlow) hr hlow (by linarith : r+j*step≤target) hμ hμ'' (start:=0) (by simpa using hs.le)
      refine ⟨C,hlen,?_,hg⟩
      convert hC using 1 <;> simp [Y,he,step] <;> congr 1 <;> ring
  obtain ⟨C,hlen,hC,hg⟩ := Circuit.exists_passes_with_property Y (N+1) m P passes
  have hne : C≠[] := by rintro rfl; simp at hlen; omega
  have hhi := (div_le_iff₀ hs).mp (Nat.le_ceil ((target-r)/step))
  have hfinal : closedBall (0:Ambient d) target ⊆ Y (N+1) := by
    apply closedBall_subset_closedBall
    change target ≤ r-step+((N+1:ℕ):ℝ)*step
    push_cast
    change target-r ≤ (N:ℝ)*step at hhi
    linarith
  have hC' := (hC.mono_target hne hfinal).image (fun x : Ambient d => center+x) (add_right_injective _)
  refine ⟨hs,hsr,C.image (fun x => center+x) (add_right_injective _),by simpa using hlen,?_,?_⟩
  · simpa [Y,image_closedBall_translate] using hC'
  · intro L hL j
    obtain ⟨L',hL',rfl⟩ := List.mem_map.mp hL
    exact (hg L' hL' j).translate center

end ExtendibilityPaper.SectionTen
