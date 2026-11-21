import ExtendibilityPaper.SectionNine.BridgeCapFaceHomeomorphism

/-! Extend a reparametrization of an attaching face over the filled end
while preserving every concentric hole and its boundary. The construction
takes rays to rays and permits independent boundary maps on the two ends. -/
noncomputable section
open Set Metric Function Topology Filter
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {d : ℕ}
local notation "V" => Ambient d
local notation "B" => RoundBall.Source d

private def unitPoint (x : V) : B := ⟨‖x‖⁻¹ • x,inv_norm_smul_mem_unitClosedBall x⟩

private theorem unitPoint_norm {x : V} (hx : x ≠ 0) : ‖(unitPoint x).val‖ = 1 := by
  change ‖‖x‖⁻¹ • x‖ = 1
  simp [norm_smul,hx]

private def cone (e : B ≃ₜ B) (x : V) : V := ‖x‖ • (e (unitPoint x)).val

private theorem cone_norm (e : B ≃ₜ B) (rim : ∀ z : B, ‖z.val‖=1 ↔ ‖(e z).val‖=1) (x : V) :
    ‖cone e x‖ = ‖x‖ := by
  by_cases hx : x=0
  · simp [cone,hx]
  · rw [cone,norm_smul_of_nonneg (norm_nonneg _),(rim _).mp (unitPoint_norm hx),mul_one]

private theorem cone_continuous (e : B ≃ₜ B) (rim : ∀ z : B, ‖z.val‖=1 ↔ ‖(e z).val‖=1) :
    Continuous (cone e) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x=0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε,hε,?_⟩
    intro y hy
    have zero : cone e 0 = 0 := by simp [cone]
    simpa [zero,dist_zero_right,cone_norm e rim] using hy
  · have cu : ContinuousAt unitPoint x := by
      apply tendsto_subtype_rng.mpr
      exact (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id
    exact continuous_norm.continuousAt.smul (continuous_subtype_val.continuousAt.comp
      (e.continuous.continuousAt.comp cu))

private theorem cone_left_inv (e : B ≃ₜ B) (rim : ∀ z : B, ‖z.val‖=1 ↔ ‖(e z).val‖=1)
    (x : V) : cone e.symm (cone e x) = x := by
  by_cases z : x=0
  · simp [z,cone]
  · have n := norm_ne_zero_iff.mpr z
    have unit : unitPoint (cone e x) = e (unitPoint x) := by
      apply Subtype.ext
      change ‖cone e x‖⁻¹ • (‖x‖ • (e (unitPoint x)).val) = _
      rw [cone_norm e rim,smul_smul,inv_mul_cancel₀ n,one_smul]
    rw [cone,unit,e.symm_apply_apply,cone_norm e rim]
    change ‖x‖ • (‖x‖⁻¹ • x) = x
    rw [smul_smul,mul_inv_cancel₀ n,one_smul]

def radialEndHomeomorph (e : B ≃ₜ B) (rim : ∀ z : B, ‖z.val‖=1 ↔ ‖(e z).val‖=1) : V ≃ₜ V :=
  let back (z : B) : ‖z.val‖=1 ↔ ‖(e.symm z).val‖=1 := by simpa using (rim (e.symm z)).symm
  { toFun := cone e
    invFun := cone e.symm
    left_inv := cone_left_inv e rim
    right_inv := cone_left_inv e.symm back
    continuous_toFun := cone_continuous e rim
    continuous_invFun := cone_continuous e.symm back }

theorem radialEndHomeomorph_norm (e : B ≃ₜ B) (rim) (x : V) :
    ‖radialEndHomeomorph e rim x‖ = ‖x‖ := cone_norm e rim x

theorem radialEndHomeomorph_ray (e : B ≃ₜ B) (rim) (z : B) (hz : ‖z.val‖=1)
    {r : ℝ} (hr : 0 ≤ r) : radialEndHomeomorph e rim (r • z.val) = r • (e z).val := by
  rcases hr.eq_or_lt with h|h
  · subst r
    change cone e (0 • z.val) = 0 • (e z).val
    simp [cone]
  · have norm : ‖r • z.val‖ = r := by rw [norm_smul_of_nonneg hr,hz,mul_one]
    have unit : unitPoint (r • z.val) = z := by
      apply Subtype.ext
      change ‖r • z.val‖⁻¹ • (r • z.val) = z.val
      rw [norm,smul_smul,inv_mul_cancel₀ h.ne',one_smul]
    change ‖r • z.val‖ • (e (unitPoint (r • z.val))).val = _
    rw [norm,unit]

/-- An arbitrary homeomorphism of the marked disk and its rim extends in
every radial layer, with the given map on the whole face including its edge. -/
theorem extend_round_face_radially {m : ℕ} (pole : RoundBall.Boundary (m+1))
    (u : RoundBall.Source m ≃ₜ RoundBall.Source m)
    (rim : ∀ x : RoundBall.Source m, ‖x.val‖=1 ↔ ‖(u x).val‖=1) :
    ∃ e : Ambient (m+1) ≃ₜ Ambient (m+1), (∀ x, ‖e x‖=‖x‖) ∧
      ∀ (x : RoundBall.Source m) (r : ℝ), 0 ≤ r →
      e (r • (roundFace pole x).val) = r • (roundFace pole (u x)).val := by
  obtain ⟨A,face,boundary⟩ := extend_round_face_homeomorph pole u rim
  refine ⟨radialEndHomeomorph A boundary,radialEndHomeomorph_norm A boundary,fun x r hr => ?_⟩
  have ray := radialEndHomeomorph_ray A boundary (RoundBall.boundaryInclusion _ (roundFace pole x))
     (mem_sphere_zero_iff_norm.mp (roundFace pole x).property) hr
  rw [face] at ray
  exact ray

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.extend_round_face_radially do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
