import ExtendibilityPaper.Geometry.SphereIdNotNullhomotopic

/-! The rim of a finite-dimensional closed disk is intrinsic to its
topology. If a homeomorphism took a rim point into the interior, a small
sphere around its image could be contracted in the punctured target disk. -/
noncomputable section
open Set Metric Function Topology
open scoped unitInterval
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "D" => {v : V // v ∈ closedBall (0:V) 1}
local notation "S" => {v : V // ‖v‖ = 1}

private theorem maps_rim (e : D ≃ₜ D) {x : D} (hx : ‖x.val‖ = 1) : ‖(e x).val‖ = 1 := by
  by_contra ne
  let b := (e x).val
  have lt : ‖b‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp (e x).property) ne
  let δ := 1 - ‖b‖
  have pos : 0 < δ := sub_pos.mpr lt
  let probe (s : S) : D := ⟨b + δ • s.val,mem_closedBall_zero_iff.mpr (calc
    ‖b + δ • s.val‖ ≤ ‖b‖ + ‖δ • s.val‖ := norm_add_le _ _
    _ = 1 := by rw [norm_smul_of_nonneg pos.le,s.property,mul_one]; dsimp [δ]; ring)⟩
  have cprobe : Continuous probe := by
    apply Continuous.subtype_mk
    exact continuous_const.add (continuous_const.smul continuous_subtype_val)
  let v (s : S) := e.symm (probe s)
  have cv : Continuous v := e.symm.continuous.comp cprobe
  have start (s : S) : v s ≠ x := by
    intro same
    have id : probe s = e x := (e.apply_symm_apply _).symm.trans (congrArg e same)
    have eq : b + δ • s.val = b := congrArg Subtype.val id
    have zero : δ • s.val = 0 := by
      rw [←add_sub_cancel_left b (δ • s.val),eq,sub_self]
    have norm := congrArg norm zero
    rw [norm_smul_of_nonneg pos.le,s.property,mul_one,norm_zero] at norm
    exact pos.ne' norm
  let path (q : I × S) : D :=
    ⟨(1-q.1.val) • (v q.2).val,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul_of_nonneg (sub_nonneg.mpr q.1.property.2)]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (v q.2).property)
        (sub_nonneg.mpr q.1.property.2)).trans (by simpa using sub_le_self 1 q.1.property.1))⟩
  have cp : Continuous path := by
    apply Continuous.subtype_mk
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (cv.comp continuous_snd))
  have avoids (q : I × S) : path q ≠ x := by
    intro hit
    by_cases zero : q.1.val = 0
    · apply start q.2
      apply Subtype.ext
      simpa [path,zero] using congrArg Subtype.val hit
    · have h := congrArg (fun z : D => ‖z.val‖) hit
      change ‖(1-q.1.val) • (v q.2).val‖ = ‖x.val‖ at h
      rw [hx,norm_smul_of_nonneg (sub_nonneg.mpr q.1.property.2)] at h
      have top := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (v q.2).property)
        (sub_nonneg.mpr q.1.property.2)
      rw [h,mul_one] at top
      linarith [lt_of_le_of_ne q.1.property.1 (Ne.symm zero)]
  let diff (q : I × S) := (e (path q)).val - b
  have cd : Continuous diff := (continuous_subtype_val.comp (e.continuous.comp cp)).sub continuous_const
  have nz (q : I × S) : diff q ≠ 0 := fun h =>
    avoids q (e.injective (Subtype.ext (sub_eq_zero.mp h)))
  let project (q : I × S) : S := ⟨NormedSpace.normalize (diff q),NormedSpace.norm_normalize (nz q)⟩
  have cproj : Continuous project := ((cd.norm.inv₀ (fun q => norm_ne_zero_iff.mpr (nz q))).smul cd).subtype_mk _
  let zeroDisk : D := ⟨0,by simp⟩
  have zeroNe : zeroDisk ≠ x := by
    intro same
    have := congrArg (fun y : D => ‖y.val‖) same
    simp [zeroDisk,hx] at this
  let target : S := ⟨NormedSpace.normalize ((e zeroDisk).val-b),
    NormedSpace.norm_normalize (fun h => zeroNe (e.injective (Subtype.ext (sub_eq_zero.mp h))))⟩
  apply ExtendibilityPaper.Geometry.MicroRecipe.not_nullhomotopic_id_sphere (F:=V)
  refine ⟨target,⟨{ toFun := project, continuous_toFun := cproj, map_zero_left := ?_, map_one_left := ?_ }⟩⟩
  · intro s
    have z : path (0,s) = v s := by apply Subtype.ext; simp [path]
    apply Subtype.ext
    change NormedSpace.normalize ((e (path (0,s))).val - b) = s.val
    rw [z,show e (v s) = probe s from e.apply_symm_apply _]
    change NormedSpace.normalize ((b + δ • s.val) - b) = s.val
    rw [add_sub_cancel_left,NormedSpace.normalize_smul_of_pos pos,NormedSpace.normalize_eq_self_of_norm_eq_one s.property]
  · intro s
    have z : path (1,s) = zeroDisk := by apply Subtype.ext; simp [path,zeroDisk]
    apply Subtype.ext
    change NormedSpace.normalize ((e (path (1,s))).val-b) = _
    rw [z]
    rfl

/-- Every homeomorphism of closed disks of the same finite-dimensional
real normed space preserves the boundary sphere in both directions. -/
theorem disk_homeomorph_rim (e : D ≃ₜ D) (x : D) : ‖x.val‖ = 1 ↔ ‖(e x).val‖ = 1 :=
  ⟨maps_rim e,fun h => by simpa using maps_rim e.symm h⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.disk_homeomorph_rim do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
