import ExtendibilityPaper.SectionNine.BridgeCapReferenceLens

/-! A topological change of parameter on one attaching disk extends over its
filled end. The disk map only needs to preserve its rim. In particular the
two ends of a product handle may carry independently parametrized faces. -/
noncomputable section
open Set Metric Function Topology Filter
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "D" => RoundBall.Source m
local notation "B" => RoundBall.Source (m+1)

private theorem height_zero_iff (x : D) : height x.val = 0 ↔ ‖x.val‖ = 1 := by
  unfold height
  rw [div_eq_zero_iff]
  constructor
  · rintro (h|h)
    · nlinarith [norm_nonneg x.val, sq_nonneg (‖x.val‖-1)]
    · nlinarith [sq_nonneg ‖x.val‖]
  · intro h
    left
    simp [h]

/-- Move the base of a lens, retaining the relative position within each
nondegenerate interval fiber. Both extremal faces are retained. -/
private def moveFiber (u : D ≃ₜ D) (p : Lens m) : Lens m :=
  ⟨(p.val.1 / (2 * height p.val.2.val) * (2 * height (u p.val.2).val),u p.val.2),by
    have lo := p.property.1
    have hi := p.property.2
    have h := height_nonneg p.val.2
    have k := height_nonneg (u p.val.2)
    refine ⟨by positivity,?_⟩
    have ratio : p.val.1 / (2 * height p.val.2.val) ≤ 1 := by
      rcases h.eq_or_lt with z|z
      · rw [←z]
        norm_num
      · exact (div_le_one (by positivity)).mpr hi
    exact (mul_le_mul_of_nonneg_right ratio (by positivity)).trans (by simp)⟩

private theorem moveFiber_continuous (u : D ≃ₜ D)
    (rim : ∀ x : D, ‖x.val‖ = 1 ↔ ‖(u x).val‖ = 1) : Continuous (moveFiber u) := by
  let base : Lens m → D := fun p => p.val.2
  have cbase : Continuous base := continuous_snd.comp continuous_subtype_val
  have top : Continuous (fun p : Lens m => 2 * height (u (base p)).val) :=
    continuous_const.mul (continuous_height.comp (continuous_subtype_val.comp (u.continuous.comp cbase)))
  apply Continuous.subtype_mk
  apply Continuous.prodMk _ (u.continuous.comp cbase)
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hz : height p.val.2.val = 0
  · have zero : height (u (base p)).val = 0 :=
      (height_zero_iff _).mpr ((rim _).mp ((height_zero_iff _).mp hz))
    have topZero : Tendsto (fun q => 2 * height (u (base q)).val) (𝓝 p) (𝓝 0) := by
      have lim := (top.continuousAt (x:=p)).tendsto
      simpa only [zero,mul_zero] using lim
    have eq : (moveFiber u p).val.1 = 0 := by simp [moveFiber,hz]
    change Tendsto (fun q => (moveFiber u q).val.1) (𝓝 p) (𝓝 ((moveFiber u p).val.1))
    rw [eq]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds topZero
      (fun q => (moveFiber u q).property.1) (fun q => (moveFiber u q).property.2)
  · have bottom : Continuous (fun q : Lens m => 2 * height (base q).val) :=
      continuous_const.mul (continuous_height.comp (continuous_subtype_val.comp cbase))
    exact (((continuous_fst.comp continuous_subtype_val).continuousAt.div bottom.continuousAt
      (mul_ne_zero (by norm_num) hz)).mul top.continuousAt)

private theorem moveFiber_inverse (u : D ≃ₜ D)
    (rim : ∀ x : D, ‖x.val‖ = 1 ↔ ‖(u x).val‖ = 1) (p : Lens m) :
    moveFiber u.symm (moveFiber u p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · change (_ / _ * _ / _ * (2 * height (u.symm (u p.val.2)).val)) = p.val.1
    rw [u.symm_apply_apply]
    by_cases hz : height p.val.2.val = 0
    · have hi := p.property.2
      have lo := p.property.1
      rw [hz] at hi
      simp [moveFiber,hz,show p.val.1 = 0 by linarith]
    · have nz : height (u p.val.2).val ≠ 0 := fun h =>
        hz ((height_zero_iff _).mpr ((rim _).mpr ((height_zero_iff _).mp h)))
      dsimp [moveFiber]
      field_simp
  · exact u.symm_apply_apply _

def lensFaceHomeomorph (u : D ≃ₜ D)
    (rim : ∀ x : D, ‖x.val‖ = 1 ↔ ‖(u x).val‖ = 1) : Lens m ≃ₜ Lens m :=
  let back (x : D) : ‖x.val‖ = 1 ↔ ‖(u.symm x).val‖ = 1 := by
    simpa using (rim (u.symm x)).symm
  { toFun := moveFiber u
    invFun := moveFiber u.symm
    left_inv := moveFiber_inverse u rim
    right_inv := moveFiber_inverse u.symm back
    continuous_toFun := moveFiber_continuous u rim
    continuous_invFun := moveFiber_continuous u.symm back }

theorem lensFaceHomeomorph_base (u : D ≃ₜ D) (rim) (x : D) :
    lensFaceHomeomorph u rim (basePoint x) = basePoint (u x) := by
  apply Subtype.ext
  exact Prod.ext (by change 0 / _ * _ = 0; simp) rfl

private def onLensFace (v : Lens m) : Prop :=
  v.val.1 = 0 ∨ v.val.1 = 2 * height v.val.2.val

private theorem moveFiber_face (u : D ≃ₜ D) {p : Lens m} (h : onLensFace p) :
    onLensFace (moveFiber u p) := by
  rcases h with h|h
  · left
    change p.val.1 / _ * _ = 0
    simp [h]
  · by_cases z : height p.val.2.val = 0
    · left
      change p.val.1 / _ * _ = 0
      simp [z]
    · right
      change p.val.1 / (2 * height p.val.2.val) * _ = _
      rw [h,div_self (mul_ne_zero (by norm_num) z),one_mul]
      rfl

/-- Any rim-preserving homeomorphism of the attaching disk extends to a
homeomorphism of the whole filled end, agreeing pointwise in the given
hemisphere parameter. -/
theorem extend_round_face_homeomorph (pole : RoundBall.Boundary (m+1))
    (u : D ≃ₜ D) (rim : ∀ x : D, ‖x.val‖ = 1 ↔ ‖(u x).val‖ = 1) :
    ∃ e : B ≃ₜ B, (∀ x : D, e (RoundBall.boundaryInclusion _ (roundFace pole x)) =
      RoundBall.boundaryInclusion _ (roundFace pole (u x))) ∧ ∀ z : B, ‖z.val‖=1 ↔ ‖(e z).val‖=1 := by
  obtain ⟨L,base,faces⟩ := reference_cap_lens_faces pole
  refine ⟨(L.symm.trans (lensFaceHomeomorph u rim)).trans L,fun x => ?_,fun z => ?_⟩
  · rw [←base,←base]
    change L (lensFaceHomeomorph u rim (L.symm (L (basePoint x)))) = _
    rw [L.symm_apply_apply,lensFaceHomeomorph_base]
  · obtain ⟨v,rfl⟩ := L.surjective z
    change ‖(L v).val‖=1 ↔ ‖(L (lensFaceHomeomorph u rim (L.symm (L v)))).val‖=1
    rw [L.symm_apply_apply,faces,faces]
    change onLensFace v ↔ onLensFace (moveFiber u v)
    constructor
    · exact moveFiber_face u
    · intro h
      exact moveFiber_inverse u rim v ▸ moveFiber_face u.symm h

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.extend_round_face_homeomorph do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
