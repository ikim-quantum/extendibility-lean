import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostOuterBoundary
import ExtendibilityPaper.Geometry.UnitBallProjection

/-! Continuous radial retraction of each original native host piece. The
upper and lower labels are retained; exterior points land in the canonical
shared outer sphere. This is a retraction, not a physical embedding: the
completion construction also records the signed excess radius. -/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry

section Clamp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial clamp to the closed ball, with an everywhere continuous formula. -/
def radialBallClamp (c : E) (L : ℝ) (x : E) : E :=
  c + L • unitBallProjection (L⁻¹ • (x-c))

theorem continuous_radialBallClamp (c : E) (L : ℝ) : Continuous (radialBallClamp c L) :=
  continuous_const.add ((lipschitz_unitBallProjection.continuous.comp
    (continuous_const.smul (continuous_id.sub continuous_const))).const_smul L)

theorem radialBallClamp_eq_self (c : E) {L : ℝ} (hL : 0 < L) {x : E}
    (hx : dist x c ≤ L) : radialBallClamp c L x = x := by
  have hn : ‖L⁻¹ • (x-c)‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL)]
    rw [← div_eq_inv_mul,div_le_one hL]
    simpa only [dist_eq_norm] using hx
  rw [radialBallClamp,unitBallProjection_eq_self hn,smul_smul,mul_inv_cancel₀ hL.ne',one_smul]
  exact add_sub_cancel _ _

theorem radialBallClamp_dist_le (c : E) {L : ℝ} (hL : 0 < L) (x : E) :
    dist (radialBallClamp c L x) c ≤ L := by
  rw [radialBallClamp,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_pos hL]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (norm_unitBallProjection_le (L⁻¹ • (x-c))) hL.le

theorem radialBallClamp_mem_sphere (c : E) {L : ℝ} (hL : 0 < L) {x : E}
    (hx : L ≤ dist x c) : radialBallClamp c L x ∈ sphere c L := by
  have hn : 1 ≤ ‖L⁻¹ • (x-c)‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL)]
    rw [← div_eq_inv_mul,one_le_div hL]
    simpa only [dist_eq_norm] using hx
  change dist (radialBallClamp c L x) c = L
  rw [radialBallClamp,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_pos hL,norm_unitBallProjection_eq_one hn,mul_one]

theorem radialBallClamp_eq_radial (c : E) {L : ℝ} (hL : 0 < L) {x : E}
    (hx : L ≤ dist x c) :
    radialBallClamp c L x = c + (L / dist x c) • (x-c) := by
  have hn : 1 ≤ ‖L⁻¹ • (x-c)‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL)]
    rw [← div_eq_inv_mul,one_le_div hL]
    simpa only [dist_eq_norm] using hx
  rw [radialBallClamp,unitBallProjection_eq_normalized hn,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL),smul_smul,smul_smul,dist_eq_norm]
  congr 2
  field_simp

/-- A hole strictly inside the old outer sphere is not entered by the clamp. -/
theorem radialBallClamp_mem_exterior (c : E) {L T : ℝ} (hL : 0 < L)
    {H : Set E} (hH : H ⊆ ball c L) {x : E}
    (hx : x ∈ closedBall c T \ interior H) :
    radialBallClamp c L x ∈ closedBall c L \ interior H := by
  refine ⟨radialBallClamp_dist_le c hL x, ?_⟩
  by_cases hi : dist x c ≤ L
  · rw [radialBallClamp_eq_self c hL hi]
    exact hx.2
  · intro hmem
    have hs := radialBallClamp_mem_sphere c hL (le_of_not_ge hi)
    exact (ne_of_lt (hH (interior_subset hmem))) hs

end Clamp

namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {a L T : ℝ} (ha : 0 < a) (hL : 0 < L)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter L)

/-- Upper native piece at arbitrary radius T, retracted into the original
upper piece at L; its copy label is not inferred from physical position. -/
def regularCompatibleClampLeft
    (x : F.regularCompatibleLeftPiece i (closedBall F.outerBallCenter T) a ha) :
    F.regularCompatibleLeftPiece i (closedBall F.outerBallCenter L) a ha :=
  ⟨radialBallClamp F.outerBallCenter L x.val,
    radialBallClamp_mem_exterior F.outerBallCenter hL
      (F.regularCompatibleUpperHole_subset_outerBall i ha hcover) x.property⟩

/-- Symmetric retraction retaining the original lower label. -/
def regularCompatibleClampRight
    (x : F.regularCompatibleRightPiece i (closedBall F.outerBallCenter T) a ha) :
    F.regularCompatibleRightPiece i (closedBall F.outerBallCenter L) a ha :=
  ⟨radialBallClamp F.outerBallCenter L x.val,
    radialBallClamp_mem_exterior F.outerBallCenter hL
      (F.regularCompatibleLowerHole_subset_outerBall i ha hcover) x.property⟩

theorem continuous_regularCompatibleClampLeft :
    Continuous (F.regularCompatibleClampLeft i (T := T) ha hL hcover) :=
  ((continuous_radialBallClamp F.outerBallCenter L).comp continuous_subtype_val).subtype_mk _

theorem continuous_regularCompatibleClampRight :
    Continuous (F.regularCompatibleClampRight i (T := T) ha hL hcover) :=
  ((continuous_radialBallClamp F.outerBallCenter L).comp continuous_subtype_val).subtype_mk _

/-- As soon as the old sphere is reached, the retracted upper copy is the
canonical shared boundary occurrence. -/
theorem regularCompatibleClampLeft_eq_outerOccurrence
    (x : F.regularCompatibleLeftPiece i (closedBall F.outerBallCenter T) a ha)
    (hx : L ≤ dist x.val F.outerBallCenter) :
    DoubledCompactSource.left _ _ _ (F.regularCompatibleClampLeft i ha hL hcover x) =
      F.regularCompatibleOuterOccurrence i ha hcover
        ⟨radialBallClamp F.outerBallCenter L x.val,
          radialBallClamp_mem_sphere F.outerBallCenter hL hx⟩ := rfl

theorem regularCompatibleClampRight_eq_outerOccurrence
    (x : F.regularCompatibleRightPiece i (closedBall F.outerBallCenter T) a ha)
    (hx : L ≤ dist x.val F.outerBallCenter) :
    DoubledCompactSource.right _ _ _ (F.regularCompatibleClampRight i ha hL hcover x) =
      F.regularCompatibleOuterOccurrence i ha hcover
        ⟨radialBallClamp F.outerBallCenter L x.val,
          radialBallClamp_mem_sphere F.outerBallCenter hL hx⟩ :=
  (F.regularCompatibleOuterOccurrence_eq_right i ha hcover
    ⟨radialBallClamp F.outerBallCenter L x.val,
      radialBallClamp_mem_sphere F.outerBallCenter hL hx⟩).symm

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.continuous_radialBallClamp,
    ``ExtendibilityPaper.Geometry.radialBallClamp_eq_self,
    ``ExtendibilityPaper.Geometry.radialBallClamp_mem_sphere,
    ``ExtendibilityPaper.Geometry.radialBallClamp_eq_radial,
    ``ExtendibilityPaper.Geometry.radialBallClamp_mem_exterior,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleClampLeft,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleClampRight,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_regularCompatibleClampLeft,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_regularCompatibleClampRight,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleClampLeft_eq_outerOccurrence,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleClampRight_eq_outerOccurrence] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
