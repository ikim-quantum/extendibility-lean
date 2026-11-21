import ExtendibilityPaper.Geometry.ConfinedDilationInverseCore

/-! A small round terminal can be enlarged to a prescribed radius by a
genuine supported smooth isotopy. Composing it with the original motion
retains exact closed and open terminal images and joint inverse smoothness.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.ConfinedDilation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable (c : E) {A s : ℝ} (hA : 0<A) (hs : 1≤s)

theorem isotopy_one_image_closedBall :
    isotopy c hA hs 1 '' closedBall c A=closedBall c (s*A) := by
  have hspos : 0<s := zero_lt_one.trans_le hs
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change dist (isotopy c hA hs 1 x) c≤s*A
    rw [isotopy_one_core_dist_center c hA hs hx]
    exact mul_le_mul_of_nonneg_left hx hspos.le
  · intro hy
    refine ⟨(isotopy c hA hs 1).symm y,?_,(isotopy c hA hs 1).apply_symm_apply y⟩
    change dist ((isotopy c hA hs 1).symm y) c≤A
    rw [isotopy_one_symm_core c hA hs hy,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hspos.le),←dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hspos.le)).trans_eq
      (inv_mul_cancel_left₀ hspos.ne' A)

theorem isotopy_one_image_ball :
    isotopy c hA hs 1 '' ball c A=ball c (s*A) := by
  have hspos : 0<s := zero_lt_one.trans_le hs
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change dist (isotopy c hA hs 1 x) c<s*A
    rw [isotopy_one_core_dist_center c hA hs hx.le]
    exact mul_lt_mul_of_pos_left hx hspos
  · intro hy
    refine ⟨(isotopy c hA hs 1).symm y,?_,(isotopy c hA hs 1).apply_symm_apply y⟩
    change dist ((isotopy c hA hs 1).symm y) c<A
    rw [isotopy_one_symm_core c hA hs hy.le,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hspos.le),←dist_eq_norm]
    exact (mul_lt_mul_of_pos_left hy (inv_pos.mpr hspos)).trans_eq
      (inv_mul_cancel_left₀ hspos.ne' A)

variable (H : ℝ→E≃ₘ[ℝ]E)

/-- Simultaneous smooth composition suffices: only the original endpoint
images and support are used, and the middle family is an actual diffeomorphism. -/
def enlargeTerminalFamily (t : ℝ) : E≃ₘ[ℝ]E := (H t).trans (isotopy c hA hs t)

theorem contDiff_enlargeTerminalFamily
    (hH : ContDiff ℝ ∞ (fun p : ℝ×E => H p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ×E => enlargeTerminalFamily c hA hs H p.1 p.2) :=
  (contDiff_isotopy c hA hs).comp (contDiff_fst.prodMk hH)

theorem contDiff_enlargeTerminalFamily_symm
    (hH : ContDiff ℝ ∞ (fun p : ℝ×E => (H p.1).symm p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ×E => (enlargeTerminalFamily c hA hs H p.1).symm p.2) :=
  hH.comp (contDiff_fst.prodMk (contDiff_isotopy_symm c hA hs))

theorem enlargeTerminalFamily_zero (hzero : ∀x, H 0 x=x) (x : E) :
    enlargeTerminalFamily c hA hs H 0 x=x := by
  change isotopy c hA hs 0 (H 0 x)=x
  rw [hzero,isotopy_zero]

theorem enlargeTerminalFamily_fixed {B : ℝ}
    (hfix : ∀t∈Icc (0:ℝ) 1, ∀x, x∉ball c B → H t x=x)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) {x : E} (hx : x∉ball c (max B (2*(s*A)))) :
    enlargeTerminalFamily c hA hs H t x=x := by
  have hd : max B (2*(s*A))≤dist x c := not_lt.mp hx
  change isotopy c hA hs t (H t x)=x
  rw [hfix t ht x (not_lt.mpr ((le_max_left _ _).trans hd))]
  exact isotopy_exterior c hA hs t ((le_max_right _ _).trans hd)

theorem enlargeTerminalFamily_image_closedBall {S : Set E} (hS : H 1 '' S=closedBall c A) :
    enlargeTerminalFamily c hA hs H 1 '' S=closedBall c (s*A) := by
  change (fun x => isotopy c hA hs 1 (H 1 x)) '' S=_
  rw [←image_image (isotopy c hA hs 1) (H 1) S,hS,isotopy_one_image_closedBall]

theorem enlargeTerminalFamily_image_ball {S : Set E} (hS : H 1 '' S=ball c A) :
    enlargeTerminalFamily c hA hs H 1 '' S=ball c (s*A) := by
  change (fun x => isotopy c hA hs 1 (H 1 x)) '' S=_
  rw [←image_image (isotopy c hA hs 1) (H 1) S,hS,isotopy_one_image_ball]

/-- A round terminal of radius r≤Q is changed to EXACTLY Q, with support
inside radius max(B,2Q), chosen before the later outer annulus radius. -/
theorem exists_prescribed_round_terminal {r Q B : ℝ} (hr : 0<r) (hrQ : r≤Q)
    (hH : ContDiff ℝ ∞ (fun p : ℝ×E => H p.1 p.2))
    (hHi : ContDiff ℝ ∞ (fun p : ℝ×E => (H p.1).symm p.2))
    (hzero : ∀x, H 0 x=x)
    (hfix : ∀t∈Icc (0:ℝ) 1, ∀x, x∉ball c B → H t x=x)
    {S U : Set E} (hS : H 1 '' S=closedBall c r) (hU : H 1 '' U=ball c r) :
    ∃K : ℝ→E≃ₘ[ℝ]E,
      ContDiff ℝ ∞ (fun p : ℝ×E => K p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ×E => (K p.1).symm p.2) ∧
      (∀x, K 0 x=x) ∧
      (∀t∈Icc (0:ℝ) 1, ∀x, x∉ball c (max B (2*Q)) → K t x=x) ∧
      K 1 '' S=closedBall c Q ∧ K 1 '' U=ball c Q := by
  have hs : 1≤Q/r := (one_le_div hr).mpr hrQ
  have hscale : Q/r*r=Q := div_mul_cancel₀ Q hr.ne'
  refine ⟨enlargeTerminalFamily c hr hs H,contDiff_enlargeTerminalFamily c hr hs H hH,
    contDiff_enlargeTerminalFamily_symm c hr hs H hHi,enlargeTerminalFamily_zero c hr hs H hzero,
    ?_,?_,?_⟩
  · simpa only [hscale] using enlargeTerminalFamily_fixed c hr hs H hfix
  · simpa only [hscale] using enlargeTerminalFamily_image_closedBall c hr hs H hS
  · simpa only [hscale] using enlargeTerminalFamily_image_ball c hr hs H hU

end ExtendibilityPaper.Geometry.ConfinedDilation
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_one_image_closedBall,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_one_image_ball,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.contDiff_enlargeTerminalFamily,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.contDiff_enlargeTerminalFamily_symm,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.enlargeTerminalFamily_zero,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.enlargeTerminalFamily_fixed,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.enlargeTerminalFamily_image_closedBall,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.enlargeTerminalFamily_image_ball,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.exists_prescribed_round_terminal] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
