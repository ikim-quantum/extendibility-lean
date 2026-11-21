import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostClamp

/-! The radial clamp together with its signed excess radius retains every
physical point. These are coordinates for the original ball plus its outward
completion collar, including the seam at the original sphere.
-/
noncomputable section
open Set Metric
namespace ExtendibilityPaper.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def radialBallDepth (c : E) (L : ℝ) (x : E) : ℝ := min 0 (L-dist x c)

omit [InnerProductSpace ℝ E] in
theorem continuous_radialBallDepth (c : E) (L : ℝ) :
    Continuous (radialBallDepth c L) :=
  continuous_const.min (continuous_const.sub (continuous_id.dist continuous_const))

omit [InnerProductSpace ℝ E] in
theorem radialBallDepth_mem {c : E} {L w : ℝ} (hw : 0≤w) {x : E}
    (hx : dist x c≤L+w) : radialBallDepth c L x∈Icc (-w) 0 := by
  constructor
  · exact le_min (by linarith) (by linarith)
  · exact min_le_left _ _

theorem radialBallClamp_depth_reconstruct (c : E) {L : ℝ} (hL : 0<L) (x : E) :
    radialBallClamp c L x-radialBallDepth c L x •
      (L⁻¹ • (radialBallClamp c L x-c))=x := by
  by_cases hx : dist x c≤L
  · rw [radialBallClamp_eq_self c hL hx,radialBallDepth,min_eq_left (by linarith),
      zero_smul,sub_zero]
  · have hr : 0<dist x c := hL.trans (lt_of_not_ge hx)
    have hh : L/dist x c-(L-dist x c)*(L⁻¹*(L/dist x c))=1 := by
      field_simp
      ring
    rw [radialBallClamp_eq_radial c hL (le_of_not_ge hx),radialBallDepth,
      min_eq_right (by linarith)]
    calc
      _=c+(L/dist x c-(L-dist x c)*(L⁻¹*(L/dist x c))) • (x-c) := by module
      _=x := by rw [hh,one_smul]; exact add_sub_cancel _ _

/-- Retaining the signed excess radius repairs the clamp's loss of radial
information. Native source labels are handled separately for immersed hosts. -/
theorem radialBallClamp_depth_injective (c : E) {L : ℝ} (hL : 0<L) :
    Function.Injective (fun x : E => (radialBallClamp c L x,radialBallDepth c L x)) := by
  intro x y h
  have hc : radialBallClamp c L x=radialBallClamp c L y := congrArg Prod.fst h
  have hd : radialBallDepth c L x=radialBallDepth c L y := congrArg Prod.snd h
  rw [←radialBallClamp_depth_reconstruct c hL x,←radialBallClamp_depth_reconstruct c hL y,
    hc,hd]

end ExtendibilityPaper.Geometry
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.continuous_radialBallDepth,
      ``ExtendibilityPaper.Geometry.radialBallDepth_mem,
      ``ExtendibilityPaper.Geometry.radialBallClamp_depth_reconstruct,
      ``ExtendibilityPaper.Geometry.radialBallClamp_depth_injective] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
