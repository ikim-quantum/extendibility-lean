import ExtendibilityPaper.Geometry.TameGrowthAdmissibleBall

/-! A round ball encloses a shallow causal slab while its whole two-radius
enlargement stays below a fixed outer hyperplane. The radius depends only on
the horizontal and vertical dimensionless bounds. -/
noncomputable section
open Set Metric
open scoped RealInnerProductSpace
namespace ExtendibilityPaper.Geometry.TameGrowth

/-- A deliberately coarse radius, with room for the graph's curvature error. -/
def causalRoundFactor (D H : ℝ) : ℝ := 2*D^2 + H^2 + 4

theorem causalRoundFactor_pos (D H : ℝ) : 0 < causalRoundFactor D H := by
  unfold causalRoundFactor
  nlinarith [sq_nonneg D,sq_nonneg H]

theorem causalRoundFactor_vertical (D H : ℝ) : H ≤ causalRoundFactor D H + 1 := by
  unfold causalRoundFactor
  nlinarith [sq_nonneg D,sq_nonneg (H-1/2)]

theorem causalRoundFactor_horizontal (D H : ℝ) : D^2 < causalRoundFactor D H - 1/4 := by
  unfold causalRoundFactor
  nlinarith [sq_nonneg D,sq_nonneg H]

theorem causalRoundFactor_one (D H : ℝ) : 1 < causalRoundFactor D H := by
  unfold causalRoundFactor
  nlinarith [sq_nonneg D,sq_nonneg H]

/-- One dimensionless curvature factor controls the full enlarged branch
and the tangent-plane error of the causal input. -/
def causalRoundCurvatureFactor (D H : ℝ) : ℝ :=
  1024*(causalRoundFactor D H+2)^2

theorem causalRound_scale_pos {D H r R : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R) : 0 < R := by
  have hL := causalRoundFactor_pos D H
  have hC : 0 < causalRoundCurvatureFactor D H := by
    unfold causalRoundCurvatureFactor
    positivity
  exact (mul_pos hC hr).trans_le hscale

theorem causalRound_scale_box {D H r R : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R) :
    (3*causalRoundFactor D H+5)*r ≤ R/32 := by
  have hL := causalRoundFactor_one D H
  have hb : 32*(3*causalRoundFactor D H+5) ≤ causalRoundCurvatureFactor D H := by
    unfold causalRoundCurvatureFactor
    nlinarith [sq_nonneg (causalRoundFactor D H)]
  have h := (mul_le_mul_of_nonneg_right hb hr.le).trans hscale
  nlinarith

/-- The larger cone ball uses radius `(L+6)r`; its full inverse chart
still lies inside the same quantitative box. -/
theorem causalRound_scale_causal_box {D H r R : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R) :
    (3*causalRoundFactor D H+13)*r ≤ R/32 := by
  have hL := causalRoundFactor_one D H
  have hb : 32*(3*causalRoundFactor D H+13) ≤ causalRoundCurvatureFactor D H := by
    unfold causalRoundCurvatureFactor
    nlinarith [sq_nonneg (causalRoundFactor D H)]
  have h := (mul_le_mul_of_nonneg_right hb hr.le).trans hscale
  nlinarith

theorem causalRound_scale_graph {D H r R : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R) : D*r < R/8 := by
  have hL := causalRoundFactor_one D H
  have hD : D ≤ causalRoundFactor D H+1 := by
    unfold causalRoundFactor
    nlinarith [sq_nonneg (D-1/2),sq_nonneg H]
  have hb := causalRound_scale_box hr hscale
  nlinarith [mul_le_mul_of_nonneg_right hD hr.le]

theorem causalRound_scale_horizontal_box {D H r R : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R) : D*r ≤ R/32 := by
  have hL := causalRoundFactor_pos D H
  have hD : D ≤ causalRoundFactor D H+1 := by
    unfold causalRoundFactor
    nlinarith [sq_nonneg (D-1/2),sq_nonneg H]
  have hb := causalRound_scale_box hr hscale
  nlinarith [mul_le_mul_of_nonneg_right hD hr.le]

theorem causalRound_scale_vertical_box {D H r R : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R) : H*r ≤ R/32 := by
  have hL := causalRoundFactor_pos D H
  have hH := causalRoundFactor_vertical D H
  have hb := causalRound_scale_box hr hscale
  nlinarith [mul_le_mul_of_nonneg_right hH hr.le]

theorem causalRound_scale_flat_error {D H r R : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R) :
    (4*(D*r)^2+2*(H*r)*(D*r))/R ≤ r/2 := by
  have hR := causalRound_scale_pos hr hscale
  have hL := causalRoundFactor_one D H
  have hn : 4*D^2+2*H*D ≤ 3*causalRoundFactor D H := by
    unfold causalRoundFactor
    nlinarith [sq_nonneg (D-H),sq_nonneg D,sq_nonneg H]
  have hc : 2*(4*D^2+2*H*D) ≤ causalRoundCurvatureFactor D H := by
    unfold causalRoundCurvatureFactor
    nlinarith [sq_nonneg (causalRoundFactor D H)]
  have h := mul_le_mul_of_nonneg_right hscale hr.le
  have h' := mul_le_mul_of_nonneg_right hc (sq_nonneg r)
  rw [div_le_iff₀ hR]
  nlinarith

theorem causalRound_scale_enlarged_height_error {D H r R : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R) :
    4*(2*(causalRoundFactor D H+2)*r)^2/R ≤ r/2 := by
  have hR := causalRound_scale_pos hr hscale
  have h := mul_le_mul_of_nonneg_right hscale hr.le
  rw [div_le_iff₀ hR]
  unfold causalRoundCurvatureFactor at h
  nlinarith [sq_nonneg ((causalRoundFactor D H+2)*r)]

/-- Small graph height and a normal that stays in the quarter cap turn the
physical top-plane margin into the required strict source-depth margin. -/
theorem source_height_lt_two_mul_of_physical_height_lt
    {a b t r : ℝ} (hr : 0 < r) (ha : |a| ≤ r/2) (hb : 15/16 ≤ b)
    (hphysical : a+t*b < r) : t < 2*r := by
  by_cases ht : t < 0
  · linarith
  · have htb := mul_le_mul_of_nonneg_left hb (le_of_not_gt ht)
    have halo := (abs_le.mp ha).1
    nlinarith

section Euclidean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Center of the round enclosure, shifted inward along the base normal. -/
def causalRoundCenter (base normal : E) (D H r : ℝ) : E :=
  base - ((causalRoundFactor D H + 1)*r) • normal

/-- Any horizontally bounded slab below height `-3r/2` lies strictly inside
the constructed round ball. The extra half-radius allows curvature error
when the original source base lies below height `-2r`. -/
theorem causal_slab_mem_round_ball
    (base normal v : E) (hn : ‖normal‖ = 1) (hvorth : inner ℝ v normal = 0)
    {D H r h : ℝ} (hD : 0 ≤ D) (hr : 0 < r)
    (hv : ‖v‖ ≤ D*r) (hlo : -H*r ≤ h) (hhi : h ≤ -(3/2)*r) :
    base + v + h • normal ∈
      ball (causalRoundCenter base normal D H r) (causalRoundFactor D H*r) := by
  let L := causalRoundFactor D H
  have hL : 1 < L := causalRoundFactor_one D H
  have hLH : H ≤ L+1 := causalRoundFactor_vertical D H
  have hLD : D^2 < L-1/4 := causalRoundFactor_horizontal D H
  have htlo : 0 ≤ h+(L+1)*r := by nlinarith [mul_le_mul_of_nonneg_right hLH hr.le]
  have hthi : h+(L+1)*r ≤ (L-1/2)*r := by linarith
  have hthi0 : 0 ≤ (L-1/2)*r := mul_nonneg (by linarith) hr.le
  have hvsq : ‖v‖^2 ≤ (D*r)^2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD hr.le)).mpr hv
  have htsq : (h+(L+1)*r)^2 ≤ ((L-1/2)*r)^2 :=
    (sq_le_sq₀ htlo hthi0).mpr hthi
  have hgap : (D*r)^2 + ((L-1/2)*r)^2 < (L*r)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hLD) (sq_pos_of_pos hr)]
  have hnorm : ‖v + (h+(L+1)*r) • normal‖^2 = ‖v‖^2 + (h+(L+1)*r)^2 := by
    simp only [norm_add_sq_real,inner_smul_right,hvorth,mul_zero,add_zero,
      norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs]
  have hnormlt : ‖v + (h+(L+1)*r) • normal‖ < L*r := by
    have hrad : 0 < L*r := mul_pos (by linarith) hr
    nlinarith
  change dist (base+v+h • normal) (base-((L+1)*r) • normal) < L*r
  rw [dist_eq_norm]
  convert hnormlt using 1 <;> congr 1 <;> module

/-- The enclosure tolerates a half-radius geometric error from replacing
normal graph coordinates by their tangent-plane approximation. -/
theorem causal_perturbed_slab_mem_round_ball
    (base normal v error : E) (hn : ‖normal‖ = 1) (hvorth : inner ℝ v normal = 0)
    {D H r h : ℝ} (hD : 0 ≤ D) (hr : 0 < r)
    (hv : ‖v‖ ≤ D*r) (hlo : -H*r ≤ h) (hhi : h ≤ -2*r)
    (herror : ‖error‖ ≤ r/2) :
    base + v + h • normal + error ∈
      ball (causalRoundCenter base normal D H r) (causalRoundFactor D H*r) := by
  let L := causalRoundFactor D H
  have hL : 1 < L := causalRoundFactor_one D H
  have hLH : H ≤ L+1 := causalRoundFactor_vertical D H
  have hLD : D^2 < L-3/4 := by
    dsimp [L,causalRoundFactor]
    nlinarith [sq_nonneg D,sq_nonneg H]
  have htlo : 0 ≤ h+(L+1)*r := by nlinarith [mul_le_mul_of_nonneg_right hLH hr.le]
  have hthi : h+(L+1)*r ≤ (L-1)*r := by linarith
  have hthi0 : 0 ≤ (L-1)*r := mul_nonneg (by linarith) hr.le
  have hvsq : ‖v‖^2 ≤ (D*r)^2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD hr.le)).mpr hv
  have htsq : (h+(L+1)*r)^2 ≤ ((L-1)*r)^2 := (sq_le_sq₀ htlo hthi0).mpr hthi
  have hgap : (D*r)^2 + ((L-1)*r)^2 < ((L-1/2)*r)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hLD) (sq_pos_of_pos hr)]
  have hnorm : ‖v + (h+(L+1)*r) • normal‖^2 = ‖v‖^2 + (h+(L+1)*r)^2 := by
    simp only [norm_add_sq_real,inner_smul_right,hvorth,mul_zero,add_zero,
      norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs]
  have hnormlt : ‖v + (h+(L+1)*r) • normal‖ < (L-1/2)*r := by
    have hrad : 0 < (L-1/2)*r := mul_pos (by linarith) hr
    nlinarith
  have heq : base+v+h • normal+error-causalRoundCenter base normal D H r =
      (v+(h+(L+1)*r) • normal)+error := by dsimp [causalRoundCenter,L]; module
  rw [mem_ball,dist_eq_norm,heq]
  calc
    ‖(v+(h+(L+1)*r) • normal)+error‖ ≤ ‖v+(h+(L+1)*r) • normal‖+‖error‖ := norm_add_le _ _
    _ < (L-1/2)*r+r/2 := add_lt_add_of_lt_of_le hnormlt herror
    _ = causalRoundFactor D H*r := by dsimp [L]; ring

/-- The whole cone extends through the gate strip to height `7r/2`.
Six extra radii suffice around the same inward-shifted center. -/
theorem causal_perturbed_cone_mem_round_ball
    (base normal v error : E) (hn : ‖normal‖ = 1) (hvorth : inner ℝ v normal = 0)
    {D H r h : ℝ} (hD : 0 ≤ D) (hr : 0 < r)
    (hv : ‖v‖ ≤ D*r) (hlo : -H*r ≤ h) (hhi : h ≤ (7/2)*r)
    (herror : ‖error‖ ≤ r/2) :
    base + v + h • normal + error ∈ ball
      (causalRoundCenter base normal D H r) ((causalRoundFactor D H+6)*r) := by
  let L := causalRoundFactor D H
  have hL : 1 < L := causalRoundFactor_one D H
  have hLH : H ≤ L+1 := causalRoundFactor_vertical D H
  have hLD : D^2 < 2*L+10 := by
    dsimp [L,causalRoundFactor]
    nlinarith [sq_nonneg D,sq_nonneg H]
  have htlo : 0 ≤ h+(L+1)*r := by nlinarith [mul_le_mul_of_nonneg_right hLH hr.le]
  have hthi : h+(L+1)*r ≤ (L+9/2)*r := by linarith
  have hvsq : ‖v‖^2 ≤ (D*r)^2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD hr.le)).mpr hv
  have htsq : (h+(L+1)*r)^2 ≤ ((L+9/2)*r)^2 :=
    (sq_le_sq₀ htlo (mul_nonneg (by linarith) hr.le)).mpr hthi
  have hgap : (D*r)^2 + ((L+9/2)*r)^2 < ((L+11/2)*r)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hLD) (sq_pos_of_pos hr)]
  have hnorm : ‖v + (h+(L+1)*r) • normal‖^2 = ‖v‖^2 + (h+(L+1)*r)^2 := by
    simp only [norm_add_sq_real,inner_smul_right,hvorth,mul_zero,add_zero,
      norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs]
  have hnormlt : ‖v + (h+(L+1)*r) • normal‖ < (L+11/2)*r := by
    have hrad : 0 < (L+11/2)*r := mul_pos (by linarith) hr
    nlinarith
  have heq : base+v+h • normal+error-causalRoundCenter base normal D H r =
      (v+(h+(L+1)*r) • normal)+error := by dsimp [causalRoundCenter,L]; module
  rw [mem_ball,dist_eq_norm,heq]
  calc
    ‖(v+(h+(L+1)*r) • normal)+error‖ ≤ ‖v+(h+(L+1)*r) • normal‖+‖error‖ := norm_add_le _ _
    _ < (L+11/2)*r+r/2 := add_lt_add_of_lt_of_le hnormlt herror
    _ = (causalRoundFactor D H+6)*r := by dsimp [L]; ring

/-- The enlarged physical ball has strict top height below `r`. -/
theorem enlarged_round_ball_height_lt
    (base normal : E) (hn : ‖normal‖ = 1)
    {D H r : ℝ} {z : E}
    (hz : z ∈ ball (causalRoundCenter base normal D H r)
      ((causalRoundFactor D H+2)*r)) :
    inner ℝ normal (z-base) < r := by
  let L := causalRoundFactor D H
  let center := causalRoundCenter base normal D H r
  have hi : inner ℝ normal (z-center) < (L+2)*r := by
    have hb := real_inner_le_norm normal (z-center)
    rw [hn,one_mul] at hb
    exact hb.trans_lt (by simpa only [mem_ball,dist_eq_norm,center,L] using hz)
  have he : inner ℝ normal (z-base) = inner ℝ normal (z-center) - (L+1)*r := by
    have hv : z-base = (z-center) - ((L+1)*r) • normal := by dsimp [center,causalRoundCenter,L]; module
    rw [hv,inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,mul_one]
  rw [he]
  linarith

/-- A full open two-radius physical neighborhood of the enclosure lies in
the enlarged ball used for its outer witness. -/
theorem round_ball_two_radius_enlargement
    (base normal : E) {D H r : ℝ} {z w : E}
    (hw : w ∈ ball (causalRoundCenter base normal D H r) (causalRoundFactor D H*r))
    (hzw : dist z w < 2*r) :
    z ∈ ball (causalRoundCenter base normal D H r) ((causalRoundFactor D H+2)*r) := by
  calc
    dist z (causalRoundCenter base normal D H r) ≤ dist z w +
      dist w (causalRoundCenter base normal D H r) := dist_triangle _ _ _
    _ < 2*r + causalRoundFactor D H*r := add_lt_add hzw hw
    _ = (causalRoundFactor D H+2)*r := by ring

end Euclidean
end ExtendibilityPaper.Geometry.TameGrowth
