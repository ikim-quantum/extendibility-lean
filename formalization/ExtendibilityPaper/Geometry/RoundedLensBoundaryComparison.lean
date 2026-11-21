import ExtendibilityPaper.Geometry.SmoothedRoundedLensTopology
import ExtendibilityPaper.Geometry.SmoothedRoundedLensComparison

/-! Quantitative comparison of the actual upper and lower rounded boundaries
with the original sheets. Unlike proximity to the filled lens, these estimates
retain the chosen hemisphere, including the vertical part over the rim. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
namespace ExtendibilityPaper.Geometry

private theorem boundary_upper_height {η b s l u y δ : ℝ} (hη : 0 < η)
    (hb : 4*η ≤ b) (hδ : 0 ≤ δ) (hmid : (l+u)/2 ≤ y)
    (hgap : s=0 → u-l ≤ δ)
    (hz : smoothMaximum η s (smoothMaximum η (l-b-y) (y-u-b)) = 0) :
    |y-u| ≤ b+δ/2 := by
  have houter := max_le_smoothMaximum hη s (smoothMaximum η (l-b-y) (y-u-b))
  rw [hz] at houter
  have hs : s ≤ 0 := (le_max_left _ _).trans houter
  have hi0 : smoothMaximum η (l-b-y) (y-u-b) ≤ 0 := (le_max_right _ _).trans houter
  have hcaps := max_le_smoothMaximum hη (l-b-y) (y-u-b)
  have hup : y-u ≤ b := by linarith [(le_max_right _ _).trans (hcaps.trans hi0)]
  apply abs_le.mpr
  refine ⟨?_, by linarith⟩
  rcases hs.lt_or_eq with hs | hs
  · have ht : smoothMaximum η s (smoothMaximumZeroThreshold η hη s)=0 := by
      simpa only [smoothMaximumZeroThreshold, min_eq_left hs.le] using
        smoothMaximumZeroProfile_spec hη (⟨s,hs.le⟩ : Iic (0:ℝ))
    have he := smoothMaximum_zero_unique_of_neg hη hs hz ht
    have hlo : -η ≤ smoothMaximum η (l-b-y) (y-u-b) := by
      rw [he]
      exact (smoothMaximumZeroThreshold_mem hη s).1
    have hmax := smoothMaximum_le_max_add hη (l-b-y) (y-u-b)
    rw [max_eq_right (by linarith : l-b-y ≤ y-u-b)] at hmax
    linarith
  · have hg := hgap hs
    linarith

private theorem boundary_lower_height {η b s l u y δ : ℝ} (hη : 0 < η)
    (hb : 4*η ≤ b) (hδ : 0 ≤ δ) (hmid : y ≤ (l+u)/2)
    (hgap : s=0 → u-l ≤ δ)
    (hz : smoothMaximum η s (smoothMaximum η (l-b-y) (y-u-b)) = 0) :
    |y-l| ≤ b+δ/2 := by
  have hh := boundary_upper_height (s := s) (l := -u) (u := -l) (y := -y)
    hη hb hδ (by linarith) (fun hs => by linarith [hgap hs])
  have he : smoothMaximum η (-u-b-(-y)) (-y-(-l)-b) =
      smoothMaximum η (l-b-y) (y-u-b) := by
    rw [smoothMaximum_symm hη]
    congr 1 <;> ring
  have hz' : smoothMaximum η s (smoothMaximum η (-u-b-(-y)) (-y-(-l)-b)) = 0 := by
    rw [he]; exact hz
  have hh' := hh hz'
  simpa only [show -y-(-l)=-(y-l) by ring, abs_neg] using hh'

private theorem pair_dist_le_sum {E : Type*} [NormedAddCommGroup E]
    (x z : E) (y t : ℝ) :
    dist (WithLp.toLp 2 (x,y)) (WithLp.toLp 2 (z,t)) ≤ dist x z+|y-t| := by
  rw [dist_eq_norm, ← WithLp.toLp_sub, Prod.mk_sub_mk]
  have hh := norm_add_le (WithLp.toLp 2 (x-z,(0:ℝ))) (WithLp.toLp 2 ((0:E),y-t))
  simpa only [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add,
    WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, Real.norm_eq_abs, dist_eq_norm] using hh

variable {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
variable {f g : Ambient d → Ambient d × ℝ}
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))

include hfg in
private theorem boundary_gap_at_base (x : Ambient d)
    (hs : smoothedLensSide d ρ hρ f hf (smoothedSheetBase d ρ f x)=0) :
    smoothedSheetHeight d ρ g hg (smoothedSheetBase d ρ f x)-
      smoothedSheetHeight d ρ f hf (smoothedSheetBase d ρ f x) ≤ 3*ρ := by
  rw [smoothedLensSide_apply_base] at hs
  have hx : ‖x‖=1 := by nlinarith [norm_nonneg x]
  have hh := smoothedSheetHeight_boundary_gap hρ hf hg hfg hx
  rw [Real.dist_eq] at hh
  linarith [(abs_le.mp hh).1]

include hρ hf in
private theorem height_error_at_base (k : Ambient d → Ambient d × ℝ)
    (hk : LipschitzOnWith (1/2) (fun x => k x-(x,0)) (closedBall (0:Ambient d) 1)) (x : Ambient d) :
    dist (smoothedSheetHeight d ρ k hk (smoothedSheetBase d ρ f x))
      (diskSheetGraphHeight k hk (diskSheetBase f x)) ≤ 3*ρ/2 := by
  have hz := smoothNearIdentityAtScale_error d hρ (diskSheetBase_lipschitz_deviation hf) x
  change dist (smoothedSheetBase d ρ f x) (diskSheetBase f x) ≤ ρ/2 at hz
  have h1 := (smoothedSheetHeight_spec d hρ k hk).2.2.1 (smoothedSheetBase d ρ f x)
  have h2 := (diskSheetGraphHeight_lipschitz k hk).dist_le_mul
    (smoothedSheetBase d ρ f x) (diskSheetBase f x)
  norm_num only [NNReal.coe_one, one_mul] at h2
  have ht := dist_triangle (smoothedSheetHeight d ρ k hk (smoothedSheetBase d ρ f x))
    (diskSheetGraphHeight k hk (smoothedSheetBase d ρ f x))
    (diskSheetGraphHeight k hk (diskSheetBase f x))
  linarith

include hfg

/-- Every upper boundary point is close to the original upper sheet over the
same original base parameter. This includes the vertical side of the lens. -/
theorem smoothedRoundedLens_upper_boundary_near_sheet {η b : ℝ}
    (hη : 0 < η) (hb : 4*η ≤ b) (x : Ambient d) (y : ℝ)
    (hz : smoothedRoundedLensFunction d ρ hρ f g hf hg η b
      (WithLp.toLp 2 (smoothedSheetBase d ρ f x,y))=0)
    (hmid : (smoothedSheetHeight d ρ f hf (smoothedSheetBase d ρ f x)+
      smoothedSheetHeight d ρ g hg (smoothedSheetBase d ρ f x))/2 ≤ y) :
    dist (WithLp.toLp 2 (smoothedSheetBase d ρ f x,y))
      (WithLp.toLp 2 (diskSheetBase f x,diskSheetGraphHeight g hg (diskSheetBase f x))) ≤ b+4*ρ := by
  have hy := boundary_upper_height hη hb (by positivity : 0≤3*ρ) hmid
    (boundary_gap_at_base hρ hf hg hfg x) hz
  have hh := height_error_at_base hρ hf g hg x
  have ht := dist_triangle y (smoothedSheetHeight d ρ g hg (smoothedSheetBase d ρ f x))
    (diskSheetGraphHeight g hg (diskSheetBase f x))
  rw [Real.dist_eq, Real.dist_eq] at ht
  have hbase := smoothNearIdentityAtScale_error d hρ (diskSheetBase_lipschitz_deviation hf) x
  change dist (smoothedSheetBase d ρ f x) (diskSheetBase f x) ≤ ρ/2 at hbase
  apply (pair_dist_le_sum _ _ _ _).trans
  linarith

theorem smoothedRoundedLens_lower_boundary_near_sheet {η b : ℝ}
    (hη : 0 < η) (hb : 4*η ≤ b) (x : Ambient d) (y : ℝ)
    (hz : smoothedRoundedLensFunction d ρ hρ f g hf hg η b
      (WithLp.toLp 2 (smoothedSheetBase d ρ f x,y))=0)
    (hmid : y ≤ (smoothedSheetHeight d ρ f hf (smoothedSheetBase d ρ f x)+
      smoothedSheetHeight d ρ g hg (smoothedSheetBase d ρ f x))/2) :
    dist (WithLp.toLp 2 (smoothedSheetBase d ρ f x,y))
      (WithLp.toLp 2 (diskSheetBase f x,diskSheetGraphHeight f hf (diskSheetBase f x))) ≤ b+4*ρ := by
  have hy := boundary_lower_height hη hb (by positivity : 0≤3*ρ) hmid
    (boundary_gap_at_base hρ hf hg hfg x) hz
  have hh := height_error_at_base hρ hf f hf x
  have ht := dist_triangle y (smoothedSheetHeight d ρ f hf (smoothedSheetBase d ρ f x))
    (diskSheetGraphHeight f hf (diskSheetBase f x))
  rw [Real.dist_eq, Real.dist_eq] at ht
  have hbase := smoothNearIdentityAtScale_error d hρ (diskSheetBase_lipschitz_deviation hf) x
  change dist (smoothedSheetBase d ρ f x) (diskSheetBase f x) ≤ ρ/2 at hbase
  apply (pair_dist_le_sum _ _ _ _).trans
  linarith

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.smoothedRoundedLens_upper_boundary_near_sheet,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLens_lower_boundary_near_sheet] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
