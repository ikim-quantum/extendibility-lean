import ExtendibilityPaper.Geometry.SmoothedReplacementConstants
import ExtendibilityPaper.Geometry.RoundedLensBoundaryComparison

/-! Deep points of the literal raw graph lens lie in the strict rounded
sublevel. The argument uses explicit distances to actual sheet points, not
linking degree or an assumed inside certificate. -/
noncomputable section
open Set Metric
open scoped NNReal
namespace ExtendibilityPaper.Geometry

variable {d : ℕ} {f g : Ambient d → Ambient d × ℝ}
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))

def rawSheetUnion (f g : Ambient d → Ambient d × ℝ) : Set (WithLp 2 (Ambient d × ℝ)) :=
  (fun x => WithLp.toLp 2 (f x)) '' closedBall 0 1 ∪
    (fun x => WithLp.toLp 2 (g x)) '' closedBall 0 1

private theorem raw_lower_mem {z : Ambient d}
    (hz : z∈diskSheetBaseHomeomorph f hf '' closedBall 0 1) :
    WithLp.toLp 2 (z,diskSheetGraphHeight f hf z)∈rawSheetUnion f g := by
  obtain ⟨x,hx,rfl⟩ := hz
  apply Or.inl
  refine ⟨x,hx,?_⟩
  change WithLp.toLp 2 (f x)=_
  rw [← diskSheetExtension_agrees f hx,diskSheetExtension_eq_graph f hf]

include hfg in
private theorem raw_upper_mem {z : Ambient d}
    (hz : z∈diskSheetBaseHomeomorph f hf '' closedBall 0 1) :
    WithLp.toLp 2 (z,diskSheetGraphHeight g hg z)∈rawSheetUnion f g := by
  have hz' : z∈diskSheetBaseHomeomorph g hg '' closedBall 0 1 := by
    rwa [← diskSheetBaseHomeomorph_image_closedBall_eq hf hg hfg]
  obtain ⟨x,hx,rfl⟩ := hz'
  apply Or.inr
  refine ⟨x,hx,?_⟩
  change WithLp.toLp 2 (g x)=_
  rw [← diskSheetExtension_agrees g hx,diskSheetExtension_eq_graph g hg]

private theorem same_base_dist (z : Ambient d) (y h : ℝ) :
    dist (WithLp.toLp 2 (z,y)) (WithLp.toLp 2 (z,h))=|y-h| := by
  simp only [dist_eq_norm,←WithLp.toLp_sub,Prod.mk_sub_mk,sub_self,
    WithLp.norm_toLp_snd,Real.norm_eq_abs]

private theorem pair_distance_bound (x z : Ambient d) (y h : ℝ) :
    dist (WithLp.toLp 2 (x,y)) (WithLp.toLp 2 (z,h))≤dist x z+|y-h| := by
  rw [dist_eq_norm,←WithLp.toLp_sub,Prod.mk_sub_mk]
  have hh := norm_add_le (WithLp.toLp 2 (x-z,(0:ℝ))) (WithLp.toLp 2 ((0:Ambient d),y-h))
  simpa only [←WithLp.toLp_add,Prod.mk_add_mk,add_zero,zero_add,
    WithLp.norm_toLp_fst,WithLp.norm_toLp_snd,Real.norm_eq_abs,dist_eq_norm] using hh

private theorem base_distance (x u : Ambient d) :
    dist (diskSheetBaseHomeomorph f hf x) (diskSheetBaseHomeomorph f hf u)≤(3/2)*dist x u := by
  have hh := (diskSheetBase_lipschitz_deviation hf).dist_le_mul x u
  have ht := norm_add_le (diskSheetBase f x-x-(diskSheetBase f u-u)) (x-u)
  have he : (diskSheetBase f x-x-(diskSheetBase f u-u))+(x-u)=diskSheetBase f x-diskSheetBase f u := by abel
  rw [he] at ht
  change dist (diskSheetBase f x) (diskSheetBase f u)≤_
  simp only [dist_eq_norm] at *
  norm_num at hh
  linarith

include hfg

/-- Distances to the two actual graph sheets give the full vertical margin. -/
theorem raw_core_vertical_margins {t : ℝ} {z : Ambient d} {y : ℝ}
    (hz : z∈diskSheetBaseHomeomorph f hf '' ball 0 1)
    (hl : diskSheetGraphHeight f hf z<y) (hu : y<diskSheetGraphHeight g hg z)
    (hfar : WithLp.toLp 2 (z,y)∉thickening t (rawSheetUnion f g)) :
    t≤y-diskSheetGraphHeight f hf z ∧ t≤diskSheetGraphHeight g hg z-y := by
  have hz' := image_mono ball_subset_closedBall hz
  have hdist (q) (hq : q∈rawSheetUnion f g) : t≤dist (WithLp.toLp 2 (z,y)) q :=
    le_of_not_gt (fun hh => hfar (mem_thickening_iff.mpr ⟨q,hq,hh⟩))
  have h1 := hdist _ (raw_lower_mem hf hz')
  have h2 := hdist _ (raw_upper_mem hf hg hfg hz')
  rw [same_base_dist,abs_of_pos (sub_pos.mpr hl)] at h1
  rw [same_base_dist,abs_of_neg (sub_neg.mpr hu)] at h2
  exact ⟨h1,by linarith⟩

/-- Actual separation from the raw rim, without assuming a positive
horizontal dimension. The zero base parameter is handled directly. -/
theorem raw_core_base_margin {t : ℝ} (ht1 : t≤1) {x : Ambient d} {y : ℝ}
    (hx : ‖x‖<1)
    (hl : diskSheetGraphHeight f hf (diskSheetBaseHomeomorph f hf x)<y)
    (hu : y<diskSheetGraphHeight g hg (diskSheetBaseHomeomorph f hf x))
    (hfar : WithLp.toLp 2 (diskSheetBaseHomeomorph f hf x,y)∉thickening t (rawSheetUnion f g)) :
    t≤3*(1-‖x‖) := by
  by_cases hx0 : x=0
  · simp only [hx0,norm_zero,sub_zero,mul_one]
    linarith
  have hn : 0<‖x‖ := norm_pos_iff.mpr hx0
  let u := ‖x‖⁻¹ • x
  have hun : ‖u‖=1 := by simp [u,norm_smul,hn.ne']
  have hdu : dist x u=1-‖x‖ := by
    rw [dist_eq_norm]
    have he : x-u=(1-‖x‖⁻¹) • x := by simp [u,sub_smul]
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonpos (by
      have := one_le_inv₀ hn |>.mpr hx.le
      linarith)]
    field_simp
    ring
  let z := diskSheetBaseHomeomorph f hf x
  let w := diskSheetBaseHomeomorph f hf u
  have hboundary : diskSheetGraphHeight f hf w=diskSheetGraphHeight g hg w :=
    diskSheetGraphHeight_eq_on_baseSphere hf hg hfg hun
  have hlip := (diskSheetGraphHeight_lipschitz f hf).dist_le_mul z w
  have hulip := (diskSheetGraphHeight_lipschitz g hg).dist_le_mul z w
  norm_num only [NNReal.coe_one,one_mul,Real.dist_eq] at hlip hulip
  rw [←hboundary] at hulip
  have hy : |y-diskSheetGraphHeight f hf w|≤dist z w := by
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp hlip).1,(abs_le.mp hlip).2,
      (abs_le.mp hulip).1,(abs_le.mp hulip).2]
  have hmem : WithLp.toLp 2 (w,diskSheetGraphHeight f hf w)∈rawSheetUnion f g :=
    raw_lower_mem hf ⟨u,mem_closedBall_zero_iff.mpr hun.le,rfl⟩
  have hdist : t≤dist (WithLp.toLp 2 (z,y)) (WithLp.toLp 2 (w,diskSheetGraphHeight f hf w)) :=
    le_of_not_gt (fun hh => hfar (mem_thickening_iff.mpr ⟨_,hmem,hh⟩))
  have hp := pair_distance_bound z w y (diskSheetGraphHeight f hf w)
  have hb := base_distance hf x u
  rw [hdu] at hb
  change dist z w≤_ at hb
  linarith

/-- Literal strict rounded-interior containment of the original deep core,
with the fixed normalized smoothing and rounding scales. -/
theorem raw_core_mem_rounded_strict {t : ℝ} (ht : 0<t) (ht1 : t≤1)
    {z : Ambient d} {y : ℝ}
    (hz : z∈diskSheetBaseHomeomorph f hf '' ball 0 1)
    (hl : diskSheetGraphHeight f hf z<y) (hu : y<diskSheetGraphHeight g hg z)
    (hfar : WithLp.toLp 2 (z,y)∉thickening t (rawSheetUnion f g)) :
    smoothedRoundedLensFunction d (t/32) (by positivity) f g hf hg (t/32) (t/4)
      (WithLp.toLp 2 (z,y))<0 := by
  have hρ : 0<t/32 := by positivity
  obtain ⟨x,hx,hxz⟩ := hz
  subst z
  let z := diskSheetBaseHomeomorph f hf x
  have hm := raw_core_base_margin hf hg hfg ht1 (mem_ball_zero_iff.mp hx) hl hu hfar
  have hv := raw_core_vertical_margins hf hg hfg ⟨x,hx,rfl⟩ hl hu hfar
  let hG := smoothNearIdentityAtScale_lipschitz_deviation d hρ (diskSheetBase_lipschitz_deviation hf)
  let v := nearIdentityInverse (smoothedSheetBase d (t/32) f) hG z
  have herr := smoothNearIdentityAtScale_error d hρ (diskSheetBase_lipschitz_deviation hf) x
  change dist (smoothedSheetBase d (t/32) f x) z≤(t/32)/2 at herr
  have hi := (nearIdentityInverse_lipschitz hG).dist_le_mul z (smoothedSheetBase d (t/32) f x)
  change dist v (nearIdentityInverse (smoothedSheetBase d (t/32) f) hG (smoothedSheetBase d (t/32) f x))≤(2:ℝ)*dist z (smoothedSheetBase d (t/32) f x) at hi
  rw [nearIdentityInverse_left (g := smoothedSheetBase d (t/32) f) hG x] at hi
  change dist v x≤(2:ℝ)*dist z (smoothedSheetBase d (t/32) f x) at hi
  have hdist : dist v x≤t/32 := by rw [dist_comm z (smoothedSheetBase d (t/32) f x)] at hi; linarith
  have hnorm : ‖v‖≤‖x‖+t/32 := by
    have hh := norm_sub_norm_le v x
    rw [←dist_eq_norm] at hh
    linarith
  have hv1 : ‖v‖≤1 := by linarith
  have hside : smoothedLensSide d (t/32) hρ f hf z < -2*(t/32) := by
    change ‖v‖^2-1 < -2*(t/32)
    have hsq : ‖v‖^2≤‖v‖ := by nlinarith [mul_nonneg (norm_nonneg v) (sub_nonneg.mpr hv1)]
    linarith
  have hlow := (smoothedSheetHeight_spec d hρ f hf).2.2.1 z
  have hupp := (smoothedSheetHeight_spec d hρ g hg).2.2.1 z
  rw [Real.dist_eq] at hlow hupp
  have hlower : smoothedSheetHeight d (t/32) f hf z-t/4-y < -2*(t/32) := by
    linarith [(abs_le.mp hlow).2,hv.1]
  have hupper : y-smoothedSheetHeight d (t/32) g hg z-t/4 < -2*(t/32) := by
    linarith [(abs_le.mp hupp).1,hv.2]
  have hiMax := smoothMaximum_le_max_add hρ
    (smoothedSheetHeight d (t/32) f hf z-t/4-y)
    (y-smoothedSheetHeight d (t/32) g hg z-t/4)
  have hiBound : smoothMaximum (t/32)
      (smoothedSheetHeight d (t/32) f hf z-t/4-y)
      (y-smoothedSheetHeight d (t/32) g hg z-t/4)< -(t/32) := by
    have := max_lt hlower hupper
    linarith
  have ho := smoothMaximum_le_max_add hρ (smoothedLensSide d (t/32) hρ f hf z)
    (smoothMaximum (t/32) (smoothedSheetHeight d (t/32) f hf z-t/4-y)
      (y-smoothedSheetHeight d (t/32) g hg z-t/4))
  have hm2 : max (smoothedLensSide d (t/32) hρ f hf z)
      (smoothMaximum (t/32) (smoothedSheetHeight d (t/32) f hf z-t/4-y)
        (y-smoothedSheetHeight d (t/32) g hg z-t/4)) < -(t/32) :=
    max_lt (by linarith) hiBound
  change smoothMaximum (t/32) (smoothedLensSide d (t/32) hρ f hf z)
    (smoothMaximum (t/32) (smoothedSheetHeight d (t/32) f hf z-t/4-y)
      (y-smoothedSheetHeight d (t/32) g hg z-t/4))<0
  linarith

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.raw_core_vertical_margins,
      ``ExtendibilityPaper.Geometry.raw_core_base_margin,
      ``ExtendibilityPaper.Geometry.raw_core_mem_rounded_strict] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
