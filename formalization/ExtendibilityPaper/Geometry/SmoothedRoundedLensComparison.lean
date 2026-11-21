import ExtendibilityPaper.Geometry.SmoothedRoundedLens

/-! # Literal localization of the constructed rounded lens

The comparison point belongs to the filled raw graph lens. This is a set
localization theorem, not a hemisphere-preserving boundary parametrization
and not the configuration comparison required by smooth replacement.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped NNReal
namespace ExtendibilityPaper.Geometry

private theorem pair_distance_le {E : Type*} [NormedAddCommGroup E]
    (x y : E) (s t : ℝ) :
    dist (WithLp.toLp 2 (x,s)) (WithLp.toLp 2 (y,t)) ≤ dist x y+|s-t| := by
  rw [dist_eq_norm,← WithLp.toLp_sub,Prod.mk_sub_mk]
  have hh := norm_add_le (WithLp.toLp 2 (x-y,(0:ℝ))) (WithLp.toLp 2 ((0:E),s-t))
  simpa only [← WithLp.toLp_add,Prod.mk_add_mk,add_zero,zero_add,
    WithLp.norm_toLp_fst,WithLp.norm_toLp_snd,Real.norm_eq_abs,dist_eq_norm] using hh

private theorem exists_interval_point {l u y δ : ℝ} (hlu : l≤u)
    (hδ : 0≤δ) (hl : l-δ≤y) (hu : y≤u+δ) :
    ∃ y₀, l≤y₀ ∧ y₀≤u ∧ |y-y₀|≤δ := by
  by_cases hly : l≤y
  · by_cases hyu : y≤u
    · exact ⟨y,hly,hyu,by simpa using hδ⟩
    · exact ⟨u,hlu,le_rfl,by rw [abs_of_nonneg (by linarith)]; linarith⟩
  · exact ⟨l,le_rfl,hlu,by rw [abs_of_nonpos (by linarith)]; linarith⟩

variable {d : ℕ} {ρ : ℝ} (hρ : 0<ρ)
variable {f g : Ambient d → Ambient d×ℝ}
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))

/-- The literal filled lens between the original global graph heights over
the original closed base disk. -/
def rawGraphLens : Set (WithLp 2 (Ambient d×ℝ)) :=
  {p | p.fst∈diskSheetBase f '' closedBall (0:Ambient d) 1 ∧
    diskSheetGraphHeight f hf p.fst≤p.snd ∧ p.snd≤diskSheetGraphHeight g hg p.fst}

variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z∈diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z<diskSheetGraphHeight g hg z)
include hρ hfg horder

/-- Every point of the thickened smoothed graph lens is quantitatively close
to a point of the raw filled lens; the base parameter is retained literally. -/
theorem thickenedSmoothedGraph_near_raw {b : ℝ} (hb : 0≤b)
    {p : Ambient d×ℝ} (hp : p∈thickenedSmoothedGraph ρ b f g hf hg) :
    ∃ q∈rawGraphLens hf hg, dist (WithLp.toLp 2 p) q≤b+2*ρ := by
  obtain ⟨x,hx,hxp⟩ := hp.1
  let z₀ := diskSheetBase f x
  have hz : dist p.1 z₀≤ρ/2 := by
    rw [← hxp]
    exact smoothNearIdentityAtScale_error d hρ (diskSheetBase_lipschitz_deviation hf) x
  have hlo : dist (smoothedSheetHeight d ρ f hf p.1) (diskSheetGraphHeight f hf z₀)≤3*ρ/2 := by
    have h1 := (smoothedSheetHeight_spec d hρ f hf).2.2.1 p.1
    have h2 := (diskSheetGraphHeight_lipschitz f hf).dist_le_mul p.1 z₀
    have ht := dist_triangle (smoothedSheetHeight d ρ f hf p.1)
      (diskSheetGraphHeight f hf p.1) (diskSheetGraphHeight f hf z₀)
    norm_num at h2
    linarith
  have hup : dist (smoothedSheetHeight d ρ g hg p.1) (diskSheetGraphHeight g hg z₀)≤3*ρ/2 := by
    have h1 := (smoothedSheetHeight_spec d hρ g hg).2.2.1 p.1
    have h2 := (diskSheetGraphHeight_lipschitz g hg).dist_le_mul p.1 z₀
    have ht := dist_triangle (smoothedSheetHeight d ρ g hg p.1)
      (diskSheetGraphHeight g hg p.1) (diskSheetGraphHeight g hg z₀)
    norm_num at h2
    linarith
  rw [Real.dist_eq] at hlo hup
  have hl := hp.2.1
  have hu := hp.2.2
  obtain ⟨y₀,hylo,hyup,hyd⟩ := exists_interval_point
    (diskSheetGraphHeight_le_everywhere hf hg hfg horder z₀)
    (show 0≤b+3*ρ/2 by positivity)
    (show diskSheetGraphHeight f hf z₀-(b+3*ρ/2)≤p.2 by linarith [(abs_le.mp hlo).1])
    (show p.2≤diskSheetGraphHeight g hg z₀+(b+3*ρ/2) by linarith [(abs_le.mp hup).2])
  refine ⟨WithLp.toLp 2 (z₀,y₀),⟨⟨x,hx,rfl⟩,hylo,hyup⟩,?_⟩
  exact (pair_distance_le p.1 z₀ p.2 y₀).trans (by linarith)

/-- Literal closed-neighborhood enclosure of the rounded lens, including its boundary. -/
theorem smoothedRoundedLens_near_raw {η b : ℝ} (hη : 0<η) (hb : 0≤b)
    {p : WithLp 2 (Ambient d×ℝ)} (hp : p∈smoothedRoundedLens d ρ hρ f g hf hg η b) :
    ∃ q∈rawGraphLens hf hg, dist p q≤b+2*ρ := by
  obtain ⟨p₀,hp₀,rfl⟩ := smoothedRoundedLens_subset_thickened hρ hf hg hη b hp
  exact thickenedSmoothedGraph_near_raw hρ hf hg hfg horder hb hp₀

theorem smoothedRoundedLens_subset_cthickening_raw {η b : ℝ} (hη : 0<η) (hb : 0≤b) :
    smoothedRoundedLens d ρ hρ f g hf hg η b ⊆ cthickening (b+2*ρ) (rawGraphLens hf hg) := by
  intro p hp
  obtain ⟨q,hq,hd⟩ := smoothedRoundedLens_near_raw hρ hf hg hfg horder hη hb hp
  exact mem_cthickening_of_dist_le p q _ _ hq hd
omit hfg horder in
/-- Explicit tightened interior inclusion in the actual rounded lens.
The horizontal shrink is measured in the original unit-disk parameter, and
the vertical margins use the raw graph heights at the actual physical base. -/
theorem raw_tightened_point_mem_smoothedRoundedLens {η b : ℝ} (hη : 0<η)
    (x : Ambient d) (y : ℝ) (hx : ‖x‖^2≤1-η)
    (hl : diskSheetGraphHeight f hf (smoothedSheetBase d ρ f x)-b+ρ+η≤y)
    (hu : y≤diskSheetGraphHeight g hg (smoothedSheetBase d ρ f x)+b-ρ-η) :
    WithLp.toLp 2 (smoothedSheetBase d ρ f x,y) ∈
      smoothedRoundedLens d ρ hρ f g hf hg η b := by
  apply tightened_constraints_subset_roundedGraphLens hη b
    (smoothedLensSide d ρ hρ f hf)
    (smoothedSheetHeight d ρ f hf) (smoothedSheetHeight d ρ g hg)
  refine ⟨?_,?_,?_⟩
  · change nearIdentityDiskDefiningFunction _ _ (smoothedSheetBase d ρ f x)≤-η
    rw [nearIdentityDiskDefiningFunction,nearIdentityInverse_left]
    linarith
  · have he := (smoothedSheetHeight_spec d hρ f hf).2.2.1 (smoothedSheetBase d ρ f x)
    rw [Real.dist_eq] at he
    change smoothedSheetHeight d ρ f hf (smoothedSheetBase d ρ f x)-b+η≤y
    linarith [(abs_le.mp he).2]
  · have he := (smoothedSheetHeight_spec d hρ g hg).2.2.1 (smoothedSheetBase d ρ f x)
    rw [Real.dist_eq] at he
    change y≤smoothedSheetHeight d ρ g hg (smoothedSheetBase d ρ f x)+b-η
    linarith [(abs_le.mp he).1]

/-- Every point of the actual zero level has the same quantitative raw-lens
localization. This assertion does not identify which raw hemisphere it meets. -/
theorem smoothedRoundedLens_level_near_raw {η b : ℝ} (hη : 0<η) (hb : 0≤b)
    {p : WithLp 2 (Ambient d×ℝ)}
    (hp : smoothedRoundedLensFunction d ρ hρ f g hf hg η b p=0) :
    ∃ q∈rawGraphLens hf hg, dist p q≤b+2*ρ :=
  smoothedRoundedLens_near_raw hρ hf hg hfg horder hη hb hp.le

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.thickenedSmoothedGraph_near_raw,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLens_near_raw,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLens_subset_cthickening_raw,
      ``ExtendibilityPaper.Geometry.raw_tightened_point_mem_smoothedRoundedLens,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLens_level_near_raw] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
