import ExtendibilityPaper.SectionNine.MergingInnerCapDisk
import ExtendibilityPaper.Geometry.SmoothDistanceTube
import ExtendibilityPaper.Geometry.SmoothDiskRegularLevelTameness
import ExtendibilityPaper.Geometry.NearestPointAnnulus
import ExtendibilityPaper.Geometry.SmoothLevelNormal

/-!
# Quantitative tameness of the inner cap disk

The gradient of the blended distance is Lipschitz on the whole distance band
with an explicit constant `Λ`. The estimate uses only the reach of the cap
(for the exact and the mollified distance) and the explicit first and second
order constants of the cutoff; derivatives of the curvature of the physical
sphere do not enter. A short-chord argument then gives a globally injective
normal strip, and the Lipschitz normal gives the curvature bound.

For the inner cap disk of half-thickness `w` this yields embedded-boundary
tameness at radius `w/2048`, uniformly in the embedding, under the single
smallness condition `ρ * (1 + c_d) ≤ w/16384` on the mollification radius
(`c_d` is the dimensional mollifier constant of the library).
-/

noncomputable section
set_option linter.unusedSectionVars false
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff Manifold InnerProductSpace NNReal

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall

/-! ### Two elementary estimates -/

private theorem blend_combination_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a a' b b' c c' : V} {x x' e e' δ α L M ρ τ : ℝ}
    (ha : ‖a - a'‖ ≤ α * δ) (hb : ‖b - b'‖ ≤ α * δ) (hba : ‖b' - a'‖ ≤ τ)
    (hx : |x| ≤ 1) (hxx : |x - x'| ≤ L * δ) (he : |e| ≤ ρ) (hee : |e - e'| ≤ 2 * δ)
    (hc : ‖c'‖ ≤ L) (hcc : ‖c - c'‖ ≤ M * δ) (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hρ : 0 ≤ ρ) :
    ‖(a + (x • (b - a) + e • c)) - (a' + (x' • (b' - a') + e' • c'))‖ ≤
      (3 * α + L * τ + ρ * M + 2 * L) * δ := by
  have hsplit : (a + (x • (b - a) + e • c)) - (a' + (x' • (b' - a') + e' • c')) =
      (a - a') + ((x • ((b - b') - (a - a')) + (x - x') • (b' - a')) +
        (e • (c - c') + (e - e') • c')) := by module
  have n1 : ‖x • ((b - b') - (a - a'))‖ ≤ 1 * (α * δ + α * δ) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hx ((norm_sub_le _ _).trans (add_le_add hb ha)) (norm_nonneg _) zero_le_one
  have n2 : ‖(x - x') • (b' - a')‖ ≤ (L * δ) * τ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hxx hba (norm_nonneg _) (by positivity)
  have n3 : ‖e • (c - c')‖ ≤ ρ * (M * δ) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul he hcc (norm_nonneg _) hρ
  have n4 : ‖(e - e') • c'‖ ≤ (2 * δ) * L := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hee hc (norm_nonneg _) (by positivity)
  rw [hsplit]
  calc
    _ ≤ ‖a - a'‖ + ‖(x • ((b - b') - (a - a')) + (x - x') • (b' - a')) +
          (e • (c - c') + (e - e') • c')‖ := norm_add_le _ _
    _ ≤ ‖a - a'‖ + ((‖x • ((b - b') - (a - a'))‖ + ‖(x - x') • (b' - a')‖) +
          (‖e • (c - c')‖ + ‖(e - e') • c'‖)) := by
      gcongr
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ α * δ + ((1 * (α * δ + α * δ) + (L * δ) * τ) + (ρ * (M * δ) + (2 * δ) * L)) := by
      gcongr
    _ = (3 * α + L * τ + ρ * M + 2 * L) * δ := by ring

section Generic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A level of a function with Lipschitz gradient is quadratically orthogonal to its
normalized gradient along short chords. -/
theorem abs_inner_normal_chord_le {f : E → ℝ} (hf : Differentiable ℝ f) {B : Set E}
    {Λ g w : ℝ} (hg : 0 < g) {x y : E} (hball : closedBall x (dist y x) ⊆ B)
    (hLip : ∀ z ∈ B, ∀ z' ∈ B, ‖fderiv ℝ f z - fderiv ℝ f z'‖ ≤ Λ * dist z z')
    (hx : f x = w) (hy : f y = w) (hgx : g ≤ ‖fderiv ℝ f x‖) (hΛ : 0 ≤ Λ) :
    |⟪SmoothLevel.normal f x, y - x⟫_ℝ| ≤ (Λ/g) * ‖y - x‖ ^ 2 := by
  let D := fderiv ℝ f
  let error : E → ℝ := fun z => f z - D x (z - x)
  have hxB : x ∈ B := hball (mem_closedBall_self dist_nonneg)
  have hder : ∀ z ∈ closedBall x (dist y x),
      HasFDerivWithinAt error (D z - D x) (closedBall x (dist y x)) z := by
    intro z _
    have hd : HasFDerivAt f (D z) z := (hf z).hasFDerivAt
    have hl : HasFDerivAt (fun v : E => D x (v - x)) (D x) z := by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
        (D x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)
    exact (hd.sub hl).hasFDerivWithinAt
  have hbound : ∀ z ∈ closedBall x (dist y x), ‖D z - D x‖ ≤ Λ * dist y x := by
    intro z hz
    exact (hLip z (hball hz) x hxB).trans (mul_le_mul_of_nonneg_left hz hΛ)
  have hm := (convex_closedBall x (dist y x)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hder hbound (mem_closedBall_self dist_nonneg)
      (show y ∈ closedBall x (dist y x) from Metric.mem_closedBall.mpr le_rfl)
  change ‖(f y - D x (y - x)) - (f x - D x (x - x))‖ ≤ Λ * dist y x * ‖y - x‖ at hm
  simp only [sub_self, map_zero, sub_zero, hx, hy, sub_sub_cancel_left, norm_neg,
    Real.norm_eq_abs] at hm
  have hm' : |D x (y - x)| ≤ Λ * ‖y - x‖ ^ 2 := by
    convert hm using 1
    rw [dist_eq_norm]
    ring
  have hnormpos : 0 < ‖D x‖ := hg.trans_le hgx
  have hinv : ‖D x‖⁻¹ ≤ g⁻¹ := inv_anti₀ hg hgx
  calc
    _ = ‖D x‖⁻¹ * |D x (y - x)| := by
      rw [SmoothLevel.normal, real_inner_smul_left, SmoothLevel.inner_scalarGradient,
        abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), SmoothLevel.norm_scalarGradient]
    _ ≤ g⁻¹ * (Λ * ‖y - x‖ ^ 2) := mul_le_mul hinv hm' (abs_nonneg _) (inv_nonneg.mpr hg.le)
    _ = (Λ/g) * ‖y - x‖ ^ 2 := by ring

/-! ### The gradient of the blend on the distance band -/

variable [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
variable {S : Set E} (hS : IsCompact S) (R : ℝ)
  (hreach : ∀ z ∈ thickening R S, ∃! p : E, p ∈ S ∧ dist z p = infDist z S)
  {w ρ : ℝ} (hw : 0 < w) (hwR : w ≤ R/8) (hρ : 0 < ρ) (hρsmall : ρ ≤ w/16384)
  {χ : E → ℝ} (h0 : ∀ z, 0 ≤ χ z) (h1 : ∀ z, χ z ≤ 1)
  {L M : ℝ} (hc : C11 χ (distanceLevelBand S w) L M) (hρL : ρ * L ≤ 1/4)
  {O : Set E} (hO : IsOpen O) (hsupp : tsupport χ ⊆ O)
  (hd : ContDiffOn ℝ ∞ (fun z : E => infDist z S) O)

include hc hO hsupp hd in
/-- One formula for the differential of the blend at every point. -/
theorem fderiv_blend_eq (z : E) :
    fderiv ℝ (blend S ρ hρ χ) z = fderiv ℝ (smoothDistance S ρ hρ) z +
      (χ z • (fderiv ℝ (fun y : E => infDist y S) z - fderiv ℝ (smoothDistance S ρ hρ) z) +
        (infDist z S - smoothDistance S ρ hρ z) • fderiv ℝ χ z) := by
  by_cases hz : z ∈ tsupport χ
  · exact (hasFDerivAt_blend hρ hc.smooth hO hsupp hd hz).fderiv
  · rw [(blend_eventuallyEq_of_notMem_tsupport S ρ hρ hz).fderiv_eq]
    have hzero : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
    have hC : fderiv ℝ χ z = 0 := by
      rw [(notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq]
      simp
    rw [hzero, hC, zero_smul, smul_zero, add_zero, add_zero]

include hS hreach hw hwR hρsmall h0 h1 hc hO hsupp hd in
/-- **Lipschitz gradient on the band**, with the explicit constant
`24/w + 8ρL/w + ρM + 2L`. -/
theorem norm_fderiv_blend_sub_le_on_band {z z' : E} (hz : z ∈ distanceLevelBand S w)
    (hz' : z' ∈ distanceLevelBand S w) :
    ‖fderiv ℝ (blend S ρ hρ χ) z - fderiv ℝ (blend S ρ hρ χ) z'‖ ≤
      (24/w + 8*ρ*L/w + ρ*M + 2*L) * dist z z' := by
  rw [fderiv_blend_eq hρ hc hO hsupp hd z, fderiv_blend_eq hρ hc hO hsupp hd z']
  have hR : 0 < R := by linarith
  have ha := (lipschitzOnWith_fderiv_smoothDistance_on_band hS R hreach hw hwR ρ hρ
    (by linarith)).dist_le_mul z hz z' hz'
  rw [dist_eq_norm] at ha
  have hzA : z ∈ NearestPoint.distanceAnnulus S (w/4) R := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hzA' : z' ∈ NearestPoint.distanceAnnulus S (w/4) R :=
    ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
  have hb := (NearestPoint.lipschitzOnWith_fderiv_infDist hS R hR hreach
    (by positivity : 0 < w/4)).dist_le_mul z hzA z' hzA'
  rw [dist_eq_norm] at hb
  have hb' : ‖fderiv ℝ (fun y : E => infDist y S) z - fderiv ℝ (fun y : E => infDist y S) z'‖ ≤
      8/w * dist z z' := hb.trans_eq (by
    change 2/(w/4) * dist z z' = 8/w * dist z z'
    ring)
  have hba := fderiv_smoothDistance_error_le_on_band hS R hreach hw hwR ρ hρ (by linarith) hz'
  rw [norm_sub_rev] at hba
  have hx : |χ z| ≤ 1 := by rw [abs_of_nonneg (h0 z)]; exact h1 z
  have he := smoothDistance_error_le S ρ hρ z
  rw [abs_sub_comm] at he
  have hee : |(infDist z S - smoothDistance S ρ hρ z) - (infDist z' S - smoothDistance S ρ hρ z')| ≤
      2 * dist z z' := by
    have e1 := (lipschitz_infDist_pt S).dist_le_mul z z'
    have e2 := (lipschitz_smoothDistance S ρ hρ).dist_le_mul z z'
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at e1 e2
    have hform : (infDist z S - smoothDistance S ρ hρ z) - (infDist z' S - smoothDistance S ρ hρ z') =
        (infDist z S - infDist z' S) - (smoothDistance S ρ hρ z - smoothDistance S ρ hρ z') := by ring
    rw [hform]
    exact (abs_sub _ _).trans (by linarith)
  have hmain := blend_combination_bound (α := 8/w) (τ := 8*ρ/w) (δ := dist z z') ha hb' hba hx
    (hc.lip z z') he hee (hc.norm_fderiv_le z') (hc.dlip z hz z' hz') dist_nonneg hc.nonneg hρ.le
  exact hmain.trans_eq (by ring)

/-! ### The normal strip of the blended level -/

section Level
variable {Λ κ : ℝ} (hM : 0 ≤ M) (hΛ : 24/w + 8*ρ*L/w + ρ*M + 2*L ≤ Λ) (hκ : 0 < κ)
  (hκw : κ ≤ w/8) (hκΛ : 16 * κ * Λ ≤ 1)

include hρsmall h0 h1 in
private theorem ball_subset_band {x y : E} (hx : blend S ρ hρ χ x = w) (hxy : dist x y ≤ w/4) :
    closedBall x (dist y x) ⊆ distanceLevelBand S w := by
  intro z hz
  have he := abs_le.mp (abs_blend_sub_le S ρ hρ (h0 x) (h1 x))
  rw [hx] at he
  have hup := infDist_le_infDist_add_dist (x := z) (y := x) (s := S)
  have hdown := infDist_le_infDist_add_dist (x := x) (y := z) (s := S)
  rw [dist_comm x z] at hdown
  rw [dist_comm x y] at hxy
  change dist z x ≤ dist y x at hz
  constructor <;> linarith

include hS hreach hw hwR hρsmall h0 h1 hc hO hsupp hd hΛ in
private theorem lipschitz_bound {z z' : E} (hz : z ∈ distanceLevelBand S w)
    (hz' : z' ∈ distanceLevelBand S w) :
    ‖fderiv ℝ (blend S ρ hρ χ) z - fderiv ℝ (blend S ρ hρ χ) z'‖ ≤ Λ * dist z z' :=
  (norm_fderiv_blend_sub_le_on_band hS R hreach hw hwR hρ hρsmall h0 h1 hc hO hsupp hd hz hz').trans
    (mul_le_mul_of_nonneg_right hΛ dist_nonneg)

include hw hρ hc hM hΛ in
private theorem Λ_nonneg : 0 ≤ Λ := by
  have hLn := hc.nonneg
  have h : 0 ≤ 24/w + 8*ρ*L/w + ρ*M + 2*L := by positivity
  linarith

include hS hreach hw hwR hρsmall h0 h1 hc hρL hO hsupp hd hM hΛ hκw hκΛ in
/-- **Global injectivity of the normal strip** of the blended level through depth `κ`. -/
theorem blendLevel_normalOffset_injOn :
    InjOn (fun p : E × ℝ => p.1 + p.2 • SmoothLevel.normal (blend S ρ hρ χ) p.1)
      ({x : E | blend S ρ hρ χ x = w} ×ˢ Ioo (-κ) κ) := by
  have hf := contDiff_blend S ρ hρ hc.smooth hO hsupp hd
  have hΛ0 : 0 ≤ Λ := Λ_nonneg hw hρ hc hM hΛ
  have hgrad : ∀ x, blend S ρ hρ χ x = w → (3/16 : ℝ) ≤ ‖fderiv ℝ (blend S ρ hρ χ) x‖ := fun x hx =>
    norm_fderiv_blend_ge hS R hreach hw hwR hρ hρsmall hc.smooth h0 h1 hc.norm_fderiv_le hρL
      hO hsupp hd hx
  apply normalOffset_injOn_of_short_chord_bound (C := Λ/(3/16))
    (SmoothLevel.normal (blend S ρ hρ χ)) (by positivity)
  · have he : 2*κ*(Λ/(3/16)) = (2/3) * (16*κ*Λ) := by ring
    rw [he]
    linarith
  · intro x hx
    exact SmoothLevel.norm_normal _ (lt_of_lt_of_le (by norm_num) (hgrad x hx))
  · intro x hx y hy hxy
    exact abs_inner_normal_chord_le (hf.differentiable (by simp)) (by norm_num : (0:ℝ) < 3/16)
      (ball_subset_band hρ hρsmall h0 h1 hx (by linarith))
      (fun z hz z' hz' => lipschitz_bound hS R hreach hw hwR hρ hρsmall h0 h1 hc hO hsupp hd hΛ hz hz')
      hx hy (hgrad x hx) hΛ0

include hS hreach hw hwR hρsmall h0 h1 hc hρL hO hsupp hd hM hΛ hκw hκΛ in
/-- The same strip with the literal level subtype as source. -/
theorem blendLevel_normalMap_injOn :
    InjOn (NormalTube.normalMap (Subtype.val : {x : E // blend S ρ hρ χ x = w} → E)
      (fun x => SmoothLevel.normal (blend S ρ hρ χ) x.val)) (univ ×ˢ Ioo (-κ) κ) := by
  intro p hp q hq he
  have hh := blendLevel_normalOffset_injOn hS R hreach hw hwR hρ hρsmall h0 h1 hc hρL hO hsupp hd
    hM hΛ hκw hκΛ
    (show (p.1.val, p.2) ∈ {x : E | blend S ρ hρ χ x = w} ×ˢ Ioo (-κ) κ from ⟨p.1.property, hp.2⟩)
    (show (q.1.val, q.2) ∈ {x : E | blend S ρ hρ χ x = w} ×ˢ Ioo (-κ) κ from ⟨q.1.property, hq.2⟩) he
  exact Prod.ext (Subtype.ext (congrArg (fun a : E × ℝ => a.1) hh))
    (congrArg (fun a : E × ℝ => a.2) hh)

include hS hreach hw hwR hρsmall h0 h1 hc hρL hO hsupp hd hM hΛ in
/-- **Curvature bound**: the differential of the unit normal on the blended level. -/
theorem norm_fderiv_blend_normal_le {x : E} (hx : blend S ρ hρ χ x = w) :
    ‖fderiv ℝ (SmoothLevel.normal (blend S ρ hρ χ)) x‖ ≤ 16 * Λ := by
  have hf := contDiff_blend S ρ hρ hc.smooth hO hsupp hd
  have hΛ0 : 0 ≤ Λ := Λ_nonneg hw hρ hc hM hΛ
  have hgx : (3/16 : ℝ) ≤ ‖fderiv ℝ (blend S ρ hρ χ) x‖ :=
    norm_fderiv_blend_ge hS R hreach hw hwR hρ hρsmall hc.smooth h0 h1 hc.norm_fderiv_le hρL
      hO hsupp hd hx
  let U : Set E := distanceLevelBand S w ∩ {z | (1/8 : ℝ) ≤ ‖fderiv ℝ (blend S ρ hρ χ) z‖}
  have hLipU : LipschitzOnWith ⟨Λ, hΛ0⟩ (fderiv ℝ (blend S ρ hρ χ)) U :=
    LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => by
      rw [dist_eq_norm]
      exact lipschitz_bound hS R hreach hw hwR hρ hρsmall h0 h1 hc hO hsupp hd hΛ hz.1 hz'.1
  have hn := SmoothLevel.lipschitzOnWith_normal (by norm_num : (0:ℝ) < 1/8)
    (fun z (hz : z ∈ U) => hz.2) hLipU
  have hU : U ∈ 𝓝 x := by
    have he := abs_le.mp (abs_blend_sub_le S ρ hρ (h0 x) (h1 x))
    rw [hx] at he
    have hopen1 : openDistanceLevelBand S w ∈ 𝓝 x :=
      (isOpen_openDistanceLevelBand S w).mem_nhds ⟨by linarith, by linarith⟩
    have hcont : Continuous fun z => ‖fderiv ℝ (blend S ρ hρ χ) z‖ :=
      (hf.continuous_fderiv (by simp)).norm
    have hopen2 : {z | (1/8 : ℝ) < ‖fderiv ℝ (blend S ρ hρ χ) z‖} ∈ 𝓝 x :=
      (isOpen_lt continuous_const hcont).mem_nhds (lt_of_lt_of_le (by norm_num) hgx)
    filter_upwards [hopen1, hopen2] with z hz1 hz2
    exact ⟨openDistanceLevelBand_subset S w hz1, le_of_lt hz2⟩
  have h := norm_fderiv_le_of_lipschitzOn ℝ hU hn
  exact h.trans_eq (by
    change 2*Λ/(1/8) = 16*Λ
    ring)

end Level

end Generic

/-! ### The inner cap disk -/

section Cap
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d) (u : Bool)
  {w ρ s : ℝ} (hw : 0 < w) (hρ : 0 < ρ)

include hw in
/-- On the distance band the mollified cap distance has an `8/w`-Lipschitz gradient. -/
theorem c11_capDistance_band (hreach : HasReach (capImage F i u) s) (hws : w ≤ s/8)
    (hρw : ρ ≤ w/64) :
    C11 (smoothDistance (capImage F i u) ρ hρ) (distanceLevelBand (capImage F i u) w) 1 (8/w) :=
  ⟨contDiff_smoothDistance _ _ _, zero_le_one, fun z z' => by
    have h := (lipschitz_smoothDistance (capImage F i u) ρ hρ).dist_le_mul z z'
    rwa [Real.dist_eq, NNReal.coe_one] at h, fun z hz z' hz' => by
    have h := (lipschitzOnWith_fderiv_smoothDistance_on_band (isCompact_capImage F i u) s hreach
      hw hws ρ hρ hρw).dist_le_mul z hz z' hz'
    rw [dist_eq_norm] at h
    exact h⟩

include hw hρ in
private theorem cap_constant_bound {c : ℝ} (hc0 : 0 ≤ c) (hρd : ρ * (1 + c) ≤ w/16384) :
    24/w + 8*ρ*(32/w)/w + ρ*(14*(16/w)^2 + 16/w*(c/(w/16)) + 16/w*(8/w)) + 2*(32/w) ≤ 128/w := by
  have hpc := mul_nonneg hρ.le hc0
  have h1 : ρ/w ≤ 1/16384 := by rw [div_le_iff₀ hw]; linarith
  have h2 : ρ*c/w ≤ 1/16384 := by rw [div_le_iff₀ hw]; linarith
  have key : 24/w + 8*ρ*(32/w)/w + ρ*(14*(16/w)^2 + 16/w*(c/(w/16)) + 16/w*(8/w)) + 2*(32/w) =
      (88 + 3968*(ρ/w) + 256*(ρ*c/w))/w := by
    field_simp
    ring
  rw [key]
  exact div_le_div_of_nonneg_right (by linarith) hw.le

include hw in
/-- **Uniform tameness of the inner cap disk.** Every smooth disk whose boundary is the
level of the inner cap function is tame at radius `w/2048`. -/
theorem innerCap_isTameBoundary (ht : F.IsTameBoundary s)
    (hΓ : HasReach (F.boundaryMap '' rim i u) s) (hws : w ≤ s/8)
    (hρd : ρ * (1 + mollifierSecondDerivativeConstant d) ≤ w/16384)
    (D : SmoothDiskEmbedding d)
    (hD : range D.boundaryMap = {z | innerCapFunction F i u w ρ hw hρ z = w}) :
    D.IsTameBoundary (w/2048) := by
  have hc0 : (0:ℝ) ≤ mollifierSecondDerivativeConstant d := NNReal.coe_nonneg _
  have hρw : ρ ≤ w/16384 := by
    have := mul_nonneg hρ.le hc0
    linarith
  have hreach := cap_reach F i ht u hΓ
  have hsmooth := contDiff_innerCapFunction F i u hw hρ ht hws hρw
  have hgrad := fun z hz => norm_fderiv_innerCapFunction_ge F i u hw hρ ht hΓ hws hρw (z := z) hz
  obtain ⟨_, ν, curv, tube⟩ := ht
  have hc := c11_innerCapCutoff F i u w ρ hw hρ
    (c11_capDistance_band F i u hw hρ hreach hws (by linarith))
  have hΛ := cap_constant_bound hw hρ hc0 hρd
  have hM : 0 ≤ 14*(16/w)^2 + 16/w*((mollifierSecondDerivativeConstant d : ℝ)/(w/16)) +
      16/w*(8/w) := by positivity
  have hρL : ρ * (32/w) ≤ 1/4 := by
    rw [← mul_div_assoc, div_le_iff₀ hw]
    linarith
  have hκΛ : 16 * (w/2048) * (128/w) ≤ 1 := by
    have : 16 * (w/2048) * (128/w) = 1 := by field_simp; ring
    linarith
  apply D.isTameBoundary_of_boundary_eq_level hsmooth
    (fun x hx => lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/16) (hgrad x hx)) hD
    (by positivity : 0 < w/2048)
  · intro x hx v
    have hn : ‖fderiv ℝ (SmoothLevel.normal (innerCapFunction F i u w ρ hw hρ)) x‖ ≤ 16 * (128/w) :=
      norm_fderiv_blend_normal_le (isCompact_capImage F i u) s hreach hw hws hρ hρw
        (innerCapCutoff_nonneg F i u w ρ hw hρ) (innerCapCutoff_le_one F i u w ρ hw hρ) hc hρL
        (isOpen_exactRegion F i u s) (tsupport_innerCapCutoff_subset F i u w ρ hw hρ hws hρw)
        (contDiffOn_infDist_capImage F i u ν curv tube) hM hΛ hx
    have hv := (fderiv ℝ (SmoothLevel.normal (innerCapFunction F i u w ρ hw hρ)) x).le_opNorm v
    calc
      _ ≤ w/2048 * (16 * (128/w) * ‖v‖) :=
        mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg v)))
          (by positivity)
      _ = ‖v‖ := by field_simp; ring
  · exact blendLevel_normalMap_injOn (isCompact_capImage F i u) s hreach hw hws hρ hρw
      (innerCapCutoff_nonneg F i u w ρ hw hρ) (innerCapCutoff_le_one F i u w ρ hw hρ) hc hρL
      (isOpen_exactRegion F i u s) (tsupport_innerCapCutoff_subset F i u w ρ hw hρ hws hρw)
      (contDiffOn_infDist_capImage F i u ν curv tube) hM hΛ (by linarith) hκΛ

end Cap

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.abs_inner_normal_chord_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.fderiv_blend_eq,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.norm_fderiv_blend_sub_le_on_band,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.blendLevel_normalOffset_injOn,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.blendLevel_normalMap_injOn,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.norm_fderiv_blend_normal_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.c11_capDistance_band,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.innerCap_isTameBoundary] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
