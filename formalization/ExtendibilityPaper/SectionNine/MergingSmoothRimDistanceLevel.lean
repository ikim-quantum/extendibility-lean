import ExtendibilityPaper.Geometry.NearestPointRegularNormal
import ExtendibilityPaper.Geometry.NearestPointReach
import ExtendibilityPaper.Geometry.SmoothLevelNormal
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smooth nearest points on a codimension-two regular level with reach

Let `K` be a compact set with reach `R` which is the common zero set, in an
open set `U`, of two `C∞` functions whose differentials are jointly surjective
along `K`. Then the nearest-point map and the squared distance to `K` are `C∞`
on the whole open tube of radius `R`.

No chart of `K` is used. A point `y` of `K` and two multipliers `a` are the
unknowns of the square system `y + a₁∇g₁(y) + a₂∇g₂(y) = x`, `g(y) = 0`. Its
differential is injective because the nearest-point map is Lipschitz below
the reach and normal displacements shorter than the reach have their foot as
nearest point. The inverse function theorem then gives the nearest point as a
`C∞` function of `x`. The case of a zero-dimensional `K` is included.
-/

noncomputable section
open Set Metric Filter Topology Asymptotics Function
open scoped ContDiff InnerProductSpace

namespace ExtendibilityPaper.SectionNine.StandardMerging.RegularPair
open Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A point displaced by a combination of the two gradients. -/
def offset (g₁ g₂ : E → ℝ) (p : E × ℝ × ℝ) : E :=
  p.1 + p.2.1 • SmoothLevel.scalarGradient g₁ p.1 + p.2.2 • SmoothLevel.scalarGradient g₂ p.1

/-- The square system whose zero set over `x` is the foot and its multipliers. -/
def system (g₁ g₂ : E → ℝ) (p : E × ℝ × ℝ) : E × ℝ × ℝ :=
  (offset g₁ g₂ p,g₁ p.1,g₂ p.1)

theorem offset_sub (g₁ g₂ : E → ℝ) (y : E) (a : ℝ × ℝ) :
    offset g₁ g₂ (y,a) - y =
      a.1 • SmoothLevel.scalarGradient g₁ y + a.2 • SmoothLevel.scalarGradient g₂ y := by
  simp only [offset]; abel

private theorem contDiffAt_scalarGradient {g : E → ℝ} {y : E} (hg : ContDiffAt ℝ ∞ g y) :
    ContDiffAt ℝ ∞ (SmoothLevel.scalarGradient g) y :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y
    (hg.fderiv_right (by simp))

theorem contDiffAt_offset {g₁ g₂ : E → ℝ} {p : E × ℝ × ℝ}
    (hg₁ : ContDiffAt ℝ ∞ g₁ p.1) (hg₂ : ContDiffAt ℝ ∞ g₂ p.1) :
    ContDiffAt ℝ ∞ (offset g₁ g₂) p :=
  (contDiffAt_fst.add (contDiffAt_snd.fst.smul
    ((contDiffAt_scalarGradient hg₁).comp p contDiffAt_fst))).add
    (contDiffAt_snd.snd.smul ((contDiffAt_scalarGradient hg₂).comp p contDiffAt_fst))

theorem contDiffAt_system {g₁ g₂ : E → ℝ} {p : E × ℝ × ℝ}
    (hg₁ : ContDiffAt ℝ ∞ g₁ p.1) (hg₂ : ContDiffAt ℝ ∞ g₂ p.1) :
    ContDiffAt ℝ ∞ (system g₁ g₂) p :=
  (contDiffAt_offset hg₁ hg₂).prodMk
    ((hg₁.comp p contDiffAt_fst).prodMk (hg₂.comp p contDiffAt_fst))

variable {K : Set E} (hK : IsCompact K) {R : ℝ}

/-- A displacement along the two gradients at a point of `K`, shorter than the
reach, has that point as its nearest point. Only vanishing of the two
functions on `K` and their differentiability at the point are used. -/
theorem extension_offset (hR : 0 < R)
    (hreach : ∀ z ∈ thickening R K, ∃! q : E, q ∈ K ∧ dist z q = infDist z K)
    {g₁ g₂ : E → ℝ} (hzero : ∀ y ∈ K, g₁ y = 0 ∧ g₂ y = 0) {q : E} (hq : q ∈ K)
    (hd₁ : DifferentiableAt ℝ g₁ q) (hd₂ : DifferentiableAt ℝ g₂ q) (a : ℝ × ℝ)
    (hsmall : ‖offset g₁ g₂ (q,a) - q‖ < R) :
    NearestPoint.extension hK R (offset g₁ g₂ (q,a)) = q := by
  set ξ := a.1 • SmoothLevel.scalarGradient g₁ q + a.2 • SmoothLevel.scalarGradient g₂ q with hξ
  have hoff : offset g₁ g₂ (q,a) = q + ξ := by simp only [offset,hξ]; abel
  rw [offset_sub] at hsmall
  rw [hoff]
  by_cases hzeroξ : ξ = 0
  · have hmem : q ∈ thickening R K := self_subset_thickening hR K hq
    rw [hzeroξ,add_zero,NearestPoint.extension_of_mem hK hmem]
    have hd := NearestPoint.map_dist hK R ⟨q,hmem⟩
    rw [infDist_zero_of_mem hq] at hd
    exact (dist_eq_zero.mp hd).symm
  · have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hzeroξ
    have hv : ‖‖ξ‖⁻¹ • ξ‖ = 1 := norm_smul_inv_norm hzeroξ
    have hregular : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ y ∈ K, dist y q < δ → ⟪‖ξ‖⁻¹ • ξ,y-q⟫_ℝ ≤ ε*‖y-q‖ := by
      intro ε hε
      set c := |a.1| + |a.2| + 1 with hc
      have hcpos : 0 < c := by positivity
      have hη : 0 < ε*‖ξ‖/c := by positivity
      have h₁ := hd₁.hasFDerivAt.isLittleO.def hη
      have h₂ := hd₂.hasFDerivAt.isLittleO.def hη
      obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp (h₁.and h₂)
      refine ⟨δ,hδ,fun y hy hyq => ?_⟩
      obtain ⟨b₁,b₂⟩ := hball hyq
      rw [(hzero y hy).1,(hzero q hq).1,sub_self,zero_sub,norm_neg,Real.norm_eq_abs] at b₁
      rw [(hzero y hy).2,(hzero q hq).2,sub_self,zero_sub,norm_neg,Real.norm_eq_abs] at b₂
      rw [real_inner_smul_left,hξ,inner_add_left,real_inner_smul_left,real_inner_smul_left,
        SmoothLevel.inner_scalarGradient,SmoothLevel.inner_scalarGradient]
      have e₁ : a.1 * fderiv ℝ g₁ q (y-q) ≤ |a.1| * (ε*‖ξ‖/c*‖y-q‖) :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left b₁ (abs_nonneg _))
      have e₂ : a.2 * fderiv ℝ g₂ q (y-q) ≤ |a.2| * (ε*‖ξ‖/c*‖y-q‖) :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left b₂ (abs_nonneg _))
      have hsum : a.1 * fderiv ℝ g₁ q (y-q) + a.2 * fderiv ℝ g₂ q (y-q) ≤
          ‖ξ‖ * (ε*‖y-q‖) := by
        have hfrac : (|a.1| + |a.2|) * (ε*‖ξ‖/c*‖y-q‖) ≤ ‖ξ‖ * (ε*‖y-q‖) := by
          have hratio : (|a.1| + |a.2|)/c ≤ 1 := (div_le_one hcpos).mpr (by rw [hc]; linarith)
          have hnn : 0 ≤ ‖ξ‖ * (ε*‖y-q‖) := by positivity
          calc (|a.1| + |a.2|) * (ε*‖ξ‖/c*‖y-q‖)
              = (|a.1| + |a.2|)/c * (‖ξ‖ * (ε*‖y-q‖)) := by field_simp
            _ ≤ 1 * (‖ξ‖ * (ε*‖y-q‖)) := mul_le_mul_of_nonneg_right hratio hnn
            _ = _ := one_mul _
        linarith
      calc ‖ξ‖⁻¹ * (a.1 * fderiv ℝ g₁ q (y-q) + a.2 * fderiv ℝ g₂ q (y-q))
          ≤ ‖ξ‖⁻¹ * (‖ξ‖ * (ε*‖y-q‖)) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = ε*‖y-q‖ := by field_simp
    have hray := (NearestPoint.unit_ray_nearest_of_regular_normal hK R hR hreach hq hv hregular
      hpos hsmall).2.2.1
    rwa [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul] at hray

/-- At a nearest point the displacement is a combination of the gradients. -/
theorem exists_multiplier {U : Set E} (hU : IsOpen U) {g₁ g₂ : E → ℝ}
    (hg₁ : ContDiffOn ℝ ∞ g₁ U) (hg₂ : ContDiffOn ℝ ∞ g₂ U) (hsub : K ⊆ U)
    (hzero : ∀ y ∈ K, g₁ y = 0 ∧ g₂ y = 0)
    (hlevel : ∀ y ∈ U, g₁ y = 0 → g₂ y = 0 → y ∈ K) {x₀ y₀ : E} (hy₀ : y₀ ∈ K)
    (hsurj : Surjective fun w : E => (fderiv ℝ g₁ y₀ w,fderiv ℝ g₂ y₀ w))
    (hmin : ∀ q ∈ K, dist x₀ y₀ ≤ dist x₀ q) :
    ∃ a : ℝ × ℝ, offset g₁ g₂ (y₀,a) = x₀ := by
  have hyU := hsub hy₀
  have hs₁ := ((hg₁ y₀ hyU).contDiffAt (hU.mem_nhds hyU)).hasStrictFDerivAt (by simp)
  have hs₂ := ((hg₂ y₀ hyU).contDiffAt (hU.mem_nhds hyU)).hasStrictFDerivAt (by simp)
  have hf := hs₁.prodMk hs₂
  have hφ : HasStrictFDerivAt (fun y : E => ‖x₀-y‖^2)
      ((2 • innerSL ℝ (x₀-y₀)).comp (0 - ContinuousLinearMap.id ℝ E)) y₀ :=
    (hasStrictFDerivAt_norm_sq (x₀-y₀)).comp y₀
      ((hasStrictFDerivAt_const x₀ y₀).sub (hasStrictFDerivAt_id y₀))
  have hextr : IsLocalExtrOn (fun y : E => ‖x₀-y‖^2)
      {y | (g₁ y,g₂ y) = (g₁ y₀,g₂ y₀)} y₀ := by
    left
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [hU.mem_nhds hyU] with y hy hyS
    rw [(hzero y₀ hy₀).1,(hzero y₀ hy₀).2] at hyS
    have hyK := hlevel y hy (congrArg Prod.fst hyS) (congrArg Prod.snd hyS)
    have hd := hmin y hyK
    rw [dist_eq_norm,dist_eq_norm] at hd
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  obtain ⟨Λ,Λ₀,hne,hΛ⟩ := hextr.exists_linear_map_of_hasStrictFDerivAt hf hφ
  have hΛ₀ : Λ₀ ≠ 0 := by
    intro h0
    apply hne
    rw [h0]
    refine Prod.ext (LinearMap.ext fun c => ?_) rfl
    obtain ⟨w,rfl⟩ := hsurj c
    have h := hΛ w
    rw [h0,zero_smul,add_zero] at h
    exact h
  refine ⟨((2*Λ₀)⁻¹ * Λ (1,0),(2*Λ₀)⁻¹ * Λ (0,1)),?_⟩
  have hgoal : x₀ - y₀ = ((2*Λ₀)⁻¹ * Λ (1,0)) • SmoothLevel.scalarGradient g₁ y₀ +
      ((2*Λ₀)⁻¹ * Λ (0,1)) • SmoothLevel.scalarGradient g₂ y₀ := by
    apply ext_inner_right ℝ
    intro w
    have h := hΛ w
    have hsplit : (fderiv ℝ g₁ y₀ w,fderiv ℝ g₂ y₀ w) =
        fderiv ℝ g₁ y₀ w • ((1:ℝ),(0:ℝ)) + fderiv ℝ g₂ y₀ w • ((0:ℝ),(1:ℝ)) := by
      ext <;> simp
    change Λ (fderiv ℝ g₁ y₀ w,fderiv ℝ g₂ y₀ w) + Λ₀ • (2 • innerSL ℝ (x₀-y₀)) (0 - w) = 0 at h
    rw [hsplit,map_add,map_smul,map_smul] at h
    simp only [smul_eq_mul,smul_apply,innerSL_apply_apply,zero_sub,
      inner_neg_right,nsmul_eq_mul,Nat.cast_ofNat] at h
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
      SmoothLevel.inner_scalarGradient,SmoothLevel.inner_scalarGradient]
    field_simp
    linarith
  simp only [offset]
  rw [add_assoc,← hgoal]
  abel

include hK in
/-- The differential of the system is injective at a foot with multipliers
whose displacement is shorter than the reach. -/
theorem system_fderiv_injective (hR : 0 < R)
    (hreach : ∀ z ∈ thickening R K, ∃! q : E, q ∈ K ∧ dist z q = infDist z K)
    {U : Set E} (hU : IsOpen U) {g₁ g₂ : E → ℝ}
    (hg₁ : ContDiffOn ℝ ∞ g₁ U) (hg₂ : ContDiffOn ℝ ∞ g₂ U) (hsub : K ⊆ U)
    (hzero : ∀ y ∈ K, g₁ y = 0 ∧ g₂ y = 0)
    (hlevel : ∀ y ∈ U, g₁ y = 0 → g₂ y = 0 → y ∈ K) {y₀ : E} (hy₀ : y₀ ∈ K)
    (hsurj : Surjective fun w : E => (fderiv ℝ g₁ y₀ w,fderiv ℝ g₂ y₀ w))
    (a₀ : ℝ × ℝ) (hsmall : ‖offset g₁ g₂ (y₀,a₀) - y₀‖ < R) :
    Injective (fderiv ℝ (system g₁ g₂) (y₀,a₀)) := by
  have hyU := hsub hy₀
  have hc₁ := (hg₁ y₀ hyU).contDiffAt (hU.mem_nhds hyU)
  have hc₂ := (hg₂ y₀ hyU).contDiffAt (hU.mem_nhds hyU)
  have hd₁ := (hc₁.differentiableAt (by simp)).hasFDerivAt
  have hd₂ := (hc₂.differentiableAt (by simp)).hasFDerivAt
  have hΨ := ((contDiffAt_offset (p := (y₀,a₀)) hc₁ hc₂).differentiableAt (by simp)).hasFDerivAt
  set Ψ' := fderiv ℝ (offset g₁ g₂) (y₀,a₀) with hΨ'
  have hΘ : HasFDerivAt (system g₁ g₂)
      (Ψ'.prod (((fderiv ℝ g₁ y₀).comp (ContinuousLinearMap.fst ℝ E (ℝ × ℝ))).prod
        ((fderiv ℝ g₂ y₀).comp (ContinuousLinearMap.fst ℝ E (ℝ × ℝ))))) (y₀,a₀) :=
    hΨ.prodMk ((hd₁.comp (y₀,a₀) hasFDerivAt_fst).prodMk (hd₂.comp (y₀,a₀) hasFDerivAt_fst))
  rw [hΘ.fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨δy,δa⟩ hv
  have hv₀ : Ψ' (δy,δa) = 0 := congrArg Prod.fst hv
  have hv₁ : fderiv ℝ g₁ y₀ δy = 0 := congrArg (fun z : E × ℝ × ℝ => z.2.1) hv
  have hv₂ : fderiv ℝ g₂ y₀ δy = 0 := congrArg (fun z : E × ℝ × ℝ => z.2.2) hv
  -- the tangent direction vanishes
  have hδy : δy = 0 := by
    have hf := (hc₁.hasStrictFDerivAt (by simp)).prodMk (hc₂.hasStrictFDerivAt (by simp))
    have hf' : ((fderiv ℝ g₁ y₀).prod (fderiv ℝ g₂ y₀)).range = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    let κ := hf.implicitFunction _ _ hf' (g₁ y₀,g₂ y₀)
    have hκ : HasStrictFDerivAt κ ((fderiv ℝ g₁ y₀).prod (fderiv ℝ g₂ y₀)).ker.subtypeL 0 :=
      hf.to_implicitFunction hf'
    have hκ0 : κ 0 = y₀ := hf.implicitFunction_apply_image hf'
    let w : ((fderiv ℝ g₁ y₀).prod (fderiv ℝ g₂ y₀)).ker :=
      ⟨δy,LinearMap.mem_ker.mpr (Prod.ext hv₁ hv₂)⟩
    let c : ℝ → E := fun t => κ (t • w)
    have hline : HasDerivAt (fun t : ℝ => t • w) w 0 :=
      ((hasDerivAt_id (0:ℝ)).smul_const w).congr_deriv (one_smul ℝ w)
    have hc : HasDerivAt c δy 0 :=
      hκ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (zero_smul ℝ w).symm
    have hc0 : c 0 = y₀ := by simp only [c,zero_smul,hκ0]
    have hcK : ∀ᶠ t in 𝓝 (0:ℝ), c t ∈ K := by
      have hsmul : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
        have h := hline.continuousAt.tendsto
        rwa [zero_smul] at h
      have htend : Tendsto (fun t : ℝ => ((g₁ y₀,g₂ y₀),t • w)) (𝓝 0) (𝓝 ((g₁ y₀,g₂ y₀),0)) :=
        tendsto_const_nhds.prodMk_nhds hsmul
      have hlev := htend.eventually (hf.map_implicitFunction_eq hf')
      have hcU : ∀ᶠ t in 𝓝 (0:ℝ), c t ∈ U :=
        hc.continuousAt.eventually (hU.mem_nhds (hc0 ▸ hyU))
      filter_upwards [hlev,hcU] with t ht htU
      have h₁ : g₁ (c t) = g₁ y₀ := congrArg Prod.fst ht
      have h₂ : g₂ (c t) = g₂ y₀ := congrArg Prod.snd ht
      exact hlevel (c t) htU (h₁.trans (hzero y₀ hy₀).1) (h₂.trans (hzero y₀ hy₀).2)
    let X : ℝ → E := fun t => offset g₁ g₂ (c t,a₀ + t • δa)
    have hmult : HasDerivAt (fun t : ℝ => a₀ + t • δa) δa 0 :=
      (((hasDerivAt_id (0:ℝ)).smul_const δa).const_add a₀).congr_deriv (one_smul ℝ δa)
    have hX : HasDerivAt X 0 0 := by
      have h := hΨ.comp_hasDerivAt_of_eq 0 (HasDerivAt.prodMk hc hmult)
        (by simp only [hc0,zero_smul,add_zero])
      rwa [hv₀] at h
    have hX0 : X 0 = offset g₁ g₂ (y₀,a₀) := by simp only [X,hc0,zero_smul,add_zero]
    have hXsmall : ∀ᶠ t in 𝓝 (0:ℝ), ‖X t - c t‖ < R := by
      have hcont : ContinuousAt (fun t => ‖X t - c t‖) 0 :=
        (hX.continuousAt.sub hc.continuousAt).norm
      exact hcont.eventually (eventually_lt_nhds (by
        show ‖X 0 - c 0‖ < R
        rw [hX0,hc0]; exact hsmall))
    have hext : ∀ᶠ t in 𝓝 (0:ℝ), NearestPoint.extension hK R (X t) = c t := by
      filter_upwards [hcK,hXsmall] with t ht hts
      have htU := hsub ht
      exact extension_offset hK hR hreach hzero ht
        (((hg₁ _ htU).contDiffAt (hU.mem_nhds htU)).differentiableAt (by simp))
        (((hg₂ _ htU).contDiffAt (hU.mem_nhds htU)).differentiableAt (by simp)) _ hts
    have hdist : dist (offset g₁ g₂ (y₀,a₀)) y₀ < R := by rwa [dist_eq_norm]
    set r := (dist (offset g₁ g₂ (y₀,a₀)) y₀ + R)/2 with hr
    have hrR : r < R := by rw [hr]; linarith
    have hX0mem : X 0 ∈ thickening r K :=
      mem_thickening_iff.mpr ⟨y₀,hy₀,by rw [hX0,hr]; linarith⟩
    have hXmem : ∀ᶠ t in 𝓝 (0:ℝ), X t ∈ thickening r K :=
      hX.continuousAt.eventually (isOpen_thickening.mem_nhds hX0mem)
    have hL := NearestPoint.lipschitzOnWith_extension_of_reach hK R hR hreach hrR
    have hbound : ∀ᶠ t in 𝓝 (0:ℝ), ‖c t - c 0‖ ≤ R/(R-r) * ‖X t - X 0‖ := by
      filter_upwards [hext,hXmem] with t ht htm
      have h := hL.dist_le_mul _ htm _ hX0mem
      rw [ht,hext.self_of_nhds,dist_eq_norm,dist_eq_norm] at h
      exact h
    have hXo := hasDerivAt_iff_isLittleO_nhds_zero.mp hX
    have hczero : HasDerivAt c 0 0 := by
      apply hasDerivAt_iff_isLittleO_nhds_zero.mpr
      refine IsBigO.trans_isLittleO (IsBigO.of_bound (R/(R-r)) ?_) hXo
      filter_upwards [hbound] with t ht
      simpa only [zero_add,smul_zero,sub_zero] using ht
    exact hc.unique hczero
  -- the multiplier direction vanishes
  subst hδy
  have hcurve : HasDerivAt (fun t : ℝ => offset g₁ g₂ (y₀,a₀ + t • δa)) (Ψ' (0,δa)) 0 := by
    have hmult : HasDerivAt (fun t : ℝ => a₀ + t • δa) δa 0 :=
      (((hasDerivAt_id (0:ℝ)).smul_const δa).const_add a₀).congr_deriv (one_smul ℝ δa)
    exact hΨ.comp_hasDerivAt_of_eq 0 (HasDerivAt.prodMk (hasDerivAt_const (0:ℝ) y₀) hmult)
      (by simp only [zero_smul,add_zero])
  have hlinear : (fun t : ℝ => offset g₁ g₂ (y₀,a₀ + t • δa)) = fun t : ℝ =>
      offset g₁ g₂ (y₀,a₀) + t • (δa.1 • SmoothLevel.scalarGradient g₁ y₀ +
        δa.2 • SmoothLevel.scalarGradient g₂ y₀) := by
    funext t
    simp only [offset,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    module
  have hcurve' : HasDerivAt (fun t : ℝ => offset g₁ g₂ (y₀,a₀ + t • δa))
      (δa.1 • SmoothLevel.scalarGradient g₁ y₀ + δa.2 • SmoothLevel.scalarGradient g₂ y₀) 0 := by
    rw [hlinear]
    exact (((hasDerivAt_id (0:ℝ)).smul_const _).const_add _).congr_deriv (one_smul ℝ _)
  have hcomb : δa.1 • SmoothLevel.scalarGradient g₁ y₀ +
      δa.2 • SmoothLevel.scalarGradient g₂ y₀ = 0 := (hcurve'.unique hcurve).trans hv₀
  obtain ⟨w,hw⟩ := hsurj δa
  have hw₁ : fderiv ℝ g₁ y₀ w = δa.1 := congrArg Prod.fst hw
  have hw₂ : fderiv ℝ g₂ y₀ w = δa.2 := congrArg Prod.snd hw
  have hin := congrArg (fun z : E => ⟪z,w⟫_ℝ) hcomb
  simp only [inner_add_left,real_inner_smul_left,SmoothLevel.inner_scalarGradient,hw₁,hw₂,
    inner_zero_left] at hin
  have h₁ : δa.1 = 0 := by nlinarith [mul_self_nonneg δa.1,mul_self_nonneg δa.2]
  have h₂ : δa.2 = 0 := by nlinarith [mul_self_nonneg δa.1,mul_self_nonneg δa.2]
  exact Prod.ext rfl (Prod.ext h₁ h₂)

/-- The nearest-point map of a compact codimension-two regular level with
reach `R` is `C∞` at every point of the open tube of radius `R`. -/
theorem contDiffAt_extension (hR : 0 < R)
    (hreach : ∀ z ∈ thickening R K, ∃! q : E, q ∈ K ∧ dist z q = infDist z K)
    {U : Set E} (hU : IsOpen U) {g₁ g₂ : E → ℝ}
    (hg₁ : ContDiffOn ℝ ∞ g₁ U) (hg₂ : ContDiffOn ℝ ∞ g₂ U) (hsub : K ⊆ U)
    (hzero : ∀ y ∈ K, g₁ y = 0 ∧ g₂ y = 0)
    (hlevel : ∀ y ∈ U, g₁ y = 0 → g₂ y = 0 → y ∈ K)
    (hsurj : ∀ y ∈ K, Surjective fun w : E => (fderiv ℝ g₁ y w,fderiv ℝ g₂ y w))
    {x₀ : E} (hx₀ : x₀ ∈ thickening R K) :
    ContDiffAt ℝ ∞ (NearestPoint.extension hK R) x₀ := by
  obtain ⟨z,hz,-⟩ := mem_thickening_iff.mp hx₀
  have hne : K.Nonempty := ⟨z,hz⟩
  set y₀ := (NearestPoint.map hK R ⟨x₀,hx₀⟩).val with hy₀def
  have hy₀ : y₀ ∈ K := (NearestPoint.map hK R ⟨x₀,hx₀⟩).property
  have hdist : dist x₀ y₀ < R := by
    rw [hy₀def,NearestPoint.map_dist hK R ⟨x₀,hx₀⟩]
    exact (mem_thickening_iff_infDist_lt hne).mp hx₀
  obtain ⟨a₀,ha₀⟩ := exists_multiplier hU hg₁ hg₂ hsub hzero hlevel hy₀ (hsurj y₀ hy₀)
    (fun q hq => NearestPoint.map_dist_le hK R ⟨x₀,hx₀⟩ q hq)
  have hyU := hsub hy₀
  have hc₁ := (hg₁ y₀ hyU).contDiffAt (hU.mem_nhds hyU)
  have hc₂ := (hg₂ y₀ hyU).contDiffAt (hU.mem_nhds hyU)
  have hΘc : ContDiffAt ℝ ∞ (system g₁ g₂) (y₀,a₀) := contDiffAt_system hc₁ hc₂
  have hinj := system_fderiv_injective hK hR hreach hU hg₁ hg₂ hsub hzero hlevel hy₀
    (hsurj y₀ hy₀) a₀ (by rw [ha₀,← dist_eq_norm]; exact hdist)
  let A : (E × ℝ × ℝ) ≃L[ℝ] (E × ℝ × ℝ) :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ (system g₁ g₂) (y₀,a₀)).toLinearMap
      hinj).toContinuousLinearEquiv
  have hA : HasFDerivAt (system g₁ g₂) (A : (E × ℝ × ℝ) →L[ℝ] (E × ℝ × ℝ)) (y₀,a₀) := by
    have hcoe : (A : (E × ℝ × ℝ) →L[ℝ] (E × ℝ × ℝ)) = fderiv ℝ (system g₁ g₂) (y₀,a₀) :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [hcoe]
    exact (hΘc.differentiableAt (by simp)).hasFDerivAt
  have himage : system g₁ g₂ (y₀,a₀) = (x₀,0,0) := by
    simp only [system,ha₀,(hzero y₀ hy₀).1,(hzero y₀ hy₀).2]
  let ι := hΘc.localInverse hA (by simp)
  have hι : ContDiffAt ℝ ∞ ι (x₀,0,0) := himage ▸ hΘc.to_localInverse hA (by simp)
  have hι₀ : ι (x₀,0,0) = (y₀,a₀) := himage ▸ hΘc.localInverse_apply_image hA (by simp)
  have hemb : ContDiffAt ℝ ∞ (fun x : E => (x,(0:ℝ),(0:ℝ))) x₀ :=
    contDiffAt_id.prodMk contDiffAt_const
  have hfoot : ContDiffAt ℝ ∞ (fun x : E => (ι (x,0,0)).1) x₀ := (hι.comp x₀ hemb).fst
  have hright : ∀ᶠ x in 𝓝 x₀, system g₁ g₂ (ι (x,0,0)) = (x,0,0) := by
    have h := (hΘc.hasStrictFDerivAt' hA (by simp)).eventually_right_inverse
    rw [himage] at h
    exact hemb.continuousAt.eventually h
  have hinU : ∀ᶠ x in 𝓝 x₀, (ι (x,0,0)).1 ∈ U :=
    hfoot.continuousAt.eventually (hU.mem_nhds (by
      show (ι (x₀,0,0)).1 ∈ U
      rw [hι₀]; exact hyU))
  have hshort : ∀ᶠ x in 𝓝 x₀, ‖x - (ι (x,0,0)).1‖ < R := by
    have hcont : ContinuousAt (fun x : E => ‖x - (ι (x,0,0)).1‖) x₀ :=
      (continuousAt_id.sub hfoot.continuousAt).norm
    exact hcont.eventually (eventually_lt_nhds (by
      simp only [hι₀]; rw [← dist_eq_norm]; exact hdist))
  apply hfoot.congr_of_eventuallyEq
  filter_upwards [hright,hinU,hshort] with x hx hxU hxs
  have hoff : offset g₁ g₂ (ι (x,0,0)) = x := congrArg Prod.fst hx
  have h₁ : g₁ (ι (x,0,0)).1 = 0 := congrArg (fun z : E × ℝ × ℝ => z.2.1) hx
  have h₂ : g₂ (ι (x,0,0)).1 = 0 := congrArg (fun z : E × ℝ × ℝ => z.2.2) hx
  have hfootK := hlevel _ hxU h₁ h₂
  have h := extension_offset hK hR hreach hzero hfootK
    (((hg₁ _ hxU).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
    (((hg₂ _ hxU).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)) (ι (x,0,0)).2
    (by rw [show ((ι (x,0,0)).1,(ι (x,0,0)).2) = ι (x,0,0) from rfl,hoff]; exact hxs)
  rw [show ((ι (x,0,0)).1,(ι (x,0,0)).2) = ι (x,0,0) from rfl,hoff] at h
  exact h

/-- The nearest-point map is `C∞` on the open tube. -/
theorem contDiffOn_extension (hR : 0 < R)
    (hreach : ∀ z ∈ thickening R K, ∃! q : E, q ∈ K ∧ dist z q = infDist z K)
    {U : Set E} (hU : IsOpen U) {g₁ g₂ : E → ℝ}
    (hg₁ : ContDiffOn ℝ ∞ g₁ U) (hg₂ : ContDiffOn ℝ ∞ g₂ U) (hsub : K ⊆ U)
    (hzero : ∀ y ∈ K, g₁ y = 0 ∧ g₂ y = 0)
    (hlevel : ∀ y ∈ U, g₁ y = 0 → g₂ y = 0 → y ∈ K)
    (hsurj : ∀ y ∈ K, Surjective fun w : E => (fderiv ℝ g₁ y w,fderiv ℝ g₂ y w)) :
    ContDiffOn ℝ ∞ (NearestPoint.extension hK R) (thickening R K) := fun _ hx =>
  (contDiffAt_extension hK hR hreach hU hg₁ hg₂ hsub hzero hlevel hsurj hx).contDiffWithinAt

include hK in
/-- The squared distance to a compact codimension-two regular level with
reach `R` is `C∞` on the open tube of radius `R`, including on the level. -/
theorem contDiffOn_infDist_sq (hR : 0 < R)
    (hreach : ∀ z ∈ thickening R K, ∃! q : E, q ∈ K ∧ dist z q = infDist z K)
    {U : Set E} (hU : IsOpen U) {g₁ g₂ : E → ℝ}
    (hg₁ : ContDiffOn ℝ ∞ g₁ U) (hg₂ : ContDiffOn ℝ ∞ g₂ U) (hsub : K ⊆ U)
    (hzero : ∀ y ∈ K, g₁ y = 0 ∧ g₂ y = 0)
    (hlevel : ∀ y ∈ U, g₁ y = 0 → g₂ y = 0 → y ∈ K)
    (hsurj : ∀ y ∈ K, Surjective fun w : E => (fderiv ℝ g₁ y w,fderiv ℝ g₂ y w)) :
    ContDiffOn ℝ ∞ (fun z : E => infDist z K ^ 2) (thickening R K) := by
  intro x hx
  have hext := contDiffAt_extension hK hR hreach hU hg₁ hg₂ hsub hzero hlevel hsurj hx
  have hsq : ContDiffAt ℝ ∞ (fun z : E => ‖z - NearestPoint.extension hK R z‖^2) x :=
    (contDiffAt_id.sub hext).norm_sq ℝ
  apply (hsq.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [isOpen_thickening.mem_nhds hx] with z hz
  rw [NearestPoint.extension_of_mem hK hz,← dist_eq_norm,NearestPoint.map_dist hK R ⟨z,hz⟩]

end ExtendibilityPaper.SectionNine.StandardMerging.RegularPair

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.RegularPair.extension_offset,
      ``ExtendibilityPaper.SectionNine.StandardMerging.RegularPair.exists_multiplier,
      ``ExtendibilityPaper.SectionNine.StandardMerging.RegularPair.system_fderiv_injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.RegularPair.contDiffAt_extension,
      ``ExtendibilityPaper.SectionNine.StandardMerging.RegularPair.contDiffOn_extension,
      ``ExtendibilityPaper.SectionNine.StandardMerging.RegularPair.contDiffOn_infDist_sq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
