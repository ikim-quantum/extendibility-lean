import ExtendibilityPaper.SectionNine.MergingInnerAttachStart
import ExtendibilityPaper.SectionNine.MergingInnerAttachSeedRadial
import ExtendibilityPaper.SectionNine.MergingSmoothRimDistance

/-!
# The raised rim-distance excess near the rim sphere of the stereographic cap

In the chart `attachingChart`, with `G = raisedExcess = dist(chart v, rim)² - (b/2)²` and
`R = capRadius`:

* **Foot lower bound.** The ambient latitude coordinate `rimLatitude` of the stereographic
  normal chart vanishes on the physical rim and equals `‖v‖² - R²` at the foot of `v`. It
  is locally Lipschitz near a rim point, and the nearest rim point of a nearby foot lies
  in the same ball, so `|‖v‖² - R²| ≤ K · footRimDistance v` near every `v₀` with
  `‖v₀‖ = R`. No global bi-Lipschitz statement is used.
* **Quadratic lower bound.** With `raisedExcess_bounds`, `(‖v‖² - R²)² ≤ C · G v` near
  every such `v₀`.
* **Smoothness.** `G` is `C∞` on the open set `seedDomain` of chart points within distance
  `s` of the rim, which contains the sphere `‖v‖ = R`.
* **Collar.** Hence there is `η > 0` such that `G` is smooth on the closed annulus
  `|‖v‖ - R| ≤ η`, its second radial derivative is positive there, and
  `DG(v)·v < 0` for `R - η ≤ ‖v‖ < R`: `G` strictly increases inward along every ray.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff Manifold InnerProductSpace NNReal

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
  (curv : F.toImmersedRegion.CurvatureBound ν s)

/-! ### The foot in the stereographic normal chart -/

include hs in
/-- The foot of a chart point has normal coordinates `(v, 0)`. -/
theorem rimChart_symm_foot (j : Bool) (v : normalHyperplane (capAxis i j)) :
    F.stereographicBoundaryParam (capAxis i j) (capAxis_norm i j) v ∈
        (rimChart F i j ν tube curv).target ∧
      (rimChart F i j ν tube curv).symm
        (F.stereographicBoundaryParam (capAxis i j) (capAxis_norm i j) v) = (v, 0) := by
  let e := rimChart F i j ν tube curv
  have hsource : (v, (0:ℝ)) ∈ e.source := ⟨trivial, by constructor <;> linarith⟩
  have himage : e (v, 0) = F.stereographicBoundaryParam (capAxis i j) (capAxis_norm i j) v := by
    change F.stereographicBoundaryParam (capAxis i j) (capAxis_norm i j) v + (0:ℝ) • _ = _
    rw [zero_smul, add_zero]
  exact ⟨himage ▸ e.map_source hsource, by rw [← himage]; exact e.left_inv hsource⟩

include hs in
/-- The latitude coordinate of the foot is `‖v‖² - R²`. -/
theorem rimLatitude_foot (j : Bool) (v : normalHyperplane (capAxis i j)) :
    rimLatitude F i j ν tube curv
        (F.stereographicBoundaryParam (capAxis i j) (capAxis_norm i j) v) =
      ‖v‖^2 - capRadius^2 := by
  unfold rimLatitude
  rw [(rimChart_symm_foot F i ν hs tube curv j v).2]

/-! ### The local foot lower bound -/

include hs in
/-- Near a rim point the latitude coordinate is bounded by a multiple of the distance to
the rim: it is locally Lipschitz, vanishes on the rim, and the nearest rim point of a
nearby point lies in the same ball. -/
theorem exists_latitude_le_rim_distance (j : Bool) {z₀ : Ambient d}
    (hz₀ : z₀ ∈ F.boundaryMap '' rim i j) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ r > 0, ∀ x ∈ ball z₀ r,
      |rimLatitude F i j ν tube curv x| ≤ K * infDist x (F.boundaryMap '' rim i j) := by
  have hzt := (rimImage_chart F i j ν tube curv hs hz₀).1
  have hC : ContDiffAt ℝ 1 (rimLatitude F i j ν tube curv) z₀ :=
    ((contDiffOn_rimLatitude F i j ν tube curv).contDiffAt
      ((rimChart F i j ν tube curv).open_target.mem_nhds hzt)).of_le (by simp)
  obtain ⟨K, t, ht, hLip⟩ := hC.exists_lipschitzOnWith
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨K, K.coe_nonneg, r/2, half_pos hr, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := (isCompact_rimImage F i j).exists_infDist_eq_dist ⟨z₀, hz₀⟩ x
  have hxz : dist x z₀ < r/2 := hx
  have hxy' : dist x y ≤ dist x z₀ := by
    rw [← hxy]; exact infDist_le_dist_of_mem hz₀
  have hyt : y ∈ t := hrt (by
    rw [mem_ball]
    have := dist_triangle y x z₀
    rw [dist_comm y x] at this
    linarith)
  have hxt : x ∈ t := hrt (by rw [mem_ball]; linarith)
  have hLy : rimLatitude F i j ν tube curv y = 0 :=
    (rimImage_chart F i j ν tube curv hs hy).2.2
  have h := hLip.dist_le_mul x hxt y hyt
  rw [Real.dist_eq, hLy, sub_zero, ← hxy] at h
  exact h

include hs tube curv in
/-- **Local foot lower bound.** Near a chart point on the rim sphere, the defect
`|‖v‖² - R²|` is bounded by a multiple of the distance of the foot to the physical rim. -/
theorem exists_foot_lower_bound (j : Bool) {v₀ : normalHyperplane (capAxis i j)}
    (hv₀ : ‖v₀‖ = capRadius) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ v in 𝓝 v₀, |‖v‖^2 - capRadius^2| ≤ K * footRimDistance F i j v := by
  have hz₀ : F.stereographicBoundaryParam (capAxis i j) (capAxis_norm i j) v₀ ∈
      F.boundaryMap '' rim i j :=
    ⟨_, (inverseStereoSphere_mem_rim i j v₀).mpr (by rw [hv₀]), rfl⟩
  obtain ⟨K, hK, r, hr, hball⟩ := exists_latitude_le_rim_distance F i ν hs tube curv j hz₀
  refine ⟨K, hK, ?_⟩
  have hcont := (F.contDiff_stereographicBoundaryParam (capAxis i j)
    (capAxis_norm i j)).continuous.continuousAt (x := v₀)
  filter_upwards [hcont (ball_mem_nhds _ hr)] with v hv
  have h := hball _ hv
  rw [rimLatitude_foot F i ν hs tube curv j v] at h
  exact h

include hs curv in
/-- **Local quadratic lower bound for the excess.** -/
theorem exists_quadratic_lower_bound (hd : 2 ≤ d) (j : Bool) {b : ℝ} (hb : 0 < b)
    (hbs : b ≤ s/4) {v₀ : normalHyperplane (capAxis i j)} (hv₀ : ‖v₀‖ = capRadius) :
    ∃ C > 0, ∀ᶠ v in 𝓝 v₀,
      (‖v‖^2 - capRadius^2)^2 ≤ C * raisedExcess F i ν hs tube j b v := by
  obtain ⟨K, hK, hev⟩ := exists_foot_lower_bound F i ν hs tube curv j hv₀
  refine ⟨8/7 * K^2 + 1, by positivity, ?_⟩
  filter_upwards [hev] with v hv
  have hb1 := (raisedExcess_bounds F i ν hs tube hd j hb hbs v).1
  have hfac : (7/8 : ℝ) ≤ 1 - b/2/s := by
    have : b/2/s ≤ 1/8 := by rw [div_le_iff₀ hs]; linarith
    linarith
  have hG := raisedExcess_nonneg F i ν hs tube hd j hb hbs v
  have hδ := footRimDistance_nonneg F i j v
  have hsq : (‖v‖^2 - capRadius^2)^2 ≤ (K * footRimDistance F i j v)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  have h78 : 7/8 * footRimDistance F i j v^2 ≤ raisedExcess F i ν hs tube j b v := by
    nlinarith [sq_nonneg (footRimDistance F i j v)]
  have hK2 := mul_nonneg (sq_nonneg K) (sub_nonneg.mpr h78)
  nlinarith

/-! ### Smoothness -/

/-- The chart points whose raised image is within distance `s` of the physical rim. -/
def seedDomain (j : Bool) (b : ℝ) : Set (normalHyperplane (capAxis i j)) :=
  attachingChart F i ν hs tube j b ⁻¹' thickening s (F.boundaryMap '' rim i j)

theorem isOpen_seedDomain (j : Bool) (b : ℝ) : IsOpen (seedDomain F i ν hs tube j b) :=
  isOpen_thickening.preimage (contDiff_attachingChart F i ν hs tube j b).continuous

include curv in
/-- **The excess is `C∞` near the raised rim**, in fact wherever the raised point is within
the reach of the rim. -/
theorem contDiffOn_raisedExcess (j : Bool)
    (hΓ : HasReach (F.boundaryMap '' rim i j) s) (b : ℝ) :
    ContDiffOn ℝ ∞ (raisedExcess F i ν hs tube j b) (seedDomain F i ν hs tube j b) := by
  have h := (contDiffOn_rim_infDist_sq F i j ν tube curv hs hΓ).comp
    (contDiff_attachingChart F i ν hs tube j b).contDiffOn (fun v hv => hv)
  exact h.sub contDiffOn_const

/-- Chart points with excess below `s² - (b/2)²` lie in the smoothness domain. -/
theorem mem_seedDomain_of_excess_lt (hd : 2 ≤ d) (j : Bool) {b : ℝ}
    {v : normalHyperplane (capAxis i j)}
    (h : raisedExcess F i ν hs tube j b v < s^2 - (b/2)^2) :
    v ∈ seedDomain F i ν hs tube j b := by
  unfold raisedExcess raisedRimDistanceSq at h
  have hlt : infDist (attachingChart F i ν hs tube j b v) (F.boundaryMap '' rim i j) < s :=
    lt_of_pow_lt_pow_left₀ 2 hs.le (by linarith)
  exact (mem_thickening_iff_infDist_lt (physical_rim_nonempty F i hd j)).mpr hlt

/-- The rim sphere lies in the smoothness domain. -/
theorem sphere_subset_seedDomain (hd : 2 ≤ d) (j : Bool) {b : ℝ} (hb : 0 < b) (hbs : b ≤ s/4) :
    sphere (0 : normalHyperplane (capAxis i j)) capRadius ⊆ seedDomain F i ν hs tube j b := by
  intro v hv
  apply mem_seedDomain_of_excess_lt F i ν hs tube hd j
  rw [raisedExcess_eq_zero_of_foot_mem_rim F i ν hs tube hd j hb hbs
    ((inverseStereoSphere_mem_rim i j v).mpr (by rw [mem_sphere_zero_iff_norm.mp hv]))]
  nlinarith

/-! ### The collar -/

include curv in
/-- **The radial collar of the excess at the rim sphere.** There is `η ∈ (0, R)` such that
on the closed annulus `|‖v‖ - R| ≤ η` the excess is smooth and has positive second radial
derivative, and its radial derivative is negative on `R - η ≤ ‖v‖ < R` and positive on
`R < ‖v‖ ≤ R + η`. -/
theorem exists_seed_collar (hd : 2 ≤ d) (j : Bool)
    (hΓ : HasReach (F.boundaryMap '' rim i j) s) {b : ℝ} (hb : 0 < b) (hbs : b ≤ s/4) :
    ∃ η > 0, η < capRadius ∧
      (∀ v : normalHyperplane (capAxis i j), |‖v‖ - capRadius| ≤ η →
        v ∈ seedDomain F i ν hs tube j b) ∧
      (∀ v : normalHyperplane (capAxis i j), |‖v‖ - capRadius| ≤ η →
        0 < fderiv ℝ (Seed.radialDeriv (raisedExcess F i ν hs tube j b)) v v) ∧
      (∀ v : normalHyperplane (capAxis i j), capRadius - η ≤ ‖v‖ → ‖v‖ < capRadius →
        fderiv ℝ (raisedExcess F i ν hs tube j b) v v < 0) ∧
      (∀ v : normalHyperplane (capAxis i j), capRadius < ‖v‖ → ‖v‖ ≤ capRadius + η →
        0 < fderiv ℝ (raisedExcess F i ν hs tube j b) v v) :=
  Seed.exists_radial_collar capRadius_pos (isOpen_seedDomain F i ν hs tube j b)
    (contDiffOn_raisedExcess F i ν hs tube curv j hΓ b)
    (sphere_subset_seedDomain F i ν hs tube hd j hb hbs)
    (raisedExcess_nonneg F i ν hs tube hd j hb hbs)
    (fun v hv => raisedExcess_eq_zero_of_foot_mem_rim F i ν hs tube hd j hb hbs
      ((inverseStereoSphere_mem_rim i j v).mpr (by rw [mem_sphere_zero_iff_norm.mp hv])))
    (fun v₀ hv₀ => exists_quadratic_lower_bound F i ν hs tube curv hd j hb hbs
      (mem_sphere_zero_iff_norm.mp hv₀))

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
