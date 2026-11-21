import ExtendibilityPaper.Geometry.NearestPointRay
import ExtendibilityPaper.Geometry.NearestPointLevel
import ExtendibilityPaper.SectionTen.WeakBallPreparation

/-! Boundary regularity of the windows of the preparation statements.

The windows `B̃ = B^{+ℓ}` used after Lemma 10.17 are open neighborhoods
`Ba_t(f̃(S_±))` of a hemisphere of a smooth replacement. Their boundary is
two spherical-type caps joined by a tube around the equator. It is not
`C²`: a normal curvature jumps across the seam. It is `C^{1,1}` with
curvature radius at least `min(t, R - t)`, where `R` is the tameness radius
of `f̃`. The footnote to the definition of a tame hypersurface in the
manuscript admits this regularity.

`HasRollingBalls U ρ` states the two-sided rolling-ball condition: every
frontier point of `U` lies on the sphere of a ball of radius `ρ` inside `U`
and on the sphere of a ball of radius `ρ` disjoint from `U`. For an open
set this is the metric form of a `C^{1,1}` boundary with curvature radius
at least `ρ` and an embedded two-sided normal tube of that radius. That
equivalence is classical and is not formalized here.

* `hasRollingBalls_thickening`: the open `t`-neighborhood of a compact set
  of reach at least `R > t` has rolling balls of every radius
  `ρ ≤ min(t, R - t)`.
* `lowerPatch_window_hasRollingBalls`, `upperPatch_window_hasRollingBalls`:
  the hemisphere windows of a tame smooth disk.
* `weak_rolling_ball_preparation`: the weak form of the first preparation
  statement, with Eq. `eq:supps_assumption_v2` assumed only for windows
  `B̃ = B^{+ℓ}` which are topological balls with rolling balls of radius
  `a + ℓ`. -/

noncomputable section
namespace ExtendibilityPaper.Geometry
open Set Metric

/-- Two-sided rolling balls of radius `ρ` at every frontier point. -/
def HasRollingBalls {E : Type*} [PseudoMetricSpace E] (U : Set E) (ρ : ℝ) : Prop :=
  ∀ x ∈ frontier U, (∃ c, dist c x = ρ ∧ ball c ρ ⊆ U) ∧
    ∃ c, dist c x = ρ ∧ Disjoint (ball c ρ) U

section Thickening
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- **Neighborhoods below the reach have two-sided rolling balls.** -/
theorem hasRollingBalls_thickening {S : Set E} (hS : IsCompact S) {R t ρ : ℝ}
    (reach : HasReach S R) (ht : 0 < t) (hρ : 0 < ρ) (hρt : ρ ≤ t) (hρR : ρ ≤ R - t) :
    HasRollingBalls (thickening t S) ρ := by
  intro x hx
  rw [NearestPoint.frontier_thickening_eq_infDist_level S ht] at hx
  have level : infDist x S = t := hx
  have hne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, infDist_empty] at level
    exact ht.ne level
  obtain ⟨p, hp, hpx⟩ := hS.exists_infDist_eq_dist hne x
  have dxp : dist x p = t := hpx ▸ level
  let u : E := (1/t) • (x - p)
  have hu : ‖u‖ = 1 := by
    have : ‖x - p‖ = t := by rw [← dist_eq_norm]; exact dxp
    simp only [u, norm_smul, Real.norm_eq_abs, this]
    rw [abs_of_pos (by positivity)]
    field_simp
  have hxu : x = p + t • u := by
    simp only [u, smul_smul]
    rw [mul_one_div_cancel ht.ne', one_smul]
    abel
  have distRay (a b : ℝ) : dist (p + a • u) (p + b • u) = |a - b| := by
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs]
  have distBase (a : ℝ) : dist (p + a • u) p = |a| := by
    simpa using distRay a 0
  refine ⟨⟨p + (t - ρ) • u, ?_, ?_⟩, ⟨p + (t + ρ) • u, ?_, ?_⟩⟩
  · rw [hxu, distRay, abs_of_neg (by linarith)]
    ring
  · intro y hy
    refine mem_thickening_iff.mpr ⟨p, hp, ?_⟩
    have h1 := dist_triangle y (p + (t - ρ) • u) p
    rw [distBase, abs_of_nonneg (by linarith)] at h1
    have h2 : dist y (p + (t - ρ) • u) < ρ := mem_ball.mp hy
    linarith
  · rw [hxu, distRay, abs_of_pos (by linarith)]
    ring
  · rw [Set.disjoint_left]
    intro y hy hyU
    have h2 : dist y (p + (t + ρ) • u) < ρ := mem_ball.mp hy
    have h3 : infDist y S < t := (mem_thickening_iff_infDist_lt hne).mp hyU
    have h4 : 0 ≤ infDist y S := infDist_nonneg
    have h5 : 0 ≤ dist y (p + (t + ρ) • u) := dist_nonneg
    set δ : ℝ := t + ρ - (infDist y S + dist y (p + (t + ρ) • u)) with hδ
    have δpos : 0 < δ := by linarith
    have ray := NearestPoint.infDist_unit_ray hS R reach hp hu ht (by linarith)
      (hxu ▸ level) (t + ρ - δ/4) ⟨by linarith, by linarith⟩
    have h6 : infDist (p + (t + ρ - δ/4) • u) S ≤
        infDist y S + dist (p + (t + ρ - δ/4) • u) y := infDist_le_infDist_add_dist
    have h7 := dist_triangle (p + (t + ρ - δ/4) • u) (p + (t + ρ) • u) y
    rw [distRay, abs_of_neg (by linarith)] at h7
    have h8 := dist_comm (p + (t + ρ) • u) y
    linarith
end Thickening

namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d) {R t : ℝ}

/-- The window `Ba_t(F(S_-))` has two-sided rolling balls of radius
`min(t, R - t)`. -/
theorem lowerPatch_window_hasRollingBalls (h : F.IsTameBoundary R)
    (hΓ : HasReach (F.equator i) R) (ht : 0 < t) (htR : t < R) :
    HasRollingBalls (thickening t (F.lowerPatch i)) (min t (R - t)) :=
  hasRollingBalls_thickening (F.isCompact_lowerPatch i) (F.lowerPatch_hasReach i h hΓ) ht
    (lt_min ht (by linarith)) (min_le_left _ _) (min_le_right _ _)

/-- The window `Ba_t(F(S_+))` has two-sided rolling balls of radius
`min(t, R - t)`. -/
theorem upperPatch_window_hasRollingBalls (h : F.IsTameBoundary R)
    (hΓ : HasReach (F.equator i) R) (ht : 0 < t) (htR : t < R) :
    HasRollingBalls (thickening t (F.upperPatch i)) (min t (R - t)) :=
  hasRollingBalls_thickening (F.isCompact_upperPatch i) (F.upperPatch_hasReach i h hΓ) ht
    (lt_min ht (by linarith)) (min_le_left _ _) (min_le_right _ _)

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

namespace ExtendibilityPaper.SectionTen
open FiniteSystem Geometry Geometry.TameGrowth Geometry.RoundBall GeometricCircuitRecovery
open LocalHamiltonian Set Metric
open Geometry.MicroRecipe (Configuration HalfLipschitzPair)

variable {n : ℕ} {ι : Type*} (center : Ambient (n+1))
variable (S : AmbientSpinSystem.{0,0} (Ambient (n+1))) (K : LocalHamiltonian S.siteBasis ι)
variable {r target : ℝ}

local notation "hostV" => (isBounded_ball (x:=center) (r:=target+2*r))
local notation "hostW" => S.regionSites (ball center (target+2*r)) isBounded_ball
local notation "hostK" => LocalHamiltonian.nontrivialOn (H:=S.siteBasis) K
  (S.regionSites (ball center (target+2*r)) isBounded_ball)

/-- **Preparation from the support condition on topological balls with
rolling balls of radius `a + ℓ`, finitely many terms in the host.** -/
theorem weak_rolling_ball_preparation_of_finite
    [Finite {i // K.support i ⊆ S.regionSites (ball center (target+2*r)) isBounded_ball}]
    {r₀ a ℓ rH : ℝ} (hr : 0 < r) (hT : r ≤ target)
    (hr₀pos : 0 < r₀) (hr₀ : r₀ ≤ r/(294912*(packingBound (n+1) 32 : ℝ)^2))
    (hrH : 0 ≤ rH) (ha : rH < a) (hℓ : 0 < ℓ)
    (hsize : a + ℓ ≤ rawRecipeReplacementConstant n*r₀)
    (hc : K.CommutingOn hostW) (w : QState (Basis S.siteBasis hostW)) (hw : K.ZeroEnergy w)
    (hdiam : ∀ i, K.Q i ≠ 1 → K.support i ⊆ hostW →
      ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (S.position x) (S.position y) ≤ rH)
    (hsupp : ∀ (B Bhat : Set (Ambient (n+1))) (c : Ambient (n+1))
      (hB : B ⊆ thickening ℓ B) (hBhat : thickening ℓ B ⊆ Bhat),
      Nonempty (thickening ℓ B ≃ₜ ball (0 : Ambient (n+1)) 1) →
      HasRollingBalls (thickening ℓ B) (a + ℓ) →
      Bhat ⊆ ball c r → ball c r ⊆ ball center (target+2*r) →
      (hostK).SupportCondition (sites_mono (H:=S) hostV hB)
        (sites_mono (H:=S) hostV (hB.trans hBhat))) :
    SequentialGroundPreparation center S K (r:=r) (target:=target) := by
  have ha0 : 0 < a := hrH.trans_lt ha
  have hcpos : 0 < rawRecipeReplacementConstant n*r₀ :=
    mul_pos (rawRecipeReplacementConstant_pos n) hr₀pos
  refine ground_preparation_of_window_thinnings center S K hr hT hr₀pos hr₀ hc w hw hdiam ?_
  intro gate hgate
  obtain ⟨cfg, hcfg, he, c, hcs, hball, hhost⟩ := hgate
  obtain ⟨f, rfl⟩ :=
    MicroRecipe.standardScheduledConfigurations_subset_halfLipschitzConfigurations n r₀ r hcfg
  obtain ⟨F, hF⟩ := scheduled_replacement_exists hr hr₀pos hr₀ f
  have hstr := hF.stronger a ha0 (by linarith)
  have hwin := hF.collar_subset_input ha0 hℓ hsize
  have hballs := hF.lower_windows_are_balls ha0 hℓ (by linarith)
  have htame : HasRollingBalls (thickening ℓ (F.configuration (Fin.last n) a).input) (a + ℓ) := by
    rw [F.configuration_input, thickening_thickening hℓ ha0]
    exact hasRollingBalls_thickening (F.isCompact_lowerPatch (Fin.last n))
      (F.lowerPatch_hasReach (Fin.last n) hF.tame hF.reach) (by linarith) (by linarith)
      (by linarith) (by linarith)
  have hBhat : thickening ℓ (F.configuration (Fin.last n) a).input ∪
      ((F.configuration (Fin.last n) a).input ∪
        (((F.configuration (Fin.last n) a).input ∪ (F.configuration (Fin.last n) a).C) \
          (F.configuration (Fin.last n) a).input)) ⊆ ball c r := by
    intro x hx
    apply hball
    have hin : (F.configuration (Fin.last n) a).input ⊆ (f.configuration r₀).support :=
      fun y hy => (f.configuration r₀).input_subset_support (hstr.input_subset hy)
    rcases hx with h | h | h
    · exact (f.configuration r₀).input_subset_support (hwin h)
    · exact hin h
    · rcases h.1 with h1 | h1
      · exact hin h1
      · exact hstr.support_subset ((F.configuration (Fin.last n) a).C_subset_support h1)
  rw [he]
  exact ⟨retainThinning center S K hℓ f (F.configuration (Fin.last n) a) hstr
    (F.configuration (Fin.last n) a).input (Subset.refl _) hwin
    (fun x hx y hxy => F.configuration_gap _ ha0 (hx.1.resolve_left hx.2) (hxy.trans_lt ha))
    (windowSupportCondition_of_sets hostV _
      (hsupp (F.configuration (Fin.last n) a).input _ c (self_subset_thickening hℓ _)
        subset_union_left hballs.2 htame hBhat hhost))⟩

set_option maxHeartbeats 2000000 in
/-- **The first preparation statement after Lemma 10.17, weak form, with the
regularity of the windows stated.** The hypotheses are those of
`weak_ball_preparation`, with Eq. `eq:supps_assumption_v2` assumed only for
those `B` whose neighborhood `B̃ = B^{+ℓ}` is homeomorphic to the open unit
ball and has two-sided rolling balls of radius `a + ℓ`. -/
theorem weak_rolling_ball_preparation {r₀ a ℓ rH : ℝ} (hr : 0 < r) (hT : r ≤ target)
    (hr₀pos : 0 < r₀) (hr₀ : r₀ ≤ r/(294912*(packingBound (n+1) 32 : ℝ)^2))
    (hrH : 0 ≤ rH) (ha : rH < a) (hℓ : 0 < ℓ)
    (hsize : a + ℓ ≤ rawRecipeReplacementConstant n*r₀)
    (hinj : Set.InjOn K.support {i | K.Q i ≠ 1})
    (hc : K.CommutingOn hostW) (w : QState (Basis S.siteBasis hostW)) (hw : K.ZeroEnergy w)
    (hdiam : ∀ i, K.Q i ≠ 1 → K.support i ⊆ hostW →
      ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (S.position x) (S.position y) ≤ rH)
    (hsupp : haveI := finite_nonzero_sites S K hinj hostW
      ∀ (B Bhat : Set (Ambient (n+1))) (c : Ambient (n+1))
      (hB : B ⊆ thickening ℓ B) (hBhat : thickening ℓ B ⊆ Bhat),
      Nonempty (thickening ℓ B ≃ₜ ball (0 : Ambient (n+1)) 1) →
      HasRollingBalls (thickening ℓ B) (a + ℓ) →
      Bhat ⊆ ball c r → ball c r ⊆ ball center (target+2*r) →
      (LocalHamiltonian.nontrivialOn (H:=S.siteBasis)
        (LocalHamiltonian.nonzero (H:=S.siteBasis) K) hostW).SupportCondition
        (sites_mono (H:=S) hostV hB) (sites_mono (H:=S) hostV (hB.trans hBhat))) :
    haveI := finite_nonzero_sites S K hinj hostW
    ∃ plan : (LocalHamiltonian.nontrivialOn (H:=S.siteBasis)
        (LocalHamiltonian.nonzero (H:=S.siteBasis) K) hostW).GrowthSequence hostW
        (sites (H:=S) hostV (closedBall center
          (r - scheduleGrowth (packingBound (n+1) 32) (macroNetScale r))))
        (sites (H:=S) hostV (closedBall center target)),
      (plan.geometric.length : ℝ) ≤ 12288*(packingBound (n+1) 32 : ℝ)^2*(target/r) ∧
      (∀ i : S.Site, siteActivity plan.geometric i ≤ 9*packingBound (n+1) 32) ∧
      (∀ ρ, K.ZeroEnergy ρ → K.ZeroEnergy (plan.channel.mapState ρ)) ∧
      K.ZeroEnergy (plan.channel.mapState (restrictState (H:=S.siteBasis)
        (GeometricCircuitRecovery.sites_subset _ _) w)) := by
  have := finite_nonzero_sites S K hinj hostW
  have hw₁ : (LocalHamiltonian.nonzero (H:=S.siteBasis) K).ZeroEnergy w :=
    fun i hi => hw i.val hi
  have h := weak_rolling_ball_preparation_of_finite center S
    (LocalHamiltonian.nonzero (H:=S.siteBasis) K)
    hr hT hr₀pos hr₀ hrH ha hℓ hsize (fun i hi j hj => hc i.val hi j.val hj) w hw₁
    (fun i _ hi => hdiam i.val i.property hi) hsupp
  unfold SequentialGroundPreparation at h
  obtain ⟨_, _, plan, hlen, hact, _, _, hzero⟩ := h
  have back : ∀ {V : Finset S.Site} (ρ : QState (Basis S.siteBasis V)),
      (LocalHamiltonian.nonzero (H:=S.siteBasis) K).ZeroEnergy ρ → K.ZeroEnergy ρ := by
    intro V ρ hρ i hi
    by_cases hq : K.Q i = 1
    · rw [hq, one_mul]
    · exact hρ ⟨i, hq⟩ hi
  refine ⟨plan, ?_, hact, fun ρ hρ => back _ (hzero ρ (fun i hi => hρ i.val hi)),
    back _ (hzero _ (LocalHamiltonian.ZeroEnergy.restrict _ hw₁ _))⟩
  rw [hlen]
  exact preparation_depth_le hr hT

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.hasRollingBalls_thickening,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerPatch_window_hasRollingBalls,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperPatch_window_hasRollingBalls,
      ``ExtendibilityPaper.SectionTen.weak_rolling_ball_preparation_of_finite,
      ``ExtendibilityPaper.SectionTen.weak_rolling_ball_preparation] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionTen.weak_rolling_ball_preparation
