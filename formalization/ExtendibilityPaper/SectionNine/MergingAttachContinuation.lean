import ExtendibilityPaper.SectionNine.MergingInnerAttachBoundary
import ExtendibilityPaper.SectionNine.MergingWholeTrenchDiskBody
import ExtendibilityPaper.SectionNine.MergingWholeTrenchDiskSoft
import ExtendibilityPaper.SectionNine.MergingWholeTrenchDiskLevel

/-!
# Continuation of the cap-side excess superlevels

In the stereographic hyperplane of a cap, the excess
`G = dist(chart v, rim)² - (b/2)²` of the raised rim distance is nonnegative,
vanishes on the stereographic rim sphere and has no critical point with
`0 < G ≤ 3b²/32`. The cap-side superlevel at level `t` is the closed
stereographic disk of the cap cut by `t ≤ G`; the planar attaching set is the
one at `t = (1/16 + c) b²`.

For `0 < t₀ ≤ t₁ ≤ 3b²/32` an ambient diffeomorphism of the hyperplane
carries the superlevel at `t₀` onto the one at `t₁`. It fixes every point
outside the open stereographic disk and every point with `G ≥ t₁ + ρ`.

Each superlevel has a global defining function with compact regular zero
level inside the open disk, away from the rim sphere because `G` vanishes
there. Two levels differ by a constant, so the regular-level step applies to
all nearby levels, and the steps are composed along `[t₀,t₁]`. No isotopy and
no disk property is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function Filter
open scoped InnerProductSpace ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s)) (j : Bool)

/-- The cap-side superlevel of the excess at level `t`. -/
def capSuperlevel (b t : ℝ) : Set (normalHyperplane (capAxis i j)) :=
  {v | v ∈ closedBall (0 : normalHyperplane (capAxis i j)) capRadius ∧
    t ≤ raisedExcess F i ν hs tube j b v}

/-- The open window of the cap in which the squared rim distance is smooth. -/
def capWindow (b : ℝ) : Set (normalHyperplane (capAxis i j)) :=
  ball (0 : normalHyperplane (capAxis i j)) capRadius ∩
    {v | raisedRimDistanceSq F i ν hs tube j b v < b^2}

/-- The set every continuation diffeomorphism fixes: the complement of the
open stereographic disk and the part where the excess is at least `t₁ + ρ`. -/
def capFixed (b t₁ ρ : ℝ) : Set (normalHyperplane (capAxis i j)) :=
  {z | z ∉ ball (0 : normalHyperplane (capAxis i j)) capRadius ∨
    t₁ + ρ ≤ raisedExcess F i ν hs tube j b z}

/-- The planar attaching set is the cap-side superlevel at `(1/16 + c) b²`. -/
theorem attachingPlanar_eq_capSuperlevel (b c : ℝ) :
    attachingPlanar F i ν hs tube j b c = capSuperlevel F i ν hs tube j b ((1/16 + c)*b^2) := by
  ext v
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨h₁,?_⟩
    change _ ≤ infDist _ _ ^ 2 - (b/2)^2
    nlinarith
  · rintro ⟨h₁,h₂⟩
    refine ⟨h₁,?_⟩
    change _ ≤ infDist _ _ ^ 2 - (b/2)^2 at h₂
    nlinarith

theorem continuous_raisedRimDistanceSq (b : ℝ) :
    Continuous (raisedRimDistanceSq F i ν hs tube j b) :=
  ((continuous_infDist_pt _).comp (contDiff_attachingChart F i ν hs tube j b).continuous).pow 2

theorem isOpen_capWindow (b : ℝ) : IsOpen (capWindow F i ν hs tube j b) :=
  isOpen_ball.inter (isOpen_lt (continuous_raisedRimDistanceSq F i ν hs tube j b) continuous_const)

theorem isClosed_capSuperlevel (b t : ℝ) : IsClosed (capSuperlevel F i ν hs tube j b t) :=
  isClosed_closedBall.inter (isClosed_le continuous_const (continuous_raisedExcess F i ν hs tube j b))

theorem isCompact_capSuperlevel (b t : ℝ) : IsCompact (capSuperlevel F i ν hs tube j b t) :=
  (isCompact_closedBall (0 : normalHyperplane (capAxis i j)) capRadius).of_isClosed_subset
    (isClosed_capSuperlevel F i ν hs tube j b t) fun _ h => h.1

theorem mem_capSuperlevel_iff_of_window {b t : ℝ} {v : normalHyperplane (capAxis i j)}
    (hv : v ∈ capWindow F i ν hs tube j b) :
    v ∈ capSuperlevel F i ν hs tube j b t ↔ t - raisedExcess F i ν hs tube j b v ≤ 0 :=
  ⟨fun h => by linarith [h.2],fun h => ⟨ball_subset_closedBall hv.1,by linarith⟩⟩

/-- The standing data: dimension at least two, the curvature bound of the
tame sphere, the reach of the rim and the scale. -/
structure AttachData (s b : ℝ) : Prop where
  dim : 2 ≤ d
  curv : F.toImmersedRegion.CurvatureBound ν s
  reach : HasReach (F.boundaryMap '' rim i j) s
  hb : 0 < b
  hbs : b ≤ s/4

section Data
variable {b : ℝ} (H : AttachData F i ν j s b)
include H

/-- The excess vanishes on the stereographic rim sphere. -/
theorem raisedExcess_eq_zero_of_norm {v : normalHyperplane (capAxis i j)}
    (hv : ‖v‖ = capRadius) : raisedExcess F i ν hs tube j b v = 0 :=
  raisedExcess_eq_zero_of_foot_mem_rim F i ν hs tube H.dim j H.hb H.hbs
    ((inverseStereoSphere_mem_rim i j v).mpr (by rw [hv]))

/-- A superlevel at a positive level stays inside the open stereographic disk. -/
theorem capSuperlevel_subset_ball {t : ℝ} (ht : 0 < t) :
    capSuperlevel F i ν hs tube j b t ⊆ ball (0 : normalHyperplane (capAxis i j)) capRadius := by
  intro v hv
  have hle := mem_closedBall_zero_iff.mp hv.1
  apply mem_ball_zero_iff.mpr
  apply lt_of_le_of_ne hle
  intro heq
  have hzero := raisedExcess_eq_zero_of_norm F i ν hs tube j H heq
  linarith [hv.2]

/-- The squared rim distance is `C∞` on the window. -/
theorem contDiffOn_raisedRimDistanceSq :
    ContDiffOn ℝ ∞ (raisedRimDistanceSq F i ν hs tube j b) (capWindow F i ν hs tube j b) := by
  have hK := contDiffOn_rim_infDist_sq F i j ν tube H.curv hs H.reach
  have hmaps : MapsTo (attachingChart F i ν hs tube j b) (capWindow F i ν hs tube j b)
      (thickening s (F.boundaryMap '' rim i j)) := by
    intro v hv
    rw [mem_thickening_iff_infDist_lt (physical_rim_nonempty F i H.dim j)]
    have h₂ : infDist (attachingChart F i ν hs tube j b v) (F.boundaryMap '' rim i j) ^ 2 < b^2 :=
      hv.2
    have h₀ := infDist_nonneg (x := attachingChart F i ν hs tube j b v)
      (s := F.boundaryMap '' rim i j)
    have hb := H.hb
    have hbs := H.hbs
    by_contra hge
    rw [not_lt] at hge
    nlinarith
  exact hK.comp (contDiff_attachingChart F i ν hs tube j b).contDiffOn hmaps

theorem contDiffOn_capLevel (t : ℝ) :
    ContDiffOn ℝ ∞ (fun v => t - raisedExcess F i ν hs tube j b v) (capWindow F i ν hs tube j b) :=
  contDiffOn_const.sub ((contDiffOn_raisedRimDistanceSq F i ν hs tube j H).sub contDiffOn_const)

/-- Every zero of a level function in the window is regular. -/
theorem capLevel_regular {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 3*b^2/32)
    (v : normalHyperplane (capAxis i j)) (hv : v ∈ capWindow F i ν hs tube j b)
    (hzero : t - raisedExcess F i ν hs tube j b v = 0) :
    ∃ L : normalHyperplane (capAxis i j) →L[ℝ] ℝ,
      HasFDerivAt (fun v => t - raisedExcess F i ν hs tube j b v) L v ∧ L ≠ 0 := by
  have hval : raisedRimDistanceSq F i ν hs tube j b v = t + (b/2)^2 := by
    have : raisedExcess F i ν hs tube j b v = t := by linarith
    unfold raisedExcess at this
    linarith
  have hR := ((contDiffOn_raisedRimDistanceSq F i ν hs tube j H v hv).contDiffAt
    ((isOpen_capWindow F i ν hs tube j b).mem_nhds hv)).differentiableAt (by simp) |>.hasFDerivAt
  have hne := fderiv_raisedRimDistanceSq_ne_zero F i ν hs tube H.curv j H.reach H.hb H.hbs H.dim
    (c := 1/32) le_rfl (v := v) (by rw [hval]; linarith) (by rw [hval]; nlinarith [sq_nonneg b])
  exact ⟨_,(hR.sub_const ((b/2)^2)).const_sub t,neg_ne_zero.mpr hne⟩

/-- The frontier of a superlevel is its level set inside the window. -/
theorem frontier_capSuperlevel {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 3*b^2/32) :
    frontier (capSuperlevel F i ν hs tube j b t) =
      {v | v ∈ capWindow F i ν hs tube j b ∧ t - raisedExcess F i ν hs tube j b v = 0} := by
  apply frontier_of_regular_sublevel (isOpen_capWindow F i ν hs tube j b)
    (continuous_const.sub (continuous_raisedExcess F i ν hs tube j b)).continuousOn
    (fun v hv => mem_capSuperlevel_iff_of_window F i ν hs tube j hv) ?_
    (capLevel_regular F i ν hs tube j H ht0 ht1)
  intro v hcl hout
  have hv : v ∈ capSuperlevel F i ν hs tube j b t :=
    (isClosed_capSuperlevel F i ν hs tube j b t).closure_subset hcl
  have hball := capSuperlevel_subset_ball F i ν hs tube j H ht0 hv
  have hbig : b^2 ≤ raisedRimDistanceSq F i ν hs tube j b v :=
    not_lt.mp fun h => hout ⟨hball,h⟩
  refine mem_interior.mpr ⟨ball (0 : normalHyperplane (capAxis i j)) capRadius ∩
    {w | t < raisedExcess F i ν hs tube j b w},?_,?_,?_⟩
  · intro w hw
    exact ⟨ball_subset_closedBall hw.1,(show t < raisedExcess F i ν hs tube j b w from hw.2).le⟩
  · exact isOpen_ball.inter (isOpen_lt continuous_const (continuous_raisedExcess F i ν hs tube j b))
  · refine ⟨hball,?_⟩
    change t < raisedRimDistanceSq F i ν hs tube j b v - (b/2)^2
    nlinarith [sq_pos_of_pos H.hb]

/-- **Local step.** Every level in `(0,t₁]` has a neighborhood of levels whose
superlevels are images of its own under ambient diffeomorphisms of the
hyperplane fixing the complement of the open disk and the region
`G ≥ t₁ + ρ`. -/
theorem capSuperlevel_local_step {t₁ ρ : ℝ} (h₁ : t₁ ≤ 3*b^2/32) (hρ : 0 < ρ) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ t₁) :
    ∃ δ > 0, ∀ t', 0 < t' → t' ≤ t₁ → |t' - t| < δ →
      ∃ Ψ : normalHyperplane (capAxis i j) ≃ₘ[ℝ] normalHyperplane (capAxis i j),
        Ψ '' capSuperlevel F i ν hs tube j b t = capSuperlevel F i ν hs tube j b t' ∧
        ∀ z ∈ capFixed F i ν hs tube j b t₁ ρ, Ψ z = z := by
  have hfr := frontier_capSuperlevel F i ν hs tube j H ht0 (ht1.trans h₁)
  have hfrc : IsCompact (frontier (capSuperlevel F i ν hs tube j b t)) :=
    (isCompact_capSuperlevel F i ν hs tube j b t).of_isClosed_subset isClosed_frontier
      (isClosed_capSuperlevel F i ν hs tube j b t).frontier_subset
  obtain ⟨G,hGs,hGle,hGzero,hGgerm⟩ := exists_global_defining (isOpen_capWindow F i ν hs tube j b)
    (contDiffOn_capLevel F i ν hs tube j H t) (isClosed_capSuperlevel F i ν hs tube j b t) hfrc
    (fun v hv => mem_capSuperlevel_iff_of_window F i ν hs tube j hv) hfr
  have hsublevel : {x | G x ≤ 0} = capSuperlevel F i ν hs tube j b t := Set.ext fun x => hGle x
  have hlevel : {x | G x = 0} = frontier (capSuperlevel F i ν hs tube j b t) :=
    Set.ext fun x => hGzero x
  have hsubc : IsCompact {x | G x ≤ 0} := hsublevel ▸ isCompact_capSuperlevel F i ν hs tube j b t
  have hzeroΦ : ∀ x, G x = 0 → x ∈ capWindow F i ν hs tube j b ∧
      t - raisedExcess F i ν hs tube j b x = 0 := by
    intro x hx
    have hxf := (hGzero x).mp hx
    rw [hfr] at hxf
    exact hxf
  have hreg : ∀ x, G x = 0 → 0 < ‖fderiv ℝ G x‖ := by
    intro x hx
    have hgerm : G =ᶠ[𝓝 x] fun v => t - raisedExcess F i ν hs tube j b v :=
      hGgerm.filter_mono (nhds_le_nhdsSet ((hGzero x).mp hx))
    obtain ⟨L,hL,hne⟩ := capLevel_regular F i ν hs tube j H ht0 (ht1.trans h₁) x
      (hzeroΦ x hx).1 (hzeroΦ x hx).2
    rw [hgerm.fderiv_eq,hL.fderiv]
    by_contra hnot
    apply hne
    ext w
    have hle := L.le_opNorm w
    have hz : ‖L‖ = 0 := le_antisymm (not_lt.mp hnot) (norm_nonneg L)
    rw [hz,zero_mul] at hle
    simpa using norm_le_zero_iff.mp hle
  obtain ⟨U,hUopen,hUsub,hUeq⟩ := mem_nhdsSet_iff_exists.mp hGgerm
  have hWopen : IsOpen (ball (0 : normalHyperplane (capAxis i j)) capRadius ∩
      {v | raisedExcess F i ν hs tube j b v < t₁ + ρ}) :=
    isOpen_ball.inter (isOpen_lt (continuous_raisedExcess F i ν hs tube j b) continuous_const)
  have hfrsub : frontier (capSuperlevel F i ν hs tube j b t) ⊆
      (U ∩ capWindow F i ν hs tube j b) ∩
        (ball (0 : normalHyperplane (capAxis i j)) capRadius ∩
          {v | raisedExcess F i ν hs tube j b v < t₁ + ρ}) := by
    intro x hx
    have hxz := hx
    rw [hfr] at hxz
    exact ⟨⟨hUsub hx,hxz.1⟩,hxz.1.1,
      show raisedExcess F i ν hs tube j b x < t₁ + ρ by linarith [hxz.2]⟩
  obtain ⟨ε₀,hε₀,hεsub⟩ := hfrc.exists_cthickening_subset_open
    ((hUopen.inter (isOpen_capWindow F i ν hs tube j b)).inter hWopen) hfrsub
  obtain ⟨r,m,hr,hrε,hm,hdata⟩ := LevelStep.exists_data hGs hsubc hreg hε₀
  have htubept : ∀ x, G x = 0 → ∀ τ, |τ| < r → x + τ • SmoothLevel.normal G x ∈
      (U ∩ capWindow F i ν hs tube j b) ∩
        (ball (0 : normalHyperplane (capAxis i j)) capRadius ∩
          {v | raisedExcess F i ν hs tube j b v < t₁ + ρ}) := by
    intro x hx τ hτ
    apply hεsub
    apply mem_cthickening_of_dist_le _ x _ _ ((hGzero x).mp hx)
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,SmoothLevel.norm_normal G (hreg x hx),mul_one,
      Real.norm_eq_abs]
    exact hτ.le.trans hrε
  have hμ : ∃ μ > 0, ∀ z ∈ closedBall (0 : normalHyperplane (capAxis i j)) capRadius,
      z ∉ thickening r (frontier (capSuperlevel F i ν hs tube j b t)) →
      μ ≤ |raisedExcess F i ν hs tube j b z - t| := by
    have hCc : IsCompact (closedBall (0 : normalHyperplane (capAxis i j)) capRadius \
        thickening r (frontier (capSuperlevel F i ν hs tube j b t))) :=
      (isCompact_closedBall _ _).diff isOpen_thickening
    rcases (closedBall (0 : normalHyperplane (capAxis i j)) capRadius \
        thickening r (frontier (capSuperlevel F i ν hs tube j b t))).eq_empty_or_nonempty with
      he | hne
    · refine ⟨1,one_pos,fun z hz hzn => ?_⟩
      have : z ∈ closedBall (0 : normalHyperplane (capAxis i j)) capRadius \
          thickening r (frontier (capSuperlevel F i ν hs tube j b t)) := ⟨hz,hzn⟩
      rw [he] at this
      exact absurd this (notMem_empty z)
    · have hcont : ContinuousOn (fun z => |raisedExcess F i ν hs tube j b z - t|)
          (closedBall (0 : normalHyperplane (capAxis i j)) capRadius \
            thickening r (frontier (capSuperlevel F i ν hs tube j b t))) :=
        ((continuous_raisedExcess F i ν hs tube j b).sub continuous_const).abs.continuousOn
      obtain ⟨z₀,hz₀,hmin⟩ := hCc.exists_isMinOn hne hcont
      refine ⟨|raisedExcess F i ν hs tube j b z₀ - t|,?_,fun z hz hzn => hmin ⟨hz,hzn⟩⟩
      apply abs_pos.mpr
      intro hzero
      apply hz₀.2
      apply self_subset_thickening hr
      have hval : raisedExcess F i ν hs tube j b z₀ = t := by linarith
      have hmem : z₀ ∈ capSuperlevel F i ν hs tube j b t := ⟨hz₀.1,hval.ge⟩
      have hball := capSuperlevel_subset_ball F i ν hs tube j H ht0 hmem
      rw [hfr]
      refine ⟨⟨hball,?_⟩,by linarith⟩
      have hb := H.hb
      change raisedRimDistanceSq F i ν hs tube j b z₀ < b^2
      change raisedRimDistanceSq F i ν hs tube j b z₀ - (b/2)^2 = t at hval
      nlinarith [sq_pos_of_pos hb]
  obtain ⟨μ,hμpos,hμ⟩ := hμ
  refine ⟨min m μ,lt_min hm hμpos,?_⟩
  intro t' ht'0 ht'1 hclose
  have D : LevelStep.Data G (fun v => t' - raisedExcess F i ν hs tube j b v) r (r/4) := by
    apply hdata
    intro x hx τ hτ
    obtain ⟨⟨hzU,hzΩ⟩,-⟩ := htubept x hx τ hτ
    have hGz : G (x + τ • SmoothLevel.normal G x) =
        t - raisedExcess F i ν hs tube j b (x + τ • SmoothLevel.normal G x) := hUeq hzU
    have hGgermz : G =ᶠ[𝓝 (x + τ • SmoothLevel.normal G x)]
        fun v => t - raisedExcess F i ν hs tube j b v := by
      filter_upwards [hUopen.mem_nhds hzU] with y hy
      exact hUeq hy
    have efun : (fun v => t' - raisedExcess F i ν hs tube j b v) =
        fun v => (t - raisedExcess F i ν hs tube j b v) + (t' - t) := by
      funext v; ring
    refine ⟨((contDiffOn_capLevel F i ν hs tube j H t') _ hzΩ).contDiffAt
      ((isOpen_capWindow F i ν hs tube j b).mem_nhds hzΩ),?_,?_⟩
    · rw [hGz]
      have e : t' - raisedExcess F i ν hs tube j b (x + τ • SmoothLevel.normal G x) -
          (t - raisedExcess F i ν hs tube j b (x + τ • SmoothLevel.normal G x)) = t' - t := by
        ring
      rw [e]
      exact hclose.le.trans (min_le_left _ _)
    · rw [hGgermz.fderiv_eq,efun,fderiv_add_const,sub_self,norm_zero]
      exact hm.le
  refine ⟨LevelStep.isotopy D 1,?_,?_⟩
  · rw [← hsublevel]
    apply LevelStep.isotopy_one_image D
    · intro x hx τ hτ
      exact mem_capSuperlevel_iff_of_window F i ν hs tube j (htubept x hx τ hτ).1.2
    · intro z hz
      rw [hGle z]
      rw [hlevel] at hz
      by_cases hzb : z ∈ closedBall (0 : normalHyperplane (capAxis i j)) capRadius
      · have hlow := hμ z hzb hz
        have hlt : |t' - t| < μ := hclose.trans_le (min_le_right _ _)
        obtain ⟨hl,hu⟩ := abs_lt.mp hlt
        rcases le_or_gt t (raisedExcess F i ν hs tube j b z) with hge | hless
        · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hlow
          exact ⟨fun _ => ⟨hzb,hge⟩,fun _ => ⟨hzb,by linarith⟩⟩
        · rw [abs_of_neg (sub_neg.mpr hless)] at hlow
          exact ⟨fun h => absurd h.2 (by linarith),fun h => absurd h.2 (by linarith)⟩
      · exact ⟨fun h => absurd h.1 hzb,fun h => absurd h.1 hzb⟩
  · intro z hz
    apply LevelStep.isotopy_fixed D 1
    intro hzc
    rw [hlevel] at hzc
    have hW := (hεsub (cthickening_mono (by linarith : 5*r/8 ≤ ε₀) _ hzc)).2
    rcases hz with hout | hbig
    · exact hout hW.1
    · exact absurd hbig (not_le.mpr hW.2)

/-- **Continuation.** For `0 < t₀ ≤ t₁ ≤ 3b²/32` an ambient diffeomorphism of
the stereographic hyperplane carries the cap-side superlevel at `t₀` onto the
one at `t₁`, fixing the complement of the open stereographic disk and the
region where the excess is at least `t₁ + ρ`. -/
theorem capSuperlevel_continuation {t₀ t₁ ρ : ℝ} (h₀ : 0 < t₀) (h₀₁ : t₀ ≤ t₁)
    (h₁ : t₁ ≤ 3*b^2/32) (hρ : 0 < ρ) :
    ∃ Ψ : normalHyperplane (capAxis i j) ≃ₘ[ℝ] normalHyperplane (capAxis i j),
      Ψ '' capSuperlevel F i ν hs tube j b t₀ = capSuperlevel F i ν hs tube j b t₁ ∧
      ∀ z ∈ capFixed F i ν hs tube j b t₁ ρ, Ψ z = z := by
  apply exists_diffeomorph_of_local_steps (𝒯 := fun t => capSuperlevel F i ν hs tube j b t)
    (capFixed F i ν hs tube j b t₁ ρ) h₀₁
  intro t ht
  obtain ⟨δ,hδ,hstep⟩ := capSuperlevel_local_step F i ν hs tube j H h₁ hρ (h₀.trans_le ht.1) ht.2
  exact ⟨δ,hδ,fun t' ht' hc => hstep t' (h₀.trans_le ht'.1) ht'.2 hc⟩

end Data

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.attachingPlanar_eq_capSuperlevel,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.contDiffOn_raisedRimDistanceSq,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.capLevel_regular,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.frontier_capSuperlevel,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.capSuperlevel_local_step,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.capSuperlevel_continuation] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
