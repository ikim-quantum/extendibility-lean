import ExtendibilityPaper.SectionNine.MergingFullCutCollarFamily
import ExtendibilityPaper.SectionNine.MergingTubeCutDisk

/-!
# The cutting disks at all nearby heights, in the stereographic chart

In the stereographic chart of a cap, raised to height `7b/16 + τ`, the
cap-side portion of the rounded tube is cut out of the closed stereographic
disk by the single scalar inequality `cutLevel (τ,w) ≤ 0`, where

  `cutLevel (τ,w) = b²/4 + b·τ - dist(chart_τ w, rim)²`

is `b` times the unrounded wall function `V_j` at the raised point. At
`τ = 0` this is the planar attaching set at scale `7b/8`, a round disk.

The level function is `C∞` in `(τ,w)` together on an open set containing
`{0} ×` a neighborhood of the edge of that disk. For all small `τ` it
therefore satisfies the hypotheses of one regular-level step over the edge at
`τ = 0`, with one tube radius. The time-one maps of these steps, composed
with the round parametrization of the disk at `τ = 0`, give one map

  `M : ℝ × hyperplane → hyperplane`,

`C∞` on `(-η,η) × hyperplane`, a diffeomorphism of the hyperplane for every
`τ`, carrying the round closed ball onto the planar slice at height
`7b/16 + τ` and its boundary sphere into the zero set of `cutLevel (τ,·)`.

Nothing is assumed about the slices at `τ ≠ 0`; they are not known in
advance to be disks.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

/-! ### The chart at variable height -/

/-- The stereographic chart of the sphere at the cap axis, raised to height
`7b/16 + τ` along the outward normal. -/
def cutChart (j : Bool) (b : ℝ) (p : normalHyperplane (capAxis i j) × ℝ) : Ambient d :=
  F.stereographicNormalMap outN (capAxis i j) (capAxis_norm i j) (p.1,7*b/16 + p.2)

theorem cutChart_eq_outer (j : Bool) (b : ℝ) (w : normalHyperplane (capAxis i j)) (τ : ℝ) :
    cutChart F i ν hs tube j b (w,τ) = F.outerBoundaryMap ν hs tube (7*b/16 + τ)
      (inverseStereoSphere (capAxis i j) (capAxis_norm i j) w) := rfl

theorem cutChart_eq_add (j : Bool) (b : ℝ) (w : normalHyperplane (capAxis i j)) (τ : ℝ) :
    cutChart F i ν hs tube j b (w,τ) =
      F.boundaryMap (inverseStereoSphere (capAxis i j) (capAxis_norm i j) w) +
        (7*b/16 + τ) • chartNormal F i ν hs tube j w := rfl

theorem contDiff_cutChart (j : Bool) (b : ℝ) : ContDiff ℝ ∞ (cutChart F i ν hs tube j b) :=
  (F.contDiff_stereographicNormalMap outN (capAxis i j) (capAxis_norm i j)).comp
    (contDiff_fst.prodMk (contDiff_const.add contDiff_snd))

/-- At `τ = 0` the chart is the attaching chart at scale `7b/8`. -/
theorem cutChart_zero (j : Bool) (b : ℝ) (w : normalHyperplane (capAxis i j)) :
    cutChart F i ν hs tube j b (w,0) = attachingChart F i ν hs tube j (7*b/8) w := by
  rw [cutChart_eq_add,attachingChart_eq_add]
  congr 2
  ring

theorem dist_cutChart (j : Bool) (b : ℝ) (w : normalHyperplane (capAxis i j)) (τ : ℝ) :
    dist (cutChart F i ν hs tube j b (w,τ)) (attachingChart F i ν hs tube j (7*b/8) w) = |τ| := by
  rw [← cutChart_zero,cutChart_eq_add,cutChart_eq_add,dist_eq_norm,add_sub_add_left_eq_sub,
    ← sub_smul,norm_smul,norm_chartNormal,mul_one,Real.norm_eq_abs]
  congr 1
  ring

/-! ### The level function -/

/-- `b` times the unrounded wall function at the chart point of height
`7b/16 + τ`. The parameter comes first. -/
def cutLevel (j : Bool) (b : ℝ) (p : ℝ × normalHyperplane (capAxis i j)) : ℝ :=
  b^2/4 + b*p.1 - infDist (cutChart F i ν hs tube j b (p.2,p.1)) (F.boundaryMap '' rim i j) ^ 2

/-- The planar slice at height `7b/16 + τ`. -/
def cutPlanar (j : Bool) (b τ : ℝ) : Set (normalHyperplane (capAxis i j)) :=
  {w | w ∈ closedBall (0 : normalHyperplane (capAxis i j)) capRadius ∧
    cutLevel F i ν hs tube j b (τ,w) ≤ 0}

/-- The open set on which the level function is jointly smooth. -/
def cutWindow (j : Bool) (b : ℝ) : Set (ℝ × normalHyperplane (capAxis i j)) :=
  {p | |p.1| < b/16} ∩ Prod.snd ⁻¹' capWindow F i ν hs tube j (7*b/8)

theorem isOpen_cutWindow (j : Bool) (b : ℝ) : IsOpen (cutWindow F i ν hs tube j b) :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    ((isOpen_capWindow F i ν hs tube j (7*b/8)).preimage continuous_snd)

theorem continuous_cutLevel (j : Bool) (b : ℝ) : Continuous (cutLevel F i ν hs tube j b) :=
  (continuous_const.add (continuous_const.mul continuous_fst)).sub
    (((continuous_infDist_pt _).comp ((contDiff_cutChart F i ν hs tube j b).continuous.comp
      (continuous_snd.prodMk continuous_fst))).pow 2)

theorem cutLevel_zero (j : Bool) (b : ℝ) (w : normalHyperplane (capAxis i j)) :
    cutLevel F i ν hs tube j b (0,w) =
      15*b^2/256 - raisedExcess F i ν hs tube j (7*b/8) w := by
  change b^2/4 + b*0 - infDist (cutChart F i ν hs tube j b (w,0)) (F.boundaryMap '' rim i j) ^ 2 = _
  rw [cutChart_zero]
  unfold raisedExcess raisedRimDistanceSq
  ring

variable (j : Bool) {b c : ℝ} (H : TubeData F i ν s b c)
include H

/-- The level function is `C∞` in the height and the chart point together. -/
theorem contDiffOn_cutLevel :
    ContDiffOn ℝ ∞ (cutLevel F i ν hs tube j b) (cutWindow F i ν hs tube j b) := by
  have hb := H.hb
  have hbs := H.hbs
  have hK := contDiffOn_rim_infDist_sq F i j ν tube H.curv hs (H.reach j)
  have hchart : ContDiff ℝ ∞ (fun p : ℝ × normalHyperplane (capAxis i j) =>
      cutChart F i ν hs tube j b (p.2,p.1)) :=
    (contDiff_cutChart F i ν hs tube j b).comp (contDiff_snd.prodMk contDiff_fst)
  have hmaps : MapsTo (fun p : ℝ × normalHyperplane (capAxis i j) =>
      cutChart F i ν hs tube j b (p.2,p.1)) (cutWindow F i ν hs tube j b)
      (thickening s (F.boundaryMap '' rim i j)) := by
    rintro ⟨τ,w⟩ ⟨hτ,hw⟩
    rw [mem_thickening_iff_infDist_lt (physical_rim_nonempty F i H.dim j)]
    have h₂ : infDist (attachingChart F i ν hs tube j (7*b/8) w)
        (F.boundaryMap '' rim i j) ^ 2 < (7*b/8)^2 := hw.2
    have h₀ := infDist_nonneg (x := attachingChart F i ν hs tube j (7*b/8) w)
      (s := F.boundaryMap '' rim i j)
    have hlt : infDist (attachingChart F i ν hs tube j (7*b/8) w)
        (F.boundaryMap '' rim i j) < 7*b/8 := by
      by_contra hge
      rw [not_lt] at hge
      nlinarith
    have htri := infDist_le_infDist_add_dist (s := F.boundaryMap '' rim i j)
      (x := cutChart F i ν hs tube j b (w,τ)) (y := attachingChart F i ν hs tube j (7*b/8) w)
    rw [dist_cutChart] at htri
    have hτ' : |τ| < b/16 := hτ
    change infDist (cutChart F i ν hs tube j b (w,τ)) (F.boundaryMap '' rim i j) < s
    linarith
  exact (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_fst)).sub
    (hK.comp hchart.contDiffOn hmaps)

/-- **The planar cut family.** One width and one jointly smooth family of
diffeomorphisms of the stereographic hyperplane carrying the round closed
ball onto every nearby planar slice, with the boundary sphere on the wall. -/
theorem exists_planar_cut_family :
    ∃ η > 0, η ≤ b/32 ∧ ∃ R > 0,
      ∃ M : ℝ × normalHyperplane (capAxis i j) → normalHyperplane (capAxis i j),
      ContDiffOn ℝ ∞ M (Ioo (-η) η ×ˢ univ) ∧
      (∀ τ ∈ Ioo (-η) η, ∃ Θ : normalHyperplane (capAxis i j) ≃ₘ[ℝ]
        normalHyperplane (capAxis i j), ∀ v, M (τ,v) = Θ v) ∧
      (∀ τ ∈ Ioo (-η) η, (fun v => M (τ,v)) '' closedBall 0 R =
        cutPlanar F i ν hs tube j b τ) ∧
      (∀ τ ∈ Ioo (-η) η, ∀ v ∈ sphere (0 : normalHyperplane (capAxis i j)) R,
        cutLevel F i ν hs tube j b (τ,M (τ,v)) = 0) := by
  have hb := H.hb
  have hbs := H.hbs
  have H' : AttachData F i ν j s (7*b/8) := ⟨H.dim,H.curv,H.reach j,by positivity,by linarith⟩
  have ht0 : (0:ℝ) < 15*b^2/256 := by positivity
  have ht1 : 15*b^2/256 ≤ 3*(7*b/8)^2/32 := by nlinarith [sq_nonneg b]
  have hg0 := cutLevel_zero F i ν hs tube j b
  have hfr := frontier_capSuperlevel F i ν hs tube j H' ht0 ht1
  have hfrc : IsCompact (frontier (capSuperlevel F i ν hs tube j (7*b/8) (15*b^2/256))) :=
    (isCompact_capSuperlevel F i ν hs tube j (7*b/8) (15*b^2/256)).of_isClosed_subset
      isClosed_frontier (isClosed_capSuperlevel F i ν hs tube j (7*b/8) (15*b^2/256)).frontier_subset
  obtain ⟨G,hGs,hGle,hGzero,hGgerm⟩ := exists_global_defining
    (isOpen_capWindow F i ν hs tube j (7*b/8))
    (contDiffOn_capLevel F i ν hs tube j H' (15*b^2/256))
    (isClosed_capSuperlevel F i ν hs tube j (7*b/8) (15*b^2/256)) hfrc
    (fun v hv => mem_capSuperlevel_iff_of_window F i ν hs tube j hv) hfr
  have hsublevel : {x | G x ≤ 0} = capSuperlevel F i ν hs tube j (7*b/8) (15*b^2/256) :=
    Set.ext fun x => hGle x
  have hlevel : {x | G x = 0} = frontier (capSuperlevel F i ν hs tube j (7*b/8) (15*b^2/256)) :=
    Set.ext fun x => hGzero x
  have hsubc : IsCompact {x | G x ≤ 0} :=
    hsublevel ▸ isCompact_capSuperlevel F i ν hs tube j (7*b/8) (15*b^2/256)
  have hzeroΦ : ∀ x, G x = 0 → x ∈ capWindow F i ν hs tube j (7*b/8) ∧
      15*b^2/256 - raisedExcess F i ν hs tube j (7*b/8) x = 0 := by
    intro x hx
    have hxf := (hGzero x).mp hx
    rw [hfr] at hxf
    exact hxf
  have hreg : ∀ x, G x = 0 → 0 < ‖fderiv ℝ G x‖ := by
    intro x hx
    have hgerm : G =ᶠ[𝓝 x] fun v => 15*b^2/256 - raisedExcess F i ν hs tube j (7*b/8) v :=
      hGgerm.filter_mono (nhds_le_nhdsSet ((hGzero x).mp hx))
    obtain ⟨L,hL,hne⟩ := capLevel_regular F i ν hs tube j H' ht0 ht1 x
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
  have hfrsub : frontier (capSuperlevel F i ν hs tube j (7*b/8) (15*b^2/256)) ⊆
      U ∩ capWindow F i ν hs tube j (7*b/8) := fun x hx =>
    ⟨hUsub hx,(hzeroΦ x ((hGzero x).mpr hx)).1⟩
  obtain ⟨ε₀,hε₀,hεsub⟩ := hfrc.exists_cthickening_subset_open
    (hUopen.inter (isOpen_capWindow F i ν hs tube j (7*b/8))) hfrsub
  obtain ⟨r,m,hr,hrε,hm,hdata⟩ := LevelStep.exists_data hGs hsubc hreg hε₀
  have htubeK : ∀ x, G x = 0 → ∀ σ, |σ| < r → x + σ • SmoothLevel.normal G x ∈
      cthickening ε₀ (frontier (capSuperlevel F i ν hs tube j (7*b/8) (15*b^2/256))) := by
    intro x hx σ hσ
    apply mem_cthickening_of_dist_le _ x _ _ ((hGzero x).mp hx)
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,SmoothLevel.norm_normal G (hreg x hx),mul_one,
      Real.norm_eq_abs]
    exact hσ.le.trans hrε
  have hμ : ∃ μ > 0, ∀ z ∈ closedBall (0 : normalHyperplane (capAxis i j)) capRadius,
      z ∉ thickening r (frontier (capSuperlevel F i ν hs tube j (7*b/8) (15*b^2/256))) →
      μ ≤ |raisedExcess F i ν hs tube j (7*b/8) z - 15*b^2/256| := by
    have hCc : IsCompact (closedBall (0 : normalHyperplane (capAxis i j)) capRadius \
        thickening r (frontier (capSuperlevel F i ν hs tube j (7*b/8) (15*b^2/256)))) :=
      (isCompact_closedBall _ _).diff isOpen_thickening
    rcases (closedBall (0 : normalHyperplane (capAxis i j)) capRadius \
        thickening r (frontier (capSuperlevel F i ν hs tube j (7*b/8) (15*b^2/256)))).eq_empty_or_nonempty
      with he | hne
    · refine ⟨1,one_pos,fun z hz hzn => ?_⟩
      have : z ∈ closedBall (0 : normalHyperplane (capAxis i j)) capRadius \
          thickening r (frontier (capSuperlevel F i ν hs tube j (7*b/8) (15*b^2/256))) := ⟨hz,hzn⟩
      rw [he] at this
      exact absurd this (notMem_empty z)
    · have hcont : ContinuousOn
          (fun z => |raisedExcess F i ν hs tube j (7*b/8) z - 15*b^2/256|)
          (closedBall (0 : normalHyperplane (capAxis i j)) capRadius \
            thickening r (frontier (capSuperlevel F i ν hs tube j (7*b/8) (15*b^2/256)))) :=
        ((continuous_raisedExcess F i ν hs tube j (7*b/8)).sub continuous_const).abs.continuousOn
      obtain ⟨z₀,hz₀,hmin⟩ := hCc.exists_isMinOn hne hcont
      refine ⟨|raisedExcess F i ν hs tube j (7*b/8) z₀ - 15*b^2/256|,?_,
        fun z hz hzn => hmin ⟨hz,hzn⟩⟩
      apply abs_pos.mpr
      intro hzero
      apply hz₀.2
      apply self_subset_thickening hr
      have hval : raisedExcess F i ν hs tube j (7*b/8) z₀ = 15*b^2/256 := by linarith
      have hmem : z₀ ∈ capSuperlevel F i ν hs tube j (7*b/8) (15*b^2/256) := ⟨hz₀.1,hval.ge⟩
      have hball := capSuperlevel_subset_ball F i ν hs tube j H' ht0 hmem
      rw [hfr]
      refine ⟨⟨hball,?_⟩,by linarith⟩
      change raisedRimDistanceSq F i ν hs tube j (7*b/8) z₀ < (7*b/8)^2
      change raisedRimDistanceSq F i ν hs tube j (7*b/8) z₀ - ((7*b/8)/2)^2 = 15*b^2/256 at hval
      nlinarith [sq_pos_of_pos hb]
  obtain ⟨μ,hμpos,hμ⟩ := hμ
  -- closeness of the family to the reference function for small parameters
  have hKc : IsCompact (cthickening ε₀
      (frontier (capSuperlevel F i ν hs tube j (7*b/8) (15*b^2/256)))) := hfrc.cthickening
  have hKW : ∀ z ∈ cthickening ε₀ (frontier (capSuperlevel F i ν hs tube j (7*b/8) (15*b^2/256))),
      ((0:ℝ),z) ∈ cutWindow F i ν hs tube j b := fun z hz =>
    ⟨show |(0:ℝ)| < b/16 by rw [abs_zero]; positivity,(hεsub hz).2⟩
  have hfg : ∀ z ∈ cthickening ε₀ (frontier (capSuperlevel F i ν hs tube j (7*b/8) (15*b^2/256))),
      G =ᶠ[𝓝 z] fun w => cutLevel F i ν hs tube j b (0,w) := by
    intro z hz
    filter_upwards [hUopen.mem_nhds (hεsub hz).1] with y hy
    rw [hg0]
    exact hUeq hy
  obtain ⟨η₁,hη₁,hclose⟩ := LevelStep.exists_param_close (isOpen_cutWindow F i ν hs tube j b)
    (contDiffOn_cutLevel F i ν hs tube j H) hKc hKW hfg hm
  obtain ⟨η₂,hη₂,hval⟩ := LevelStep.exists_param_value_close
    (continuous_cutLevel F i ν hs tube j b)
    (isCompact_closedBall (0 : normalHyperplane (capAxis i j)) capRadius) hμpos
  have hη : 0 < min (min η₁ η₂) (b/32) := lt_min (lt_min hη₁ hη₂) (by positivity)
  have hI₁ : ∀ τ ∈ Ioo (-(min (min η₁ η₂) (b/32))) (min (min η₁ η₂) (b/32)), |τ| < η₁ :=
    fun τ hτ => (abs_lt.mpr hτ).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hI₂ : ∀ τ ∈ Ioo (-(min (min η₁ η₂) (b/32))) (min (min η₁ η₂) (b/32)), |τ| < η₂ :=
    fun τ hτ => (abs_lt.mpr hτ).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have D : ∀ τ ∈ Ioo (-(min (min η₁ η₂) (b/32))) (min (min η₁ η₂) (b/32)),
      LevelStep.Data G (fun x => cutLevel F i ν hs tube j b (τ,x)) r (r/4) := by
    intro τ hτ
    apply hdata
    intro x hx σ hσ
    obtain ⟨hWmem,hv,hd⟩ := hclose τ (hI₁ τ hτ) _ (htubeK x hx σ hσ)
    exact ⟨((contDiffOn_cutLevel F i ν hs tube j H).contDiffAt
      ((isOpen_cutWindow F i ν hs tube j b).mem_nhds hWmem)).comp _
        (contDiffAt_const.prodMk contDiffAt_id),hv,hd⟩
  have hjoint : ∀ τ ∈ Ioo (-(min (min η₁ η₂) (b/32))) (min (min η₁ η₂) (b/32)),
      ∀ x, G x = 0 → ∀ σ, |σ| < r →
        ContDiffAt ℝ ∞ (cutLevel F i ν hs tube j b) (τ,x + σ • SmoothLevel.normal G x) :=
    fun τ hτ x hx σ hσ => (contDiffOn_cutLevel F i ν hs tube j H).contDiffAt
      ((isOpen_cutWindow F i ν hs tube j b).mem_nhds
        (hclose τ (hI₁ τ hτ) _ (htubeK x hx σ hσ)).1)
  have hsmooth := LevelStep.contDiffOn_familyMap D isOpen_Ioo hjoint
  have himg : ∀ τ (hτ : τ ∈ Ioo (-(min (min η₁ η₂) (b/32))) (min (min η₁ η₂) (b/32))),
      LevelStep.isotopy (D τ hτ) 1 '' {z | G z ≤ 0} = cutPlanar F i ν hs tube j b τ := by
    intro τ hτ
    apply LevelStep.isotopy_one_image (D τ hτ)
    · intro x hx σ hσ
      have hwin := (hεsub (htubeK x hx σ hσ)).2
      exact ⟨fun h => h.2,fun h => ⟨ball_subset_closedBall hwin.1,h⟩⟩
    · intro z hz
      rw [hGle z]
      rw [hlevel] at hz
      by_cases hzb : z ∈ closedBall (0 : normalHyperplane (capAxis i j)) capRadius
      · have hlow := hμ z hzb hz
        have hlt := hval τ (hI₂ τ hτ) z hzb
        rw [hg0] at hlt
        obtain ⟨hl,hu⟩ := abs_lt.mp hlt
        rcases le_or_gt (15*b^2/256) (raisedExcess F i ν hs tube j (7*b/8) z) with hge | hless
        · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hlow
          exact ⟨fun _ => ⟨hzb,hge⟩,fun _ => ⟨hzb,by linarith⟩⟩
        · rw [abs_of_neg (sub_neg.mpr hless)] at hlow
          exact ⟨fun h => absurd (show cutLevel F i ν hs tube j b (τ,z) ≤ 0 from h.2)
            (by linarith),fun h => absurd h.2 (by linarith)⟩
      · exact ⟨fun h => absurd h.1 hzb,fun h => absurd h.1 hzb⟩
  -- the round parametrization at parameter zero
  obtain ⟨R,hR,Φ₀,hΦ₀⟩ := exists_diffeomorph_attachingPlanar F i ν hs tube H.curv H.dim j
    (H.reach j) (b := 7*b/8) (c := 11/784) (by positivity) (by linarith) (by norm_num)
    (by norm_num)
  have hP₀ : attachingPlanar F i ν hs tube j (7*b/8) (11/784) =
      capSuperlevel F i ν hs tube j (7*b/8) (15*b^2/256) := by
    rw [attachingPlanar_eq_capSuperlevel]
    congr 1
    ring
  rw [hP₀] at hΦ₀
  refine ⟨min (min η₁ η₂) (b/32),hη,min_le_right _ _,R,hR,
    fun p => LevelStep.familyMap D (p.1,Φ₀ p.2),?_,?_,?_,?_⟩
  · exact hsmooth.comp (contDiff_fst.prodMk (Φ₀.contDiff.comp contDiff_snd)).contDiffOn
      (fun p hp => ⟨hp.1,trivial⟩)
  · intro τ hτ
    exact ⟨Φ₀.trans (LevelStep.isotopy (D τ hτ) 1),
      fun v => LevelStep.familyMap_of_mem D hτ (Φ₀ v)⟩
  · intro τ hτ
    have hfun : (fun v => LevelStep.familyMap D (τ,Φ₀ v)) =
        LevelStep.isotopy (D τ hτ) 1 ∘ Φ₀ :=
      funext fun v => LevelStep.familyMap_of_mem D hτ (Φ₀ v)
    change (fun v => LevelStep.familyMap D (τ,Φ₀ v)) '' _ = _
    rw [hfun,image_comp,hΦ₀,← hsublevel,himg τ hτ]
  · intro τ hτ v hv
    have fr : Φ₀ v ∈ frontier (capSuperlevel F i ν hs tube j (7*b/8) (15*b^2/256)) := by
      rw [← hΦ₀]
      change Φ₀ v ∈ frontier (Φ₀.toHomeomorph ''
        closedBall (0 : normalHyperplane (capAxis i j)) R)
      rw [← Φ₀.toHomeomorph.image_frontier,frontier_closedBall _ hR.ne']
      exact mem_image_of_mem _ hv
    change cutLevel F i ν hs tube j b (τ,LevelStep.familyMap D (τ,Φ₀ v)) = 0
    rw [LevelStep.familyMap_of_mem D hτ]
    exact LevelStep.isotopy_one_level_zero (D τ hτ) ((hGzero _).mpr fr)

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.contDiffOn_cutLevel,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_planar_cut_family] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
