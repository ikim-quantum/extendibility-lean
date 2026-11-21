import ExtendibilityPaper.SectionNine.MergingFullCutCollarPlanar
import ExtendibilityPaper.SectionNine.MergingFixedCutCollarChain

/-!
# The local planar cut family at every base height of the fixed slab

For every base parameter `τ₀` with `|τ₀| ≤ b/32` the planar slice
`cutPlanar τ₀` at height `7b/16 + τ₀` is the cap-side superlevel of the
excess at scale `7b/8 + 2τ₀` and level `15b²/256 + bτ₀/8 - τ₀²`, which lies
in the regular range `(0, 3β²/32]` of that scale. Its edge is therefore a
compact regular level, and the parametrized level step applies at `τ₀`
exactly as at `τ₀ = 0`:

* `exists_local_cut_family`: a width `δ > 0` and a family
  `N : ℝ → hyperplane ≃ₘ hyperplane`, jointly `C∞` on all of
  `ℝ × hyperplane`, with `N τ '' cutPlanar τ₀ = cutPlanar τ` for
  `|τ - τ₀| < δ`.

The family is made global in the parameter by the smooth clamp. The width
`δ` depends on `τ₀` and on the material; the chain removes it.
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

/-! ### Every slice is an attaching set -/

theorem cutChart_eq_attachingChart (j : Bool) (b : ℝ) (w : normalHyperplane (capAxis i j))
    (τ : ℝ) :
    cutChart F i ν hs tube j b (w,τ) = attachingChart F i ν hs tube j (7*b/8 + 2*τ) w := by
  rw [cutChart_eq_add,attachingChart_eq_add]
  congr 2
  ring

theorem cutLevel_eq_excess (j : Bool) (b τ : ℝ) (w : normalHyperplane (capAxis i j)) :
    cutLevel F i ν hs tube j b (τ,w) =
      (15*b^2/256 + b*τ/8 - τ^2) - raisedExcess F i ν hs tube j (7*b/8 + 2*τ) w := by
  change b^2/4 + b*τ - infDist (cutChart F i ν hs tube j b (w,τ)) (F.boundaryMap '' rim i j) ^ 2 = _
  rw [cutChart_eq_attachingChart]
  unfold raisedExcess raisedRimDistanceSq
  ring

/-- The planar slice at parameter `τ` is a cap-side superlevel of the excess
at scale `7b/8 + 2τ`. -/
theorem cutPlanar_eq_capSuperlevel (j : Bool) (b τ : ℝ) :
    cutPlanar F i ν hs tube j b τ =
      capSuperlevel F i ν hs tube j (7*b/8 + 2*τ) (15*b^2/256 + b*τ/8 - τ^2) := by
  ext w
  change (w ∈ closedBall (0 : normalHyperplane (capAxis i j)) capRadius ∧
    cutLevel F i ν hs tube j b (τ,w) ≤ 0) ↔
    (w ∈ closedBall (0 : normalHyperplane (capAxis i j)) capRadius ∧
      15*b^2/256 + b*τ/8 - τ^2 ≤ raisedExcess F i ν hs tube j (7*b/8 + 2*τ) w)
  rw [cutLevel_eq_excess]
  constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1,by linarith⟩

/-! ### The level function with shifted parameter -/

/-- The level function with the parameter measured from `τ₀`. -/
def cutLevelAt (j : Bool) (b τ₀ : ℝ) (p : ℝ × normalHyperplane (capAxis i j)) : ℝ :=
  cutLevel F i ν hs tube j b (τ₀ + p.1,p.2)

theorem continuous_cutLevelAt (j : Bool) (b τ₀ : ℝ) :
    Continuous (cutLevelAt F i ν hs tube j b τ₀) :=
  (continuous_cutLevel F i ν hs tube j b).comp
    ((continuous_const.add continuous_fst).prodMk continuous_snd)

/-- The open set on which the shifted level function is jointly smooth. -/
def cutSmoothSet (j : Bool) (b τ₀ : ℝ) : Set (ℝ × normalHyperplane (capAxis i j)) :=
  {p | cutChart F i ν hs tube j b (p.2,τ₀ + p.1) ∈ thickening s (F.boundaryMap '' rim i j)}

theorem isOpen_cutSmoothSet (j : Bool) (b τ₀ : ℝ) :
    IsOpen (cutSmoothSet F i ν hs tube j b τ₀) :=
  isOpen_thickening.preimage ((contDiff_cutChart F i ν hs tube j b).continuous.comp
    (continuous_snd.prodMk (continuous_const.add continuous_fst)))

theorem contDiffOn_cutLevelAt (j : Bool) (b τ₀ : ℝ)
    (curv : F.toImmersedRegion.CurvatureBound ν s)
    (reach : HasReach (F.boundaryMap '' rim i j) s) :
    ContDiffOn ℝ ∞ (cutLevelAt F i ν hs tube j b τ₀) (cutSmoothSet F i ν hs tube j b τ₀) := by
  have hK := contDiffOn_rim_infDist_sq F i j ν tube curv hs reach
  have hchart : ContDiff ℝ ∞ (fun p : ℝ × normalHyperplane (capAxis i j) =>
      cutChart F i ν hs tube j b (p.2,τ₀ + p.1)) :=
    (contDiff_cutChart F i ν hs tube j b).comp
      (contDiff_snd.prodMk (contDiff_const.add contDiff_fst))
  exact (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_const.add contDiffOn_fst))).sub
    (hK.comp hchart.contDiffOn (fun p hp => hp))

/-! ### The local family -/

/-- The local family at a base parameter whose slice is the regular
superlevel `capSuperlevel β t`. -/
private theorem local_core (j : Bool) {b β t τ₀ : ℝ} (H' : AttachData F i ν j s β)
    (ht0 : 0 < t) (ht1 : t ≤ 3*β^2/32)
    (hchart : ∀ w, cutChart F i ν hs tube j b (w,τ₀) = attachingChart F i ν hs tube j β w)
    (hg0 : ∀ w, cutLevel F i ν hs tube j b (τ₀,w) = t - raisedExcess F i ν hs tube j β w) :
    ∃ δ > 0, ∃ N : ℝ → normalHyperplane (capAxis i j) ≃ₘ[ℝ] normalHyperplane (capAxis i j),
      ContDiff ℝ ∞ (fun p : ℝ × normalHyperplane (capAxis i j) => N p.1 p.2) ∧
      ∀ τ, |τ - τ₀| < δ →
        N τ '' capSuperlevel F i ν hs tube j β t = cutPlanar F i ν hs tube j b τ := by
  have hβ := H'.hb
  have hβs := H'.hbs
  have hgs0 : ∀ w, cutLevelAt F i ν hs tube j b τ₀ (0,w) =
      t - raisedExcess F i ν hs tube j β w := by
    intro w
    change cutLevel F i ν hs tube j b (τ₀ + 0,w) = _
    rw [add_zero]
    exact hg0 w
  have hfr := frontier_capSuperlevel F i ν hs tube j H' ht0 ht1
  have hfrc : IsCompact (frontier (capSuperlevel F i ν hs tube j β t)) :=
    (isCompact_capSuperlevel F i ν hs tube j β t).of_isClosed_subset
      isClosed_frontier (isClosed_capSuperlevel F i ν hs tube j β t).frontier_subset
  obtain ⟨G,hGs,hGle,hGzero,hGgerm⟩ := exists_global_defining
    (isOpen_capWindow F i ν hs tube j β) (contDiffOn_capLevel F i ν hs tube j H' t)
    (isClosed_capSuperlevel F i ν hs tube j β t) hfrc
    (fun v hv => mem_capSuperlevel_iff_of_window F i ν hs tube j hv) hfr
  have hsublevel : {x | G x ≤ 0} = capSuperlevel F i ν hs tube j β t := Set.ext fun x => hGle x
  have hlevel : {x | G x = 0} = frontier (capSuperlevel F i ν hs tube j β t) :=
    Set.ext fun x => hGzero x
  have hsubc : IsCompact {x | G x ≤ 0} := hsublevel ▸ isCompact_capSuperlevel F i ν hs tube j β t
  have hzeroΦ : ∀ x, G x = 0 → x ∈ capWindow F i ν hs tube j β ∧
      t - raisedExcess F i ν hs tube j β x = 0 := by
    intro x hx
    have hxf := (hGzero x).mp hx
    rw [hfr] at hxf
    exact hxf
  have hreg : ∀ x, G x = 0 → 0 < ‖fderiv ℝ G x‖ := by
    intro x hx
    have hgerm : G =ᶠ[𝓝 x] fun v => t - raisedExcess F i ν hs tube j β v :=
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
  have hfrsub : frontier (capSuperlevel F i ν hs tube j β t) ⊆
      U ∩ capWindow F i ν hs tube j β := fun x hx =>
    ⟨hUsub hx,(hzeroΦ x ((hGzero x).mpr hx)).1⟩
  obtain ⟨ε₀,hε₀,hεsub⟩ := hfrc.exists_cthickening_subset_open
    (hUopen.inter (isOpen_capWindow F i ν hs tube j β)) hfrsub
  obtain ⟨r,m,hr,hrε,hm,hdata⟩ := LevelStep.exists_data hGs hsubc hreg hε₀
  have htubeK : ∀ x, G x = 0 → ∀ σ, |σ| < r → x + σ • SmoothLevel.normal G x ∈
      cthickening ε₀ (frontier (capSuperlevel F i ν hs tube j β t)) := by
    intro x hx σ hσ
    apply mem_cthickening_of_dist_le _ x _ _ ((hGzero x).mp hx)
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,SmoothLevel.norm_normal G (hreg x hx),mul_one,
      Real.norm_eq_abs]
    exact hσ.le.trans hrε
  have hμ : ∃ μ > 0, ∀ z ∈ closedBall (0 : normalHyperplane (capAxis i j)) capRadius,
      z ∉ thickening r (frontier (capSuperlevel F i ν hs tube j β t)) →
      μ ≤ |raisedExcess F i ν hs tube j β z - t| := by
    have hCc : IsCompact (closedBall (0 : normalHyperplane (capAxis i j)) capRadius \
        thickening r (frontier (capSuperlevel F i ν hs tube j β t))) :=
      (isCompact_closedBall _ _).diff isOpen_thickening
    rcases (closedBall (0 : normalHyperplane (capAxis i j)) capRadius \
        thickening r (frontier (capSuperlevel F i ν hs tube j β t))).eq_empty_or_nonempty
      with he | hne
    · refine ⟨1,one_pos,fun z hz hzn => ?_⟩
      have : z ∈ closedBall (0 : normalHyperplane (capAxis i j)) capRadius \
          thickening r (frontier (capSuperlevel F i ν hs tube j β t)) := ⟨hz,hzn⟩
      rw [he] at this
      exact absurd this (notMem_empty z)
    · have hcont : ContinuousOn (fun z => |raisedExcess F i ν hs tube j β z - t|)
          (closedBall (0 : normalHyperplane (capAxis i j)) capRadius \
            thickening r (frontier (capSuperlevel F i ν hs tube j β t))) :=
        ((continuous_raisedExcess F i ν hs tube j β).sub continuous_const).abs.continuousOn
      obtain ⟨z₀,hz₀,hmin⟩ := hCc.exists_isMinOn hne hcont
      refine ⟨|raisedExcess F i ν hs tube j β z₀ - t|,?_,fun z hz hzn => hmin ⟨hz,hzn⟩⟩
      apply abs_pos.mpr
      intro hzero
      apply hz₀.2
      apply self_subset_thickening hr
      have hval : raisedExcess F i ν hs tube j β z₀ = t := by linarith
      have hmem : z₀ ∈ capSuperlevel F i ν hs tube j β t := ⟨hz₀.1,hval.ge⟩
      have hball := capSuperlevel_subset_ball F i ν hs tube j H' ht0 hmem
      rw [hfr]
      refine ⟨⟨hball,?_⟩,by linarith⟩
      change raisedRimDistanceSq F i ν hs tube j β z₀ < β^2
      change raisedRimDistanceSq F i ν hs tube j β z₀ - (β/2)^2 = t at hval
      nlinarith [sq_pos_of_pos hβ]
  obtain ⟨μ,hμpos,hμ⟩ := hμ
  -- closeness of the shifted family to the reference function
  have hKc : IsCompact (cthickening ε₀ (frontier (capSuperlevel F i ν hs tube j β t))) :=
    hfrc.cthickening
  have hKW : ∀ z ∈ cthickening ε₀ (frontier (capSuperlevel F i ν hs tube j β t)),
      ((0:ℝ),z) ∈ cutSmoothSet F i ν hs tube j b τ₀ := by
    intro z hz
    change cutChart F i ν hs tube j b (z,τ₀ + 0) ∈ thickening s (F.boundaryMap '' rim i j)
    rw [add_zero,hchart,mem_thickening_iff_infDist_lt (physical_rim_nonempty F i H'.dim j)]
    have h₂ : infDist (attachingChart F i ν hs tube j β z) (F.boundaryMap '' rim i j) ^ 2 < β^2 :=
      (hεsub hz).2.2
    have h₀ := infDist_nonneg (x := attachingChart F i ν hs tube j β z)
      (s := F.boundaryMap '' rim i j)
    by_contra hge
    rw [not_lt] at hge
    nlinarith
  have hfg : ∀ z ∈ cthickening ε₀ (frontier (capSuperlevel F i ν hs tube j β t)),
      G =ᶠ[𝓝 z] fun w => cutLevelAt F i ν hs tube j b τ₀ (0,w) := by
    intro z hz
    filter_upwards [hUopen.mem_nhds (hεsub hz).1] with y hy
    rw [hgs0]
    exact hUeq hy
  have hsmoothLevel := contDiffOn_cutLevelAt F i ν hs tube j b τ₀ H'.curv H'.reach
  obtain ⟨η₁,hη₁,hclose⟩ := LevelStep.exists_param_close
    (isOpen_cutSmoothSet F i ν hs tube j b τ₀) hsmoothLevel hKc hKW hfg hm
  obtain ⟨η₂,hη₂,hval⟩ := LevelStep.exists_param_value_close
    (continuous_cutLevelAt F i ν hs tube j b τ₀)
    (isCompact_closedBall (0 : normalHyperplane (capAxis i j)) capRadius) hμpos
  have hδ : 0 < min η₁ η₂ := lt_min hη₁ hη₂
  have hI₁ : ∀ σ ∈ Ioo (-(min η₁ η₂)) (min η₁ η₂), |σ| < η₁ :=
    fun σ hσ => (abs_lt.mpr hσ).trans_le (min_le_left _ _)
  have hI₂ : ∀ σ ∈ Ioo (-(min η₁ η₂)) (min η₁ η₂), |σ| < η₂ :=
    fun σ hσ => (abs_lt.mpr hσ).trans_le (min_le_right _ _)
  have D : ∀ σ ∈ Ioo (-(min η₁ η₂)) (min η₁ η₂),
      LevelStep.Data G (fun x => cutLevelAt F i ν hs tube j b τ₀ (σ,x)) r (r/4) := by
    intro σ hσ
    apply hdata
    intro x hx ρ hρ
    obtain ⟨hWmem,hv,hd⟩ := hclose σ (hI₁ σ hσ) _ (htubeK x hx ρ hρ)
    exact ⟨(hsmoothLevel.contDiffAt
      ((isOpen_cutSmoothSet F i ν hs tube j b τ₀).mem_nhds hWmem)).comp _
        (contDiffAt_const.prodMk contDiffAt_id),hv,hd⟩
  have hjoint : ∀ σ ∈ Ioo (-(min η₁ η₂)) (min η₁ η₂), ∀ x, G x = 0 → ∀ ρ, |ρ| < r →
      ContDiffAt ℝ ∞ (cutLevelAt F i ν hs tube j b τ₀) (σ,x + ρ • SmoothLevel.normal G x) :=
    fun σ hσ x hx ρ hρ => hsmoothLevel.contDiffAt
      ((isOpen_cutSmoothSet F i ν hs tube j b τ₀).mem_nhds
        (hclose σ (hI₁ σ hσ) _ (htubeK x hx ρ hρ)).1)
  have hsmooth := LevelStep.contDiffOn_familyMap D isOpen_Ioo hjoint
  have himg : ∀ σ (hσ : σ ∈ Ioo (-(min η₁ η₂)) (min η₁ η₂)),
      LevelStep.isotopy (D σ hσ) 1 '' {z | G z ≤ 0} = cutPlanar F i ν hs tube j b (τ₀ + σ) := by
    intro σ hσ
    apply LevelStep.isotopy_one_image (D σ hσ)
    · intro x hx ρ hρ
      have hwin := (hεsub (htubeK x hx ρ hρ)).2
      exact ⟨fun h => h.2,fun h => ⟨ball_subset_closedBall hwin.1,h⟩⟩
    · intro z hz
      rw [hGle z]
      rw [hlevel] at hz
      by_cases hzb : z ∈ closedBall (0 : normalHyperplane (capAxis i j)) capRadius
      · have hlow := hμ z hzb hz
        have hlt := hval σ (hI₂ σ hσ) z hzb
        rw [hgs0] at hlt
        obtain ⟨hl,hu⟩ := abs_lt.mp hlt
        rcases le_or_gt t (raisedExcess F i ν hs tube j β z) with hge | hless
        · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hlow
          exact ⟨fun _ => ⟨hzb,hge⟩,fun _ => ⟨hzb,
            show cutLevelAt F i ν hs tube j b τ₀ (σ,z) ≤ 0 by linarith⟩⟩
        · rw [abs_of_neg (sub_neg.mpr hless)] at hlow
          exact ⟨fun h => absurd (show cutLevelAt F i ν hs tube j b τ₀ (σ,z) ≤ 0 from h.2)
            (by linarith),fun h => absurd h.2 (by linarith)⟩
      · exact ⟨fun h => absurd h.1 hzb,fun h => absurd h.1 hzb⟩
  -- the clamp makes the family global in the parameter
  have hmem : ∀ τ : ℝ, CutChain.clamp (min η₁ η₂) (τ - τ₀) ∈ Ioo (-(min η₁ η₂)) (min η₁ η₂) :=
    fun τ => abs_lt.mp (CutChain.abs_clamp_lt hδ _)
  have hN : ContDiff ℝ ∞ (fun p : ℝ × normalHyperplane (capAxis i j) =>
      LevelStep.isotopy (D (CutChain.clamp (min η₁ η₂) (p.1 - τ₀)) (hmem p.1)) 1 p.2) := by
    have hfun : (fun p : ℝ × normalHyperplane (capAxis i j) =>
        LevelStep.isotopy (D (CutChain.clamp (min η₁ η₂) (p.1 - τ₀)) (hmem p.1)) 1 p.2) =
        LevelStep.familyMap D ∘ fun p : ℝ × normalHyperplane (capAxis i j) =>
          (CutChain.clamp (min η₁ η₂) (p.1 - τ₀),p.2) :=
      funext fun p => (LevelStep.familyMap_of_mem D (hmem p.1) p.2).symm
    rw [hfun]
    exact hsmooth.comp_contDiff
      (((CutChain.contDiff_clamp (min η₁ η₂)).comp (contDiff_fst.sub contDiff_const)).prodMk
        contDiff_snd) (fun p => ⟨hmem p.1,trivial⟩)
  refine ⟨min η₁ η₂/2,by positivity,
    fun τ => LevelStep.isotopy (D (CutChain.clamp (min η₁ η₂) (τ - τ₀)) (hmem τ)) 1,hN,?_⟩
  intro τ hτ
  have hc : CutChain.clamp (min η₁ η₂) (τ - τ₀) = τ - τ₀ := CutChain.clamp_of_abs_le hδ hτ.le
  rw [← hsublevel,himg _ (hmem τ),hc]
  congr 1
  ring

variable {b c : ℝ} (H : TubeData F i ν s b c)
include H

/-- **The local planar cut family at any base height of the slab.** -/
theorem exists_local_cut_family (j : Bool) {τ₀ : ℝ} (hτ₀ : |τ₀| ≤ b/32) :
    ∃ δ > 0, ∃ N : ℝ → normalHyperplane (capAxis i j) ≃ₘ[ℝ] normalHyperplane (capAxis i j),
      ContDiff ℝ ∞ (fun p : ℝ × normalHyperplane (capAxis i j) => N p.1 p.2) ∧
      ∀ τ, |τ - τ₀| < δ →
        N τ '' cutPlanar F i ν hs tube j b τ₀ = cutPlanar F i ν hs tube j b τ := by
  obtain ⟨lo,hi⟩ := abs_le.mp hτ₀
  have hb := H.hb
  have hbs := H.hbs
  have H' : AttachData F i ν j s (7*b/8 + 2*τ₀) :=
    ⟨H.dim,H.curv,H.reach j,by linarith,by linarith⟩
  have hprod : 0 ≤ (b/32 - τ₀)*(b/32 + τ₀) := mul_nonneg (by linarith) (by linarith)
  have hbτ : 0 ≤ b*(τ₀ + b/32) := mul_nonneg hb.le (by linarith)
  have ht0 : 0 < 15*b^2/256 + b*τ₀/8 - τ₀^2 := by nlinarith [mul_pos hb hb]
  have ht1 : 15*b^2/256 + b*τ₀/8 - τ₀^2 ≤ 3*(7*b/8 + 2*τ₀)^2/32 := by
    nlinarith [mul_pos hb hb,sq_nonneg τ₀]
  rw [cutPlanar_eq_capSuperlevel F i ν hs tube j b τ₀]
  exact local_core F i ν hs tube j H' ht0 ht1
    (fun w => cutChart_eq_attachingChart F i ν hs tube j b w τ₀)
    (fun w => cutLevel_eq_excess F i ν hs tube j b τ₀ w)

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cutPlanar_eq_capSuperlevel,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.contDiffOn_cutLevelAt,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_local_cut_family] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
