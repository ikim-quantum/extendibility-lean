import ExtendibilityPaper.SectionNine.MergingWholeTrench

/-!
# The global normal collar of the rounded tube body

One globally `C∞` function agrees with the defining function of the rounded
tube body near its whole compact frontier. It vanishes on the frontier with
gradient at least one third. Every frontier point has a flattening chart with
`C∞` inverse in which the body is a closed half space and its frontier the
bounding hyperplane. The normal offset is injective on the whole frontier
through depth `c·b/400`.

For the collar, colliding normal segments have feet closer than `b/6400`.
Either one foot is within `11b/16` of a rim, and then both lie on that rim's
rounded patch, or both feet are farther than `5b/8` from both rims, and then
both lie on the offset sphere where the normal is the sphere's own normal.
Only the convex ball is treated; nothing is claimed for the annuli.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function Filter
open scoped InnerProductSpace ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

variable {b c : ℝ} (H : TubeData F i ν s b c)
include H

/-- A single globally `C∞` function agrees with the defining function on a
neighborhood of the whole frontier of the body. -/
theorem exists_smooth_wholeTrench :
    ∃ G : Ambient d → ℝ, ContDiff ℝ ∞ G ∧
      G =ᶠ[𝓝ˢ (frontier (roundedTubeBody F i ν hs tube b c))] wholeTrench F i ν hs tube b c :=
  BridgeFrame.compact_extension_on_open isOpen_thickening
    (isCompact_frontier_roundedTubeBody F i ν hs tube H)
    (fun x hx => by
      rw [frontier_roundedTubeBody F i ν hs tube H] at hx
      exact hx.1)
    (contDiffOn_wholeTrench F i ν hs tube H)

variable {G : Ambient d → ℝ}
  (hG : G =ᶠ[𝓝ˢ (frontier (roundedTubeBody F i ν hs tube b c))] wholeTrench F i ν hs tube b c)
include hG

omit H in
theorem wholeTrench_germ {x : Ambient d} (hx : x ∈ frontier (roundedTubeBody F i ν hs tube b c)) :
    G =ᶠ[𝓝 x] wholeTrench F i ν hs tube b c :=
  hG.filter_mono (nhds_le_nhdsSet hx)

/-- The global function vanishes on the frontier with gradient at least one third. -/
theorem wholeTrench_defining_gradient {x : Ambient d}
    (hx : x ∈ frontier (roundedTubeBody F i ν hs tube b c)) :
    G x = 0 ∧ 1/3 ≤ ‖fderiv ℝ G x‖ := by
  have hgerm := wholeTrench_germ F i ν hs tube hG hx
  have hfr := hx
  rw [frontier_roundedTubeBody F i ν hs tube H] at hfr
  refine ⟨hgerm.self_of_nhds.trans hfr.2,?_⟩
  rw [hgerm.fderiv_eq]
  exact wholeTrench_gradient F i ν hs tube H hfr.1 hfr.2

/-- Each frontier point has an ambient flattening chart, `C∞` with `C∞`
inverse on its open target, in which the body is the closed half space where
the last coordinate is nonpositive and the frontier is the hyperplane where
it vanishes. -/
theorem roundedTubeBody_flattening (hGs : ContDiff ℝ ∞ G) {x : Ambient d}
    (hx : x ∈ frontier (roundedTubeBody F i ν hs tube b c)) :
    ∃ e : OpenPartialHomeomorph (Ambient d) (normalHyperplane (SmoothLevel.normal G x) × ℝ),
      x ∈ e.source ∧ e x = 0 ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ z ∈ e.source, (z ∈ roundedTubeBody F i ν hs tube b c ↔ (e z).2 ≤ 0) ∧
        (z ∈ frontier (roundedTubeBody F i ν hs tube b c) ↔ (e z).2 = 0) := by
  obtain ⟨hzero,hgrad⟩ := wholeTrench_defining_gradient F i ν hs tube H hG hx
  have hpos : 0 < ‖fderiv ℝ G x‖ := lt_of_lt_of_le (by norm_num) hgrad
  obtain ⟨e,hxe,hex,hform,hsmooth,hinv⟩ := SmoothLevel.exists_smooth_level_flattening hGs hpos
  have hfr := hx
  rw [frontier_roundedTubeBody F i ν hs tube H] at hfr
  have hnear : ∀ᶠ z in 𝓝 x, G z = wholeTrench F i ν hs tube b c z ∧
      z ∈ thickening s (range F.boundaryMap) :=
    (wholeTrench_germ F i ν hs tube hG hx).and (isOpen_thickening.mem_nhds hfr.1)
  obtain ⟨W,hW,hWopen,hxW⟩ := _root_.eventually_nhds_iff.mp hnear
  have hsource : (e.restr W).source = e.source ∩ W := e.restr_source' W hWopen
  have htarget : (e.restr W).target ⊆ e.target := by
    intro y hy
    have hmem := (e.restr W).map_target hy
    rw [hsource] at hmem
    have hright : e (e.symm y) = y := (e.restr W).right_inv hy
    exact hright ▸ e.map_source hmem.1
  refine ⟨e.restr W,?_,hex,hsmooth.contDiffOn,hinv.mono htarget,?_⟩
  · rw [hsource]
    exact ⟨hxe,hxW⟩
  · intro z hz
    rw [hsource] at hz
    obtain ⟨hGz,hzt⟩ := hW z hz.2
    have hlast : ((e.restr W) z).2 = wholeTrench F i ν hs tube b c z/‖fderiv ℝ G x‖ := by
      change (e z).2 = _
      rw [hform z,hzero,sub_zero,hGz]
    rw [hlast,mem_roundedTubeBody_iff_of_tube F i ν hs tube H hzt,
      frontier_roundedTubeBody F i ν hs tube H,div_le_iff₀ hpos,zero_mul,div_eq_zero_iff]
    exact ⟨Iff.rfl,fun h => Or.inl h.2,fun h => ⟨hzt,h.resolve_right hpos.ne'⟩⟩

/-- A frontier point farther than `5b/8` from both rims lies on the offset
sphere, and the normal of the global function there is the outward normal of
the sphere at its foot. -/
theorem far_frontier_point {x : Ambient d}
    (hx : x ∈ frontier (roundedTubeBody F i ν hs tube b c))
    (far : ∀ j, 5*b/8 < infDist x (F.boundaryMap '' rim i j)) :
    ∃ p : Boundary d, F.boundaryMap p + (b/2) • (outN).map p = x ∧
      SmoothLevel.normal G x = (outN).map p := by
  have curvOut := F.outwardNormal_curvatureBound ν hs tube H.curv
  have hfr := hx
  rw [frontier_roundedTubeBody F i ν hs tube H] at hfr
  obtain ⟨hxt,hzero⟩ := hfr
  let q := F.toImmersedRegion.normalTubeCoordinates outN outTube ⟨x,hxt⟩
  have hq : WorkingCollar.normalTube F.toImmersedRegion outN (q.val.1,q.val.2) = x :=
    F.toImmersedRegion.normalTubeCoordinates_right outN outTube ⟨x,hxt⟩
  have hn : |q.val.2| < s := abs_lt.mpr q.property.2
  have height := F.signedNormalHeight_normalTube outN outTube q.val.1 q.val.2 hn
  rw [hq] at height
  have htop := wholeTrench_eq_top F i ν hs tube H (x := x) (fun j => (far j).le)
  rw [hzero,seamTop,height] at htop
  have hhalf : q.val.2 = b/2 := by linarith
  refine ⟨q.val.1,?_,?_⟩
  · rw [← hhalf]
    exact hq
  · have hd : HasFDerivAt (seamTop F outN outTube b) (innerSL ℝ ((outN).map q.val.1)) x := by
      have h := (F.hasFDerivAt_signedNormalHeight_normalTube outN outTube curvOut q.val.1
        q.val.2 hn).sub_const (b/2)
      rwa [hq] at h
    have hgrad : SmoothLevel.scalarGradient (seamTop F outN outTube b) x = (outN).map q.val.1 := by
      apply ext_inner_right ℝ
      intro w
      rw [SmoothLevel.inner_scalarGradient,hd.fderiv,innerSL_apply_apply]
    rw [SmoothLevel.normal_eq_of_eventuallyEq ((wholeTrench_germ F i ν hs tube hG hx).trans
      (wholeTrench_eventuallyEq_top F i ν hs tube H far)),SmoothLevel.normal,hgrad,
      (outN).norm_one,inv_one,one_smul]

/-- Two colliding normal segments with both feet within `3b/4` of the same
rim coincide, by the collar of that rim's rounded patch. -/
theorem near_collision {j : Bool} {x y : Ambient d} {t t' : ℝ}
    (hx : x ∈ frontier (roundedTubeBody F i ν hs tube b c))
    (hy : y ∈ frontier (roundedTubeBody F i ν hs tube b c))
    (nx : infDist x (F.boundaryMap '' rim i j) < 3*b/4)
    (ny : infDist y (F.boundaryMap '' rim i j) < 3*b/4)
    (ht : t ∈ Ioo (-(c*b/400)) (c*b/400)) (ht' : t' ∈ Ioo (-(c*b/400)) (c*b/400))
    (heq : x + t • SmoothLevel.normal G x = y + t' • SmoothLevel.normal G y) :
    (x,t) = (y,t') := by
  have curvOut := F.outwardNormal_curvatureBound ν hs tube H.curv
  have hfx := hx
  have hfy := hy
  rw [frontier_roundedTubeBody F i ν hs tube H] at hfx hfy
  have px : x ∈ roundedTrenchPatch F outN outTube (F.boundaryMap '' rim i j) b c :=
    ⟨(wholeTrench_eq_of_near F i ν hs tube H nx).symm.trans hfx.2,nx⟩
  have py : y ∈ roundedTrenchPatch F outN outTube (F.boundaryMap '' rim i j) b c :=
    ⟨(wholeTrench_eq_of_near F i ν hs tube H ny).symm.trans hfy.2,ny⟩
  have nGx := SmoothLevel.normal_eq_of_eventuallyEq ((wholeTrench_germ F i ν hs tube hG hx).trans
    (wholeTrench_eventuallyEq_near F i ν hs tube H nx))
  have nGy := SmoothLevel.normal_eq_of_eventuallyEq ((wholeTrench_germ F i ν hs tube hG hy).trans
    (wholeTrench_eventuallyEq_near F i ν hs tube H ny))
  have inj : InjOn (fun v : Ambient d × ℝ => v.1 + v.2 • SmoothLevel.normal
      (roundedTrench F outN outTube (F.boundaryMap '' rim i j) b c) v.1)
      (roundedTrenchPatch F outN outTube (F.boundaryMap '' rim i j) b c ×ˢ
        Ioo (-(c*b/400)) (c*b/400)) :=
    rounded_trench_tube_injective F outN outTube (isCompact_rimImage F i j)
      (physical_rim_nonempty F i H.dim j) (image_subset_range _ _) (H.reach j) curvOut H.hb H.hbs
      H.hc0 H.hc1
  rw [nGx,nGy] at heq
  have hmx : (x,t) ∈ roundedTrenchPatch F outN outTube (F.boundaryMap '' rim i j) b c ×ˢ
      Ioo (-(c*b/400)) (c*b/400) := ⟨px,ht⟩
  have hmy : (y,t') ∈ roundedTrenchPatch F outN outTube (F.boundaryMap '' rim i j) b c ×ˢ
      Ioo (-(c*b/400)) (c*b/400) := ⟨py,ht'⟩
  exact inj hmx hmy heq

/-- Two colliding normal segments with both feet farther than `5b/8` from
both rims coincide, by injectivity of the normal tube of the sphere. -/
theorem far_collision {x y : Ambient d} {t t' : ℝ}
    (hx : x ∈ frontier (roundedTubeBody F i ν hs tube b c))
    (hy : y ∈ frontier (roundedTubeBody F i ν hs tube b c))
    (fx : ∀ j, 5*b/8 < infDist x (F.boundaryMap '' rim i j))
    (fy : ∀ j, 5*b/8 < infDist y (F.boundaryMap '' rim i j))
    (ht : t ∈ Ioo (-(c*b/400)) (c*b/400)) (ht' : t' ∈ Ioo (-(c*b/400)) (c*b/400))
    (heq : x + t • SmoothLevel.normal G x = y + t' • SmoothLevel.normal G y) :
    (x,t) = (y,t') := by
  have hb := H.hb
  have hbs := H.hbs
  have hcb : c*b ≤ b/32 := by nlinarith [H.hc1]
  obtain ⟨p,hpx,hpn⟩ := far_frontier_point F i ν hs tube H hG hx fx
  obtain ⟨q,hqy,hqn⟩ := far_frontier_point F i ν hs tube H hG hy fy
  rw [hpn,hqn,← hpx,← hqy,add_assoc,add_assoc,← add_smul,← add_smul] at heq
  have hmem (r : ℝ) (hr : r ∈ Ioo (-(c*b/400)) (c*b/400)) : b/2 + r ∈ Ioo (-s) s := by
    constructor <;> linarith [hr.1,hr.2]
  have hp : (p,b/2 + t) ∈ (univ : Set (Boundary d)) ×ˢ Ioo (-s) s := ⟨trivial,hmem t ht⟩
  have hq : (q,b/2 + t') ∈ (univ : Set (Boundary d)) ×ˢ Ioo (-s) s := ⟨trivial,hmem t' ht'⟩
  have hpair : (p,b/2 + t) = (q,b/2 + t') := outTube hp hq heq
  obtain ⟨hpq,htt⟩ := Prod.mk.inj hpair
  subst hpq
  have htt' : t = t' := by linarith
  subst htt'
  rw [← hpx,← hqy]

/-- The normal offset of the global function is injective on the whole
frontier of the body through depth `c·b/400`. -/
theorem roundedTubeBody_collar_injective :
    InjOn (fun v : Ambient d × ℝ => v.1 + v.2 • SmoothLevel.normal G v.1)
      (frontier (roundedTubeBody F i ν hs tube b c) ×ˢ Ioo (-(c*b/400)) (c*b/400)) := by
  have hb := H.hb
  have hcb : c*b ≤ b/32 := by nlinarith [H.hc1]
  have unit {z : Ambient d} (hz : z ∈ frontier (roundedTubeBody F i ν hs tube b c)) :
      ‖SmoothLevel.normal G z‖ = 1 :=
    SmoothLevel.norm_normal G (lt_of_lt_of_le (by norm_num)
      (wholeTrench_defining_gradient F i ν hs tube H hG hz).2)
  rintro ⟨x,t⟩ ⟨hx,ht⟩ ⟨y,t'⟩ ⟨hy,ht'⟩ heq
  change x + t • SmoothLevel.normal G x = y + t' • SmoothLevel.normal G y at heq
  have hdist : dist x y < b/6400 := by
    have he : x - y = t' • SmoothLevel.normal G y - t • SmoothLevel.normal G x := by
      rw [sub_eq_sub_iff_add_eq_add]
      simpa only [add_comm] using heq
    have hn := norm_sub_le (t' • SmoothLevel.normal G y) (t • SmoothLevel.normal G x)
    rw [norm_smul,norm_smul,unit hy,unit hx,mul_one,mul_one,Real.norm_eq_abs,
      Real.norm_eq_abs] at hn
    rw [dist_eq_norm,he]
    linarith [abs_lt.mpr ht,abs_lt.mpr ht']
  by_cases hnear : ∃ j, infDist x (F.boundaryMap '' rim i j) < 11*b/16
  · obtain ⟨j,nx⟩ := hnear
    have ny : infDist y (F.boundaryMap '' rim i j) < 3*b/4 := by
      have h := infDist_le_infDist_add_dist (s := F.boundaryMap '' rim i j) (x := y) (y := x)
      rw [dist_comm] at h
      linarith
    exact near_collision F i ν hs tube H hG hx hy (by linarith) ny ht ht' heq
  · have fx : ∀ j, 5*b/8 < infDist x (F.boundaryMap '' rim i j) := fun j => by
      linarith [not_lt.mp (not_exists.mp hnear j)]
    have fy : ∀ j, 5*b/8 < infDist y (F.boundaryMap '' rim i j) := fun j => by
      have h := infDist_le_infDist_add_dist (s := F.boundaryMap '' rim i j) (x := x) (y := y)
      linarith [not_lt.mp (not_exists.mp hnear j)]
    exact far_collision F i ν hs tube H hG hx hy fx fy ht ht' heq

/-- The outward parallel ball with its two rounded trenches is a compact
smooth domain: its frontier is compact, cut out near itself by one globally
`C∞` function with gradient at least one third, flattened by `C∞` charts in
which the body is a closed half space, and it has a global normal collar of
width `c·b/400` on which the normal offset is injective. -/
theorem roundedTubeBody_smooth_boundary_collar :
    IsCompact (roundedTubeBody F i ν hs tube b c) ∧
    IsCompact (frontier (roundedTubeBody F i ν hs tube b c)) ∧
    (∀ x ∈ frontier (roundedTubeBody F i ν hs tube b c), G x = 0 ∧ 1/3 ≤ ‖fderiv ℝ G x‖) ∧
    (ContDiff ℝ ∞ G → ∀ x ∈ frontier (roundedTubeBody F i ν hs tube b c),
      ∃ e : OpenPartialHomeomorph (Ambient d) (normalHyperplane (SmoothLevel.normal G x) × ℝ),
        x ∈ e.source ∧ e x = 0 ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
        ∀ z ∈ e.source, (z ∈ roundedTubeBody F i ν hs tube b c ↔ (e z).2 ≤ 0) ∧
          (z ∈ frontier (roundedTubeBody F i ν hs tube b c) ↔ (e z).2 = 0)) ∧
    InjOn (fun v : Ambient d × ℝ => v.1 + v.2 • SmoothLevel.normal G v.1)
      (frontier (roundedTubeBody F i ν hs tube b c) ×ˢ Ioo (-(c*b/400)) (c*b/400)) :=
  ⟨isCompact_roundedTubeBody F i ν hs tube H,isCompact_frontier_roundedTubeBody F i ν hs tube H,
    fun _ hx => wholeTrench_defining_gradient F i ν hs tube H hG hx,
    fun hGs _ hx => roundedTubeBody_flattening F i ν hs tube H hG hGs hx,
    roundedTubeBody_collar_injective F i ν hs tube H hG⟩

omit H hG in
/-- The statement from the physical hypotheses: dimension at least two, a
tame sphere at scale `s`, trench scale `0 < b ≤ a ≤ s/4`, rounding width
`0 < c ≤ 1/32`, caps separated by `s`, and each rim with reach `s`. -/
theorem roundedTubeBody_frontier_hypersurface (hd : 2 ≤ d)
    (curv : F.toImmersedRegion.CurvatureBound ν s) {a : ℝ} (hb : 0 < b) (fit : b ≤ a)
    (scale : a ≤ s/4) (hc0 : 0 < c) (hc1 : c ≤ 1/32)
    (hsep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s ≤ dist p q)
    (hΓ : ∀ j, HasReach (F.boundaryMap '' rim i j) s) :
    IsCompact (roundedTubeBody F i ν hs tube b c) ∧
    IsCompact (frontier (roundedTubeBody F i ν hs tube b c)) ∧
    ∃ G : Ambient d → ℝ, ContDiff ℝ ∞ G ∧
      (∀ x ∈ frontier (roundedTubeBody F i ν hs tube b c), G x = 0 ∧ 1/3 ≤ ‖fderiv ℝ G x‖ ∧
        ∃ e : OpenPartialHomeomorph (Ambient d) (normalHyperplane (SmoothLevel.normal G x) × ℝ),
          x ∈ e.source ∧ e x = 0 ∧ ContDiffOn ℝ ∞ e e.source ∧
          ContDiffOn ℝ ∞ e.symm e.target ∧
          ∀ z ∈ e.source, (z ∈ roundedTubeBody F i ν hs tube b c ↔ (e z).2 ≤ 0) ∧
            (z ∈ frontier (roundedTubeBody F i ν hs tube b c) ↔ (e z).2 = 0)) ∧
      InjOn (fun v : Ambient d × ℝ => v.1 + v.2 • SmoothLevel.normal G v.1)
        (frontier (roundedTubeBody F i ν hs tube b c) ×ˢ Ioo (-(c*b/400)) (c*b/400)) := by
  have H : TubeData F i ν s b c := ⟨hd,curv,hb,by linarith,hc0,hc1,hsep,hΓ⟩
  obtain ⟨G,hGs,hG⟩ := exists_smooth_wholeTrench F i ν hs tube H
  obtain ⟨hT,hfr,hgrad,hchart,hinj⟩ :=
    roundedTubeBody_smooth_boundary_collar F i ν hs tube H hG
  exact ⟨hT,hfr,G,hGs,fun x hx => ⟨(hgrad x hx).1,(hgrad x hx).2,hchart hGs x hx⟩,hinj⟩

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.exists_smooth_wholeTrench,
      ``ExtendibilityPaper.SectionNine.StandardMerging.wholeTrench_defining_gradient,
      ``ExtendibilityPaper.SectionNine.StandardMerging.roundedTubeBody_flattening,
      ``ExtendibilityPaper.SectionNine.StandardMerging.far_frontier_point,
      ``ExtendibilityPaper.SectionNine.StandardMerging.roundedTubeBody_collar_injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.roundedTubeBody_smooth_boundary_collar,
      ``ExtendibilityPaper.SectionNine.StandardMerging.roundedTubeBody_frontier_hypersurface] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
