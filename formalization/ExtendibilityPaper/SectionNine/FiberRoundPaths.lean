import ExtendibilityPaper.SectionNine.SeparatedBalls
import ExtendibilityPaper.SectionNine.FiberSeparatedCollars
import ExtendibilityPaper.Geometry.RoundAnnulusRelativeWidthPath
import ExtendibilityPaper.Geometry.RoundAnnulusCompletion
import ExtendibilityPaper.Geometry.TamePointMapExt

/-! Paired separated round annuli form an actual family of tame immersions.
Both the source and the outer and inner boundary labels stay fixed. -/
noncomputable section
open Set Topology Metric
open scoped Manifold ContDiff unitInterval
namespace ExtendibilityPaper.SectionNine.MovingAnnuli
open Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d] {R : ℝ}

private def radialPoint (hR : 0<R) (p : Ambient d × ℝ × ℝ) :
    Point (RoundAnnulus.boundary d) R :=
  RoundAnnulus.point d p.1 (3*R+p.2.1^2+p.2.2^2) (2*R+p.2.1^2) R
    (by positivity) (by nlinarith [sq_nonneg p.2.2]) hR
    (by nlinarith [sq_nonneg p.2.1]) (by nlinarith [sq_nonneg p.2.2])

private theorem continuous_radialPoint (hR : 0<R) :
    Continuous (radialPoint (d := d) hR) := by
  let IP := 𝓘(ℝ,Ambient d × ℝ × ℝ)
  apply Point.continuous_of_jointly_smooth_immersion (IP := IP)
  have ht : ContMDiff (𝓡∂ d) 𝓘(ℝ,ℝ) ∞ (fun p : RoundAnnulus.Source d => p.2.val) :=
    (contMDiff_subtypeVal_Icc.comp contMDiff_snd).comp
      (ProductHalfSpaceModel.contMDiff_fromHalfSpace d (RoundAnnulus.Source d))
  have hn : ContMDiff (𝓡∂ d) (𝓡 d) ∞ (fun p : RoundAnnulus.Source d => (p.1 : Ambient d)) :=
    ((RoundBall.contMDiff_boundary_coe d).comp contMDiff_fst).comp
      (ProductHalfSpaceModel.contMDiff_fromHalfSpace d (RoundAnnulus.Source d))
  have hc : ContDiff ℝ ∞ (Prod.fst : Ambient d × ℝ × ℝ → Ambient d) := contDiff_fst
  have hL : ContDiff ℝ ∞ (fun p : Ambient d × ℝ × ℝ => 3*R + p.2.1^2 + p.2.2^2) := by fun_prop
  have hW : ContDiff ℝ ∞ (fun p : Ambient d × ℝ × ℝ => 2*R + p.2.1^2) := by fun_prop
  exact (hc.contMDiff.comp contMDiff_fst).add (((hL.contMDiff.comp contMDiff_fst).sub
    ((hW.contMDiff.comp contMDiff_fst).mul (ht.comp contMDiff_snd))).smul (hn.comp contMDiff_snd))

/-- Any continuously varying center, outer radius and width satisfying the
two round tameness bounds gives a continuous path in the actual C¹ topology. -/
theorem continuous_round_family {P : Type*} [TopologicalSpace P] (hR : 0<R)
    (c : P→Ambient d) (L w : P→ℝ) (hc : Continuous c) (hL : Continuous L) (hw : Continuous w)
    (hW : ∀ p, 2*R≤w p) (hI : ∀ p, R≤L p-w p) :
    Continuous (fun p => RoundAnnulus.point d (c p) (L p) (w p) R
      (by linarith [hW p]) (by linarith [hI p]) hR (by linarith [hW p]) (hI p)) := by
  let f (p : P) := (c p,Real.sqrt (w p-2*R),Real.sqrt (L p-w p-R))
  have hf : Continuous f := hc.prodMk ((hw.sub continuous_const).sqrt.prodMk
    (((hL.sub hw).sub continuous_const).sqrt))
  convert (continuous_radialPoint (d := d) hR).comp hf using 1
  funext p
  apply Point.eq_of_map_eq
  intro x
  change RoundAnnulus.physicalMap d (c p) (L p) (w p) x =
    RoundAnnulus.physicalMap d (c p) _ _ x
  congr 1
  · dsimp [f]
    rw [Real.sq_sqrt (by linarith [hW p]),Real.sq_sqrt (by linarith [hI p])]
    ring
  · dsimp [f]
    rw [Real.sq_sqrt (by linarith [hW p])]
    ring

/-- A fraction in [0,1] chooses how to allocate the radial length beyond
the minimum inner radius and the minimum shell thickness. -/
def shellWidth (R L : ℝ) (u : I) := 2*R+(u:ℝ)*(L-3*R)

private theorem shellWidth_bounds (_hR : 0<R) {L : ℝ} (hL : 3*R≤L) (u : I) :
    2*R≤shellWidth R L u ∧ R≤L-shellWidth R L u := by
  unfold shellWidth
  constructor <;> nlinarith [mul_nonneg u.property.1 (sub_nonneg.mpr hL),
    mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr hL)]

theorem exists_shellWidth {L w : ℝ} (hw : 2*R≤w) (hi : R≤L-w) :
    ∃ u : I, shellWidth R L u = w := by
  by_cases hL : L=3*R
  · exact ⟨0,by simp [shellWidth,hL]; linarith⟩
  · have h : 0<L-3*R := by rcases lt_or_gt_of_ne hL with h|h <;> linarith
    refine ⟨⟨(w-2*R)/(L-3*R),div_nonneg (by linarith) h.le,
      (div_le_one h).mpr (by linarith)⟩,?_⟩
    change 2*R+(w-2*R)/(L-3*R)*(L-3*R)=w
    rw [div_mul_cancel₀ _ h.ne']
    ring

def shellAt (hR : 0<R) (v : Ambient d × ℝ) (hv : 3*R≤v.2) (u:I) :
    Point (RoundAnnulus.boundary d) R :=
  RoundAnnulus.point d v.1 v.2 (shellWidth R v.2 u) R
    (by linarith [(shellWidth_bounds hR hv u).1]) (by linarith [(shellWidth_bounds hR hv u).2])
    hR (by linarith [(shellWidth_bounds hR hv u).1]) (shellWidth_bounds hR hv u).2

private def segmentFraction (a b : I) : Path a b where
  toFun t := projIcc 0 1 (by norm_num) ((1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
  continuous_toFun := (show Continuous (projIcc (0:ℝ) 1 (by norm_num)) from continuous_projIcc).comp (by fun_prop)
  source' := by apply Subtype.ext; simp [projIcc_of_mem, a.property]
  target' := by apply Subtype.ext; simp [projIcc_of_mem, b.property]

/-- For given end pairs of round annuli, construct a path of the actual
tame annulus parameters retaining clearance at every layer of both completions. -/
theorem joined_round_annuli (hd : 2≤d) (hR : 0<R) {gap : ℝ} (hg : 0≤gap)
    {p q : (Ambient d × ℝ) × (Ambient d × ℝ)} (hp : p∈roundPairs d gap (3*R))
    (hq : q∈roundPairs d gap (3*R)) (u₁ u₂ v₁ v₂ : I) :
    ∃ γ : Path (shellAt hR p.1 hp.1 u₁,shellAt hR p.2 hp.2.1 u₂)
      (shellAt hR q.1 hq.1 v₁,shellAt hR q.2 hq.2.1 v₂),
      ∀ t w, 0≤w → ∀ x y, gap-2*w ≤
        dist ((γ t).1.completedMap w x) ((γ t).2.completedMap w y) := by
  obtain ⟨c,hc⟩ := joined_roundPairs hd hg (by positivity : 0<3*R) hp hq
  let u := segmentFraction u₁ v₁
  let v := segmentFraction u₂ v₂
  let L (t : I) := shellAt hR (c t).1 (hc t).1 (u t)
  let T (t : I) := shellAt hR (c t).2 (hc t).2.1 (v t)
  have hl : Continuous L := continuous_round_family hR _ _ _ c.continuous.fst.fst c.continuous.fst.snd
    (by dsimp [shellWidth]; fun_prop) (fun t => (shellWidth_bounds hR (hc t).1 _).1)
    (fun t => (shellWidth_bounds hR (hc t).1 _).2)
  have ht : Continuous T := continuous_round_family hR _ _ _ c.continuous.snd.fst c.continuous.snd.snd
    (by dsimp [shellWidth]; fun_prop) (fun t => (shellWidth_bounds hR (hc t).2.1 _).1)
    (fun t => (shellWidth_bounds hR (hc t).2.1 _).2)
  refine ⟨⟨⟨fun t => (L t,T t),hl.prodMk ht⟩,?_,?_⟩,?_⟩
  · apply Prod.ext <;> apply Point.eq_of_map_eq <;> intro x
    · change RoundAnnulus.physicalMap d (c 0).1.1 (c 0).1.2 (shellWidth R (c 0).1.2 (u 0)) x=_
      rw [c.source,u.source]
      rfl
    · change RoundAnnulus.physicalMap d (c 0).2.1 (c 0).2.2 (shellWidth R (c 0).2.2 (v 0)) x=_
      rw [c.source,v.source]
      rfl
  · apply Prod.ext <;> apply Point.eq_of_map_eq <;> intro x
    · change RoundAnnulus.physicalMap d (c 1).1.1 (c 1).1.2 (shellWidth R (c 1).1.2 (u 1)) x=_
      rw [c.target,u.target]
      rfl
    · change RoundAnnulus.physicalMap d (c 1).2.1 (c 1).2.2 (shellWidth R (c 1).2.2 (v 1)) x=_
      rw [c.target,v.target]
      rfl
  · intro t w hw x y
    apply completion_clearance (L t) (T t) hw _ x y
    intro m n
    apply point_clearance (hc t)
    · change dist (RoundAnnulus.physicalMap d _ _ _ m) (c t).1.1 ≤ (c t).1.2
      exact (RoundAnnulus.physicalMap_range d _ _ _ (by linarith [(shellWidth_bounds hR (hc t).1 (u t)).1])
        (by linarith [(shellWidth_bounds hR (hc t).1 (u t)).2])).le ⟨m,rfl⟩ |>.2
    · change dist (RoundAnnulus.physicalMap d _ _ _ n) (c t).2.1 ≤ (c t).2.2
      exact (RoundAnnulus.physicalMap_range d _ _ _ (by linarith [(shellWidth_bounds hR (hc t).2.1 (v t)).1])
        (by linarith [(shellWidth_bounds hR (hc t).2.1 (v t)).2])).le ⟨n,rfl⟩ |>.2

end ExtendibilityPaper.SectionNine.MovingAnnuli
