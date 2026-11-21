import ExtendibilityPaper.SectionNine.HairpinSeedGeometryFingerRadius
import ExtendibilityPaper.Geometry.WorkingCollarSmallEmbeddedCompletion
import ExtendibilityPaper.Geometry.OutwardNormalFamilyLift

/-! A straight-neck disk keeps a uniformly embedded full outer completion
as well as its inward normal collar under arbitrary elongation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Set Metric Topology Filter
open scoped ContDiff Manifold RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Geometry Hairpin TameParameterSpace WorkingCollar
variable {d : ℕ} {R L w : ℝ}
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d+2)) M]
variable [TopologicalSpace N] [ChartedSpace (Geometry.Ambient ((d+2)-1)) N]
variable {b : SmoothBoundary (d+2) M N}

def stretchPoint (p : Point b R) (hn : StraightNeck p.f p.normal) (hR : R≤1/4) (hL : 0≤L) :
    Point b R :=
  ⟨p.f.postcompose (stretch d hL),p.boundary_eq,neckNormal p.f p.normal hn hL,p.positive,
    neck_curvature p.f p.normal hn hL p.curvature,⟨neckCollar p.f p.normal hn hL hR p.collar⟩⟩

/-- The material normal lines on both sides of the boundary commute with
the elongating ambient chart up to the full common radius. -/
theorem stretch_signed_normal (p : Point b R) (hn : StraightNeck p.f p.normal)
    (hL : 0≤L) (n : N) {s : ℝ} (hs : |s|≤1/4) :
    stretch d hL (p.f.boundaryMap n - s • p.normal.map n)=
      stretch d hL (p.f.boundaryMap n) - s • p.normal.map n := by
  let q := p.f.boundaryMap n
  let v := p.normal.map n
  have hv : |v 0|≤1 := by simpa [v,Real.norm_eq_abs,p.normal.norm_one] using PiLp.norm_apply_le (p.normal.map n) 0
  have ht : |s*v 0|≤1/4 := by rw [abs_mul]; nlinarith [mul_le_mul_of_nonneg_left hv (abs_nonneg s)]
  have he : shift L (q 0-s*v 0)=shift L (q 0) := by
    by_cases h : |q 0|<1/2
    · simp [v,hn n h]
    rcases le_or_gt (q 0) 0 with h₀|h₀
    · rw [abs_of_nonpos h₀] at h
      rw [shift_neg (by linarith [(abs_le.mp ht).1]),shift_neg (by linarith)]
    · rw [abs_of_pos h₀] at h
      rw [shift_pos (by linarith [(abs_le.mp ht).2]),shift_pos (by linarith)]
  rw [stretch_apply,stretch_apply]
  change q-s • v + shift L (q 0-s*v 0) • axis d=q+shift L (q 0) • axis d -s • v
  rw [he]; abel

theorem stretch_completedMap (p : Point b R) (hn : StraightNeck p.f p.normal) (hR : R≤1/4)
    (hL : 0≤L) (hw : w≤R) (x : Completion b w) :
    (stretchPoint p hn hR hL).completedMap w x=stretch d hL (p.completedMap w x) := by
  obtain ⟨x,rfl⟩ := cover_surjective b w x
  rcases x with y|⟨n,s⟩
  · change (stretchPoint p hn hR hL).completedMap w (original b w y)=_
    rw [Point.completedMap_original]
    change _=stretch d hL (p.completedMap w (original b w y))
    rw [Point.completedMap_original]; rfl
  · change (stretchPoint p hn hR hL).completedMap w (outer b w (n,s))=stretch d hL (p.completedMap w (outer b w (n,s)))
    rw [Point.completedMap_outer,Point.completedMap_outer]
    have hbn : b.inclusion n=p.f.boundary.inclusion n := by rw [p.boundary_eq]
    rw [hbn]
    exact (stretch_signed_normal p hn hL n (by
      rw [abs_of_nonpos s.property.2]; linarith [s.property.1])).symm

/-- Both radii precede the length. The actual native track records
injectivity on the full source completion at every width up to ε. -/
theorem exists_uniform_disk_track (F : SmoothDiskEmbedding (d+2))
    (hn : ∀ ν, StraightNeck F.toImmersedRegion ν) :
    ∃ R : ℝ, 0<R ∧ ∃ ε : ℝ,0<ε ∧ ε<R ∧ ∀ ell (he : 0≤ell),
      ∃ q : unitInterval→Point (RoundBall.boundary (d+2)) R, Continuous q ∧
        (∀ t,(q t).f=(F.postcompose (stretch d (mul_nonneg he (Real.smoothTransition.nonneg t.val)))).toImmersedRegion) ∧
        ∀ t a, 0≤a → a≤ε → Function.Injective ((q t).completedMap a) := by
  let f := F.toImmersedRegion
  let b := RoundBall.collar (d+2) 0 1 zero_lt_one
  obtain ⟨e,he,ν,hc,⟨u⟩⟩ := b.exists_isTame_of_compact_source zero_lt_one f rfl
  let R := min e (1/4:ℝ)
  have hR : 0<R := lt_min he (by norm_num)
  let p : Point (RoundBall.boundary (d+2)) R :=
    ⟨f,rfl,ν,hR,hc.mono (min_le_left _ _),⟨u.restrictScale (min_le_left _ _)⟩⟩
  obtain ⟨ε,hε,hεR,hI⟩ := p.exists_small_embedded_completion F.isClosedEmbedding_map.injective
  refine ⟨R,hR,ε,hε,hεR,?_⟩
  intro ell he
  let h (t : ℝ) := mul_nonneg he (Real.smoothTransition.nonneg t)
  let q (t : ℝ) := stretchPoint p (hn ν) (min_le_right _ _) (h t)
  have hq : Continuous q := by
    apply Point.continuous_of_jointly_smooth_immersion (IP:=𝓘(ℝ,ℝ))
    have hf : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ (d+2))) (𝓡 (d+2)) ∞
      (fun z : ℝ×RoundBall.Source (d+2) => F.map z.2) := F.map.contMDiff.comp contMDiff_snd
    have hax := (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (d+2))).contMDiff.comp hf
    have hs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t : ℝ => ell*Real.smoothTransition t) :=
      contMDiff_const.mul Real.smoothTransition.contDiff.contMDiff
    change ContMDiff _ _ ∞ (fun z : ℝ×RoundBall.Source (d+2) => stretch d (h z.1) (F.map z.2))
    simp only [stretch_apply]
    exact hf.add ((smooth_shift.contMDiff.comp ((hs.comp contMDiff_fst).prodMk_space hax)).smul contMDiff_const)
  refine ⟨fun t => q t.val,hq.comp continuous_subtype_val,fun _ => rfl,?_⟩
  intro t a ha hε' x y hxy
  let e := stretch d (h t.val)
  apply (hI a ha hε').injective
  apply e.injective
  exact (stretch_completedMap p (hn ν) _ (h t.val) (hε'.trans hεR.le) x).symm.trans
    (hxy.trans (stretch_completedMap p (hn ν) _ (h t.val) (hε'.trans hεR.le) y))

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.stretch_completedMap,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.exists_uniform_disk_track] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
