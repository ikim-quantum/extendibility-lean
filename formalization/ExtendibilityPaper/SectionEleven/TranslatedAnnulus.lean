import ExtendibilityPaper.SectionEleven.Translation
import ExtendibilityPaper.Geometry.RoundAnnulusRelativeWidthPath
import ExtendibilityPaper.Geometry.ImmersedLocalDilation
import ExtendibilityPaper.Geometry.TameRelativeFamilyStart

/-! Uniform tame scale for a concentric shell carried by an ambient
translation near the inner sphere and the identity near the outer sphere. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionEleven
open Geometry TameParameterSpace TameRelative RoundAnnulus

variable {d : ℕ} [NeZero d]

section Motion
variable {R : ℝ} (p : Point (boundary d) R)
variable (center delta : Ambient d) (L inner core support : ℝ)
variable (e : Ambient d ≃ₘ[ℝ] Ambient d)
variable (hcore : inner + R < core) (houter : support + R < L)
variable (hIn : ∀ z ∈ closedBall center core, e z = z + delta)
variable (hOut : ∀ z, z ∉ ball center support → e z = z)
variable (hBoundary : ∀ n : RoundAnnulus.Boundary d,
  dist (p.f.boundaryMap n) center = Sum.elim (fun _ => L) (fun _ => inner) n)

private def displacement (n : RoundAnnulus.Boundary d) : Ambient d :=
  Sum.elim (fun _ => 0) (fun _ => delta) n

include hcore houter hIn hOut hBoundary in
private theorem translated_near (n : RoundAnnulus.Boundary d) :
    ∀ z ∈ ball (p.f.boundaryMap n) R, e z = z + displacement delta n := by
  intro z hz
  have hh := mem_ball.mp hz
  cases n with
  | inl n =>
    have ht := dist_triangle (p.f.boundaryMap (Sum.inl n)) z center
    rw [dist_comm (p.f.boundaryMap (Sum.inl n)) z] at ht
    have := hBoundary (Sum.inl n)
    change dist (p.f.boundaryMap (Sum.inl n)) center = L at this
    simpa only [displacement, Sum.elim_inl, add_zero] using
      hOut z (by rw [mem_ball]; linarith)
  | inr n =>
    have ht := dist_triangle z (p.f.boundaryMap (Sum.inr n)) center
    have := hBoundary (Sum.inr n)
    change dist (p.f.boundaryMap (Sum.inr n)) center = inner at this
    exact hIn z (mem_closedBall.mpr (by linarith))

include hcore houter hIn hOut hBoundary in
private theorem translated_germ (n : RoundAnnulus.Boundary d) :
    (e : Ambient d → Ambient d) =ᶠ[𝓝 (p.f.boundaryMap n)]
      (fun z => displacement delta n + (1 : ℝ) • z) := by
  filter_upwards [ball_mem_nhds (p.f.boundaryMap n) p.positive] with z hz
  rw [translated_near p center delta L inner core support e hcore houter hIn hOut hBoundary n z hz,
    one_smul, add_comm]

local notation "hgerm" => translated_germ p center delta L inner core support e hcore houter hIn hOut hBoundary

/-- The original source collar chart serves unchanged on both translated and
fixed components, since the affine formulas hold along every normal segment. -/
def translatedPoint : Point (boundary d) R where
  f := p.f.postcompose e
  boundary_eq := p.boundary_eq
  normal := p.f.postcomposeNormal e p.normal (displacement delta) (fun _ => 1) hgerm
  positive := p.positive
  curvature := p.f.postcompose_curvatureBound_of_one_le e p.normal (displacement delta)
    (fun _ => 1) hgerm (fun _ => le_rfl) p.positive.le p.curvature
  collar_exists := by
    let u := p.collar
    refine ⟨{ chart := u.chart
              source_eq := u.source_eq
              smooth := u.smooth
              smooth_symm := u.smooth_symm
              boundary_eq := u.boundary_eq
              normal_formula := ?_ }⟩
    intro z hz
    change e (p.f.map (u.chart z)) = e (p.f.boundaryMap z.1) - _
    rw [u.normal_formula z hz]
    have h := translated_near p center delta L inner core support e hcore houter hIn hOut hBoundary z.1
    have ht : ImmersedRegion.collarParameter z < R := by rwa [u.source_eq] at hz
    have hm : p.f.boundaryMap z.1 - ImmersedRegion.collarParameter z • p.normal.map z.1 ∈
        ball (p.f.boundaryMap z.1) R := by
      simpa only [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (ImmersedRegion.collarParameter_nonneg z),
        p.normal.norm_one, mul_one] using ht
    rw [h _ hm, h _ (mem_ball_self p.positive)]
    change _ = _ - ImmersedRegion.collarParameter z • p.normal.map z.1
    abel

/-- The ambient motion also transports every exterior point in the working
completion. The fixed and moving outer witness cutoffs use this identity. -/
theorem translatedPoint_completedMap {a : ℝ} (ha : a < R)
    (x : WorkingCollar.Completion (boundary d) a) :
    (translatedPoint p center delta L inner core support e hcore houter hIn hOut hBoundary).completedMap a x =
      e (p.completedMap a x) := by
  obtain ⟨x,rfl⟩ := WorkingCollar.cover_surjective (boundary d) a x
  cases x with
  | inl x =>
    simp only [WorkingCollar.cover, Sum.elim_inl, Point.completedMap_original]
    rfl
  | inr x =>
    rcases x with ⟨n,t⟩
    simp only [WorkingCollar.cover, Sum.elim_inr, Point.completedMap_outer]
    have hbnd : p.f.map ((boundary d).inclusion n) = p.f.boundaryMap n := congrArg (fun b => p.f.map (SmoothBoundary.inclusion b n)) p.boundary_eq.symm
    change e (p.f.map ((boundary d).inclusion n)) - t.val • p.normal.map n =
      e (p.f.map ((boundary d).inclusion n) - t.val • p.normal.map n)
    rw [hbnd]
    have hh := translated_near p center delta L inner core support e hcore houter hIn hOut hBoundary n
    have ht : |t.val| < R := by rw [abs_of_nonpos t.property.2]; linarith [t.property.1]
    have hm : p.f.boundaryMap n - t.val • p.normal.map n ∈ ball (p.f.boundaryMap n) R := by
      simpa only [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, p.normal.norm_one, mul_one] using ht
    rw [hh _ (mem_ball_self p.positive), hh _ hm]
    abel

end Motion
end ExtendibilityPaper.SectionEleven
