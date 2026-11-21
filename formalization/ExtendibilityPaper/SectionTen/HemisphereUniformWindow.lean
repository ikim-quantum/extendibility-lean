import ExtendibilityPaper.SectionTen.LargeWindowBall
import ExtendibilityPaper.SectionTen.HemisphereWindows
import ExtendibilityPaper.Geometry.RoundBallTranslate
import ExtendibilityPaper.Geometry.HalfLipschitzPairBounds
import ExtendibilityPaper.Geometry.HalfLipschitzPairSmoothReplacement

/-! The macroscopic LTQO window of Section 10.16 can be chosen at a
uniform multiple of the configuration radius in physical dimension ≥ 2. -/
noncomputable section
namespace ExtendibilityPaper.SectionTen
open Geometry Geometry.MicroRecipe Set Metric

private theorem translate_ball_window {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : S.Nonempty) {c : E} {b L : ℝ} (hb : 0≤b)
    (hB : S ⊆ closedBall c b) (hL : b<L) :
    ∃ e : E ≃ₜ E, e '' ball 0 1 = thickening L S := by
  let A := (fun x : E => -c+x) '' S
  have hrad : A ⊆ closedBall 0 b := by
    rintro _ ⟨x,hx,rfl⟩
    have h := hB hx
    simpa [mem_closedBall,dist_eq_norm,sub_eq_add_neg,add_comm] using h
  obtain ⟨e,he⟩ := LargeWindow.thickening_is_ball_at_zero (hS.image _) hb hrad hL
  refine ⟨e.trans (Homeomorph.addLeft c),?_⟩
  change ((fun x => c+x) ∘ e) '' ball 0 1 = _
  rw [image_comp,he,←thickening_translate]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,h⟩
    change c+(-c+y)=x at h
    have he : y=x := by simpa [←add_assoc] using h
    exact he ▸ hy
  · intro h
    exact ⟨_,⟨x,h,rfl⟩,by change c+(-c+x)=x; abel⟩

theorem uniform_large_window {n : ℕ} [NeZero n] {R : ℝ} (p : HalfLipschitzPair n R)
    {r₀ : ℝ} (hr₀ : 0<r₀) (hrR : r₀ ≤ R/2) {T : Set (Ambient (n+1))}
    (hT : T.Nonempty) (ht : T ⊆ (p.configuration r₀).discardedSide)
    (L : ℝ) (hL : 2*R ≤ L) :
    (p.configuration r₀).support ⊆ thickening L T ∧
      ∃ e : Ambient (n+1) ≃ₜ Ambient (n+1), e '' ball 0 1 = thickening L T := by
  let x : Ambient n := EuclideanSpace.single 0 1
  have hx : ‖x‖=1 := by simp [x]
  let c := p.lower x
  have htball (S : Set (Ambient (n+1))) (hS : S ⊆ closedBall c (R/2)) :
      thickening r₀ S ⊆ ball c R := by
    intro z hz
    obtain ⟨y,hy,hd⟩ := mem_thickening_iff.mp hz
    have h := mem_closedBall.mp (hS hy)
    exact (show dist z c<R by linarith [dist_triangle z y c])
  have hd : (p.configuration r₀).discardedSide ⊆ ball c R := by
    rw [HalfLipschitzPair.configuration,Configuration.fromRegions_discardedSide]
    exact htball _ (p.upperSheet_subset_closedBall x hx)
  have hs : (p.configuration r₀).support ⊆ ball c R := by
    rw [HalfLipschitzPair.configuration,Configuration.fromRegions_support]
    refine union_subset (union_subset ?_ (htball _ (p.lowerSheet_subset_closedBall x hx)))
      (htball _ (p.upperSheet_subset_closedBall x hx))
    exact (p.interior_subset_closedBall x hx).trans (closedBall_subset_ball (by linarith [p.radius_pos]))
  constructor
  · obtain ⟨y,hy⟩ := hT
    intro z hz
    apply mem_thickening_iff.mpr
    refine ⟨y,hy,?_⟩
    have h := dist_triangle z c y
    rw [dist_comm c y] at h
    linarith [mem_ball.mp (hs hz),mem_ball.mp (hd (ht hy))]
  · exact translate_ball_window hT p.radius_pos.le ((ht.trans hd).trans ball_subset_closedBall)
      (by linarith [p.radius_pos])

end ExtendibilityPaper.SectionTen
