import ExtendibilityPaper.SectionNine.BridgeFrameRoundMark
import ExtendibilityPaper.SectionNine.BridgeFrameSafeCaps

/-! Smooth simultaneous placement of two complete marked round annuli with
their original clearance, including tangent outer balls. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ}

structure MarkedEndPlacement (e f : RoundMarkedEnd d) where
  family : ℝ → Ambient d ≃ₘ[ℝ] Ambient d
  smooth : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => family z.1 z.2)
  start : ∀ x, family 0 x=x
  marked : family 1 e.mark=f.mark
  filling : family 1 '' e.filled=f.filled
  shell : family 1 '' e.shell=f.shell

/-- Two independent initial shell radii, arbitrary marks and even an
exchange of the two centers are allowed. The shell and its filling travel
under the same smooth spatial similarity on each end. -/
theorem place_round_pair (hd : 2≤d) (e f e' f' : RoundMarkedEnd d) {δ : ℝ} (hδ : 0≤δ)
    (hdis : Disjoint (interior e.filled) (interior f.filled))
    (hdis' : Disjoint (interior e'.filled) (interior f'.filled))
    (hsep : ∀ x∈e.filled, ∀ y∈f.filled, δ≤dist x y)
    (hsep' : ∀ x∈e'.filled, ∀ y∈f'.filled, δ≤dist x y) :
    ∃ (P : MarkedEndPlacement e e') (Q : MarkedEndPlacement f f'),
      (∀ t, Disjoint (P.family t '' interior e.filled) (Q.family t '' interior f.filled)) ∧
      ∀ t, ∀ x∈P.family t '' e.filled, ∀ y∈Q.family t '' f.filled, δ≤dist x y := by
  let L (a b : RoundMarkedEnd d) := ‖b.center-a.center‖
  have gap (a b : RoundMarkedEnd d) (hh : Disjoint (interior a.filled) (interior b.filled))
      (hs : ∀ x∈a.filled, ∀ y∈b.filled, δ≤dist x y) : δ+a.radius+b.radius≤L a b := by
    simp only [RoundMarkedEnd.filled,interior_closedBall _ a.positive.ne',interior_closedBall _ b.positive.ne'] at hh
    simpa [L,←dist_eq_norm,dist_comm b.center] using center_gap a.center b.center a.positive b.positive hδ hh hs
  have h0 := gap e f hdis hsep
  have h1 := gap e' f' hdis' hsep'
  have l0 : 0<L e f := by linarith [e.positive,f.positive]
  have l1 : 0<L e' f' := by linarith [e'.positive,f'.positive]
  let dir (a b : RoundMarkedEnd d) := (L a b)⁻¹ • (b.center-a.center)
  have hu (a b : RoundMarkedEnd d) (hl : 0<L a b) : ‖dir a b‖=1 := by
    change ‖(L a b)⁻¹ • (b.center-a.center)‖=1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hl.le)]
    exact inv_mul_cancel₀ hl.ne'
  obtain ⟨A,hA,hA₀,hA₁⟩ := smooth_sphere_rotation (E:=Ambient d) (by simpa [Ambient] using hd)
    (dir e f) (dir e' f') ((hu _ _ l0).trans (hu _ _ l1).symm)
  let b := Real.smoothTransition
  have b₀ (t : ℝ) : 0≤b t := Real.smoothTransition.nonneg _
  have b₁ (t : ℝ) : b t≤1 := Real.smoothTransition.le_one _
  let mix (x y t : ℝ) := (1-b t)*x+b t*y
  have hm (x y : ℝ) : ContDiff ℝ ∞ (mix x y) :=
    ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
      (Real.smoothTransition.contDiff.mul contDiff_const)
  have pos (x y : ℝ) (hx : 0<x) (hy : 0<y) (t : ℝ) : 0<mix x y t := by
    have hmin := lt_min hx hy
    change 0<(1-b t)*x+b t*y
    nlinarith [mul_nonneg (sub_nonneg.mpr (b₁ t)) (sub_nonneg.mpr (min_le_left x y)),
      mul_nonneg (b₀ t) (sub_nonneg.mpr (min_le_right x y))]
  let p (t : ℝ) := (1-b t) • e.center+b t • e'.center
  let c (t : ℝ) := p t+mix (L e f) (L e' f') t • A t (dir e f)
  have hp : ContDiff ℝ ∞ p := ((contDiff_const.sub Real.smoothTransition.contDiff).smul contDiff_const).add
    (Real.smoothTransition.contDiff.smul contDiff_const)
  have hc : ContDiff ℝ ∞ c := hp.add ((hm _ _).smul (hA.comp (contDiff_id.prodMk contDiff_const)))
  obtain ⟨H,hH,hH₀,markH,hF,hS⟩ := e.transport e' hd p (mix e.radius e'.radius) hp (hm _ _)
    (pos _ _ e.positive e'.positive) (by simp [p,b]) (by simp [p,b]) (by simp [mix,b]) (by simp [mix,b])
  obtain ⟨J,hJ,hJ₀,markJ,hF',hS'⟩ := f.transport f' hd c (mix f.radius f'.radius) hc (hm _ _)
    (pos _ _ f.positive f'.positive)
    (by simp [c,p,mix,b,hA₀,dir,smul_smul,l0.ne'])
    (by simp [c,p,mix,b,hA₁]; simp [dir,smul_smul,l1.ne'])
    (by simp [mix,b]) (by simp [mix,b])
  have endC : c 1=f'.center := by simp [c,p,mix,b,hA₁]; simp [dir,smul_smul,l1.ne']
  let P : MarkedEndPlacement e e' :=
    ⟨H,hH,hH₀,markH,by simpa [p,mix,b,RoundMarkedEnd.filled] using hF 1,
      by simpa [p,mix,b,RoundMarkedEnd.shell,RoundMarkedEnd.filled] using hS 1⟩
  let Q : MarkedEndPlacement f f' :=
    ⟨J,hJ,hJ₀,markJ,by simpa [endC,mix,b,RoundMarkedEnd.filled] using hF' 1,
      by simpa [endC,mix,b,RoundMarkedEnd.shell,RoundMarkedEnd.filled] using hS' 1⟩
  have hg (t : ℝ) : δ+mix e.radius e'.radius t+mix f.radius f'.radius t≤dist (p t) (c t) := by
    rw [dist_comm,dist_eq_norm]
    simp only [c,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (pos _ _ l0 l1 t).le,
      (A t).norm_map,hu _ _ l0,mul_one]
    dsimp only [mix]
    nlinarith [mul_nonneg (sub_nonneg.mpr (b₁ t)) (sub_nonneg.mpr h0),
      mul_nonneg (b₀ t) (sub_nonneg.mpr h1)]
  refine ⟨P,Q,?_,?_⟩
  · intro t
    change Disjoint ((H t).toHomeomorph '' interior e.filled) ((J t).toHomeomorph '' interior f.filled)
    rw [(H t).toHomeomorph.image_interior,(J t).toHomeomorph.image_interior]
    change Disjoint (interior (H t '' e.filled)) (interior (J t '' f.filled))
    rw [hF,hF',interior_closedBall _ (pos _ _ e.positive e'.positive t).ne',
      interior_closedBall _ (pos _ _ f.positive f'.positive t).ne']
    apply (disjoint_ball_ball_iff (pos _ _ e.positive e'.positive t) (pos _ _ f.positive f'.positive t)).mpr
    linarith [hg t]
  · intro t x hx y hy
    change x∈H t '' e.filled at hx
    change y∈J t '' f.filled at hy
    rw [hF] at hx
    rw [hF'] at hy
    have h := dist_triangle (p t) x (c t)
    rw [dist_comm (p t) x] at h
    linarith [hg t,mem_closedBall.mp hx,mem_closedBall.mp hy,dist_triangle x y (c t)]

end ExtendibilityPaper.SectionNine.BridgeFrame
