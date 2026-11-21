import ExtendibilityPaper.Geometry.SmoothDiskInverse
import ExtendibilityPaper.Geometry.RoundAnnulusDifferential
import ExtendibilityPaper.SectionNine.FilledDiskMaterial

/-! Radial collars on the closed side of a literal round boundary. The
material coordinates need not agree with radial distance or direction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.RoundShellStraightening
open Geometry
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- A compact interior hole leaves one uniform radial strip along the entire sphere. -/
theorem exists_shell_disjoint {K : Set (Ambient d)} (hK : IsCompact K)
    {c : Ambient d} {R : ℝ} (hR : 0 < R) (hinside : K ⊆ ball c R) :
    ∃ w : ℝ, 0 < w ∧ w < R ∧ RoundAnnulus.shell d c R w ⊆ closedBall c R \ K := by
  rcases K.eq_empty_or_nonempty with h | h
  · refine ⟨R/2,by positivity,by linarith,?_⟩
    intro x hx
    exact ⟨hx.2, by simp [h]⟩
  · obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn h (continuous_id.dist continuous_const).continuousOn
    have hzR := mem_ball.mp (hinside hz)
    let w := (R - dist z c)/2
    refine ⟨w,by dsimp [w]; linarith,by dsimp [w]; linarith [show 0 ≤ dist z c from dist_nonneg],?_⟩
    intro x hx
    refine ⟨hx.2,?_⟩
    intro hxin
    have hxz : dist x c ≤ dist z c := hmax hxin
    have hl : R - w ≤ dist x c := hx.1
    dsimp [w] at hl
    linarith

/-- Inverse radial coordinates in arbitrary regular Euclidean material
coordinates. Only the *forward* collar map is assumed smooth. Its material
source can itself be a curved compact annulus with boundary. The coordinate
map is smooth right up to the outer face, and has an injective differential
at each point of the entire closed strip. -/
theorem exists_material_radial_collar {S K : Set (Ambient d)}
    (hS : IsCompact S) (huniq : UniqueDiffOn ℝ S)
    (g : Ambient d → Ambient d) (hg : ContDiffOn ℝ ∞ g S) (hi : InjOn g S)
    (hd : ∀ x ∈ S, Function.Injective (fderivWithin ℝ g S x))
    {c : Ambient d} {R : ℝ} (hR : 0 < R) (hK : IsCompact K) (hinside : K ⊆ ball c R)
    (hcover : closedBall c R \ K ⊆ g '' S) :
    ∃ (w : ℝ) (C : RoundAnnulus.Source d → Ambient d), 0 < w ∧ w < R ∧
      ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d) ∞ C ∧
      IsClosedEmbedding C ∧ (∀ p, C p ∈ S) ∧
      (∀ p, Function.Injective (mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d) C p)) ∧
      (∀ p, g (C p) = RoundAnnulus.physicalMap d c R w p) ∧
      g '' range C = RoundAnnulus.shell d c R w := by
  obtain ⟨w,hw,hwR,hstrip⟩ := exists_shell_disjoint hK hR hinside
  let P := RoundAnnulus.physicalMap d c R w
  have hP := RoundAnnulus.contMDiff_physicalMap d c R w
  have hmap (p) : P p ∈ g '' S := hcover (hstrip (by
    rw [← RoundAnnulus.physicalMap_range d c R w hw hwR]
    exact mem_range_self p))
  let C := invFunOn g S ∘ P
  have hC (p) : C p ∈ S := invFunOn_mem (hmap p)
  have hgc (p) : g (C p) = P p := invFunOn_eq (hmap p)
  have hInv := EmbeddedBoundary.contDiffOn_invFunOn hS huniq hg hi (by
    intro x hx
    let D := fderivWithin ℝ g S x
    have hdi : Function.Injective D := hd x hx
    let A : Ambient d ≃L[ℝ] Ambient d :=
      (LinearEquiv.ofBijective D.toLinearMap ⟨hdi, (LinearMap.injective_iff_surjective
        (f := D.toLinearMap)).mp hdi⟩).toContinuousLinearEquiv
    exact ⟨A,(hg.differentiableOn (by simp) x hx).hasFDerivWithinAt⟩)
  have hCs : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d) ∞ C :=
    hInv.contMDiffOn.comp_contMDiff hP hmap
  have hPi := RoundAnnulus.physicalMap_injective d c R w hw hwR
  refine ⟨w,C,hw,hwR,hCs,hCs.continuous.isClosedEmbedding
    (fun x y he => hPi ((hgc x).symm.trans ((congrArg g he).trans (hgc y)))),
    hC,?_,hgc,?_⟩
  · intro p
    have hPder := RoundAnnulus.physicalMap_derivative_injective d c R w hw hwR p
    have hG := (hg.differentiableOn (by simp) (C p) (hC p)).hasFDerivWithinAt.hasMFDerivWithinAt
    have hDu := hG.comp p ((hCs.mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt
      (s := univ)) (fun x _ => hC x)
    have hD := hasMFDerivWithinAt_univ.mp hDu
    have heq : g ∘ C = P := funext hgc
    rw [heq] at hD
    rw [show mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d) P p = _ from hD.mfderiv] at hPder
    exact fun x y he => hPder (congrArg (fderivWithin ℝ g S (C p)) he)
  · rw [← Set.range_comp,show g ∘ C = P from funext hgc]
    exact RoundAnnulus.physicalMap_range d c R w hw hwR

/-- The angular marking of a rounded disk is a genuine smooth sphere
diffeomorphism. The inverse is the restriction of the original disk inverse
to the literal round sphere. In particular the marking can be extended
unchanged in the radial direction on both sides. -/
theorem exists_boundary_diffeomorph (F : SmoothDiskEmbedding d) {c : Ambient d} {R : ℝ}
    (hR : 0 < R) (hround : F.image = closedBall c R) :
    ∃ θ : Diffeomorph (𝓡 (d-1)) (𝓡 (d-1)) (RoundBall.Boundary d) (RoundBall.Boundary d) ∞,
      (∀ n, F.boundaryMap n = c + R • (θ n : Ambient d)) ∧
      (∀ n, (θ.symm n : Ambient d) = F.ambientInverse (c + R • n.val)) := by
  have hb : range F.boundaryMap = sphere c R := by
    rw [F.boundaryMap_range_eq_frontier,hround,frontier_closedBall _ hR.ne']
  have hp (n : RoundBall.Boundary d) : c + R • n.val ∈ sphere c R := by
    simp [norm_smul,Real.norm_of_nonneg hR.le]
  have hnorm (n : RoundBall.Boundary d) : ‖F.boundaryMap n-c‖ = R := by
    have h : F.boundaryMap n ∈ sphere c R := hb ▸ mem_range_self n
    simpa [mem_sphere,dist_eq_norm] using h
  let f (n : RoundBall.Boundary d) : RoundBall.Boundary d :=
    ⟨R⁻¹ • (F.boundaryMap n-c),by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, hnorm,
        inv_mul_cancel₀ hR.ne']⟩
  have hfn (n : RoundBall.Boundary d) : F.boundaryMap n = c + R • (f n : Ambient d) := by
    change F.boundaryMap n = c + R • (R⁻¹ • (F.boundaryMap n-c))
    rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
    abel_nf
  have hi : Injective f := fun x y h => F.boundaryMap_injective
    ((hfn x).trans ((congrArg (fun n : RoundBall.Boundary d => c + R • n.val) h).trans (hfn y).symm))
  have hsur : Surjective f := by
    intro n
    obtain ⟨x,hx⟩ := (hb.symm ▸ hp n : c + R • n.val ∈ range F.boundaryMap)
    refine ⟨x,Subtype.ext ?_⟩
    exact smul_right_injective (Ambient d) hR.ne' (add_left_cancel ((hfn x).symm.trans hx))
  let e := Equiv.ofBijective f ⟨hi,hsur⟩
  have hinv (n : RoundBall.Boundary d) : (e.symm n : Ambient d) = F.ambientInverse (c + R • n.val) := by
    have h : f (e.symm n) = n := e.apply_symm_apply n
    rw [← h,← hfn, SmoothDiskEmbedding.boundaryMap_apply,F.ambientInverse_map]
    rw [h]
    rfl
  have hs : ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ f :=
    by
      have h : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ (fun n => R⁻¹ • (F.boundaryMap n-c)) :=
        (contMDiff_const : ContMDiff (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ (fun _ : RoundBall.Boundary d => R⁻¹)).smul
          (F.boundaryMap.contMDiff.sub contMDiff_const)
      exact h.codRestrict_sphere (fun n => (f n).property)
  have hpS : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ (fun n : RoundBall.Boundary d => c + R • n.val) :=
    contMDiff_const.add ((contMDiff_const : ContMDiff (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞
      (fun _ : RoundBall.Boundary d => R)).smul (RoundBall.contMDiff_boundary_coe d))
  have hpre := F.contDiffOn_ambientInverse.contMDiffOn.comp_contMDiff hpS (fun n => by
    rw [hround]; exact sphere_subset_closedBall (hp n))
  have hiS : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ (fun n => (e.symm n : Ambient d)) := by
    simp only [hinv]
    exact hpre
  exact ⟨{ toEquiv := e, contMDiff_toFun := hs, contMDiff_invFun := hiS.codRestrict_sphere _ },hfn,hinv⟩

/-- A genuine uniform radial collar, pulled back to the actual material disk
and retaining its original outer marking pointwise. The closed strip avoids
any prescribed compact interior hole. -/
theorem exists_marked_radial_collar (F : SmoothDiskEmbedding d) {c : Ambient d} {R : ℝ}
    (hR : 0 < R) (hround : F.image = closedBall c R)
    {K : Set (Ambient d)} (hK : IsCompact K) (hinside : K ⊆ ball c R) :
    ∃ (w : ℝ) (C : RoundAnnulus.Source d → RoundBall.Source d),
      0 < w ∧ w < R ∧ ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ d) ∞ C ∧
      IsClosedEmbedding C ∧ (∀ p, Function.Injective
        (mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ d) C p)) ∧
      (∀ n, C (n,0) = RoundBall.boundaryInclusion d n) ∧
      (∀ p, F.map (C p) = c + ((R-w*p.2.val)/R) • (F.boundaryMap p.1-c)) ∧
      range (F.map ∘ C) = RoundAnnulus.shell d c R w ∧ Disjoint (range (F.map ∘ C)) K := by
  obtain ⟨θ,hθ,_⟩ := exists_boundary_diffeomorph F hR hround
  obtain ⟨w,hw,hwR,hstrip⟩ := exists_shell_disjoint hK hR hinside
  let J := (𝓡 (d-1)).prod (𝓡∂ 1)
  let T := θ.prodCongr (Diffeomorph.refl (𝓡∂ 1) (Icc (0:ℝ) 1) ∞)
  let p := RoundAnnulus.physicalMap d c R w ∘ T
  have hp : ContMDiff J (𝓡 d) ∞ p := (RoundAnnulus.contMDiff_physicalMap d c R w).comp T.contMDiff
  have hrange : range p = RoundAnnulus.shell d c R w := by
    rw [show range p = range (RoundAnnulus.physicalMap d c R w) from T.surjective.range_comp _,
      RoundAnnulus.physicalMap_range d c R w hw hwR]
  have hm : range p ⊆ F.image := by
    rw [hrange,hround]; exact fun z hz => (hstrip hz).1
  let C := BridgeDisk.sourceCoordinates F p hm
  have he : F.map ∘ C = p := funext (BridgeDisk.sourceCoordinates_spec F p hm)
  have hC := BridgeDisk.smooth_sourceCoordinates J F hm hp
  have hPi := (RoundAnnulus.physicalMap_injective d c R w hw hwR).comp T.injective
  have hCi : Injective C := by
    intro x y h
    apply hPi
    exact (BridgeDisk.sourceCoordinates_spec F p hm x).symm.trans
      ((congrArg F.map h).trans (BridgeDisk.sourceCoordinates_spec F p hm y))
  refine ⟨w,C,hw,hwR,hC,hC.continuous.isClosedEmbedding hCi,?_,?_,?_,he ▸ hrange,?_⟩
  · intro x
    apply BridgeDisk.regular_sourceCoordinates J F hm hp x
    rw [show p = RoundAnnulus.physicalMap d c R w ∘ T from rfl,
      mfderiv_comp x ((RoundAnnulus.contMDiff_physicalMap d c R w).mdifferentiableAt (by simp))
        (T.contMDiff.mdifferentiableAt (by simp))]
    exact (RoundAnnulus.physicalMap_derivative_injective d c R w hw hwR _).comp
      ((T.mfderivToContinuousLinearEquiv (by simp) x).injective)
  · intro n
    apply F.injective
    rw [BridgeDisk.sourceCoordinates_spec]
    change c + (R - w * (0 : ℝ)) • (θ n : Ambient d) = F.boundaryMap n
    simp [hθ]
  · intro z
    rw [BridgeDisk.sourceCoordinates_spec,hθ]
    change c + (R-w*z.2.val) • (θ z.1 : Ambient d) = _
    rw [add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hR.ne']
  · rw [he,hrange]
    exact Set.disjoint_left.mpr (fun _ hx => (hstrip hx).2)

end ExtendibilityPaper.SectionNine.RoundShellStraightening

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.RoundShellStraightening.exists_material_radial_collar,
      ``ExtendibilityPaper.SectionNine.RoundShellStraightening.exists_boundary_diffeomorph,
      ``ExtendibilityPaper.SectionNine.RoundShellStraightening.exists_marked_radial_collar] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
