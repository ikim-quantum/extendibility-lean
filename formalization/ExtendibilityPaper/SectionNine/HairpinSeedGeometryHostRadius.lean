import ExtendibilityPaper.SectionNine.HairpinSeedGeometryInsertion
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryCollarGuard
import ExtendibilityPaper.Geometry.OutwardNormalFamilyLift

/-! One positive normal-collar and curvature radius is chosen once on the
finite shoulder and works after inserting any length of straight cylinder. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Topology Filter
open scoped ContDiff Manifold RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Hairpin TameParameterSpace
variable {d : ℕ} {L R : ℝ}

private def coordinate (d : ℕ) (x : RoundAnnulus.Source (d+2)) := (initialShell d).map x 0
private theorem coordCont : Continuous (coordinate d) :=
  (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (d+2))).continuous.comp (initialShell d).map.contMDiff.continuous
private theorem boundCont : Continuous (fun n => (initialShell d).boundaryMap n 0) :=
  (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (d+2))).continuous.comp (initialShell d).boundaryMap.contMDiff.continuous

private theorem derivative_left (hL : 0≤L) (n : RoundAnnulus.Boundary (d+2))
    (h : (initialShell d).boundaryMap n 0<5) (v : TangentSpace (𝓡 ((d+2)-1)) n) :
    (inserted d hL).boundaryDerivative n v =
      fderiv ℝ (stretch d hL) ((template d).boundaryMap n) ((template d).boundaryDerivative n v) := by
  have he : (inserted d hL).boundaryMap =ᶠ[𝓝 n] ((template d).postcompose (stretch d hL)).boundaryMap :=
    (boundCont.continuousAt.eventually_lt_const h).mono fun q hq => inserted_left hL _ hq
  change mfderiv _ _ _ _ v=_
  rw [he.mfderiv_eq]
  exact stretched_tangent (template d) hL n v

private theorem derivative_right (hL : 0≤L) (n : RoundAnnulus.Boundary (d+2))
    (h : 4<(initialShell d).boundaryMap n 0) (v : TangentSpace (𝓡 ((d+2)-1)) n) :
    (inserted d hL).boundaryDerivative n v=(template d).boundaryDerivative n v := by
  have he : (inserted d hL).boundaryMap =ᶠ[𝓝 n] (template d).boundaryMap :=
    (boundCont.continuousAt.eventually_const_lt h).mono fun q hq => inserted_right hL _ hq
  change mfderiv _ _ _ _ v=_
  rw [he.mfderiv_eq]; rfl

/-- The moving annulus uses the same smooth unit normal field at all
lengths. Only its physical base point moves. -/
def insertedNormal (ν : (template d).UnitNormal) (hL : 0≤L) : (inserted d hL).UnitNormal where
  map := ν.map
  norm_one := ν.norm_one
  orthogonal n v := by
    by_cases h : (initialShell d).boundaryMap n 0<5
    · rw [derivative_left hL n h,stretch_derivative,inner_add_left,ν.orthogonal,zero_add,real_inner_smul_left]
      by_cases h' : |(template d).boundaryMap n 0|<1/2
      · simp [axis,EuclideanSpace.inner_single_left,template_normal ν n h (by linarith : |(template d).boundaryMap n 0|<1)]
      · rw [shift_deriv (le_of_not_gt h')]; simp
    · rw [derivative_right hL n (by linarith)]; exact ν.orthogonal n v

theorem inserted_curvature (ν : (template d).UnitNormal) (hL : 0≤L) (hR : (template d).CurvatureBound ν R) :
    (inserted d hL).CurvatureBound (insertedNormal ν hL) R := by
  intro n v
  by_cases h : (initialShell d).boundaryMap n 0<5
  · rw [derivative_left hL n h]
    exact (hR n v).trans (stretch_nondecreasing_norm hL _ _)
  · rw [derivative_right hL n (by linarith)]; exact hR n v

private theorem normal_segment (ν : (template d).UnitNormal) (n : RoundAnnulus.Boundary (d+2))
    (hu : (initialShell d).boundaryMap n 0<5) (t : ℝ) (ht : 0≤t) (hr : t≤1/4) :
    HairpinSeedGeometry.shift L (((template d).boundaryMap n-t • ν.map n) 0)=
      HairpinSeedGeometry.shift L ((template d).boundaryMap n 0) := by
  let q := (template d).boundaryMap n
  have hnorm : |ν.map n 0|≤1 := by simpa [Real.norm_eq_abs,ν.norm_one] using PiLp.norm_apply_le (ν.map n) 0
  change HairpinSeedGeometry.shift L (q 0-t*(ν.map n 0))=HairpinSeedGeometry.shift L (q 0)
  by_cases h : |q 0|<1/2
  · simp [template_normal ν n hu (lt_trans h (by norm_num))]
  · rcases le_or_gt (q 0) 0 with h₁|h₁
    · rw [abs_of_nonpos h₁] at h
      rw [shift_neg (by nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hnorm).1 ht]),shift_neg (by linarith)]
    · rw [abs_of_pos h₁] at h
      rw [shift_pos (by nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hnorm).2 ht]),shift_pos (by linarith)]

private def insertedCollar (ν : (template d).UnitNormal) (u : (template d).InnerNormalCollar ν R)
    (hL : 0≤L) (hR : R≤1/4)
    (hguard : ∀ p∈u.chart.source, |coordinate d (u.chart p)-(initialShell d).boundaryMap p.1 0|<1/4) :
    (inserted d hL).InnerNormalCollar (insertedNormal ν hL) R where
  chart := u.chart
  source_eq := u.source_eq
  smooth := u.smooth
  smooth_symm := u.smooth_symm
  boundary_eq := u.boundary_eq
  normal_formula p hp := by
    obtain ⟨ha,hb⟩ := abs_lt.mp (hguard p hp)
    have hdep := hp
    rw [u.source_eq] at hdep
    change ImmersedRegion.collarParameter p<R at hdep
    by_cases h : (initialShell d).boundaryMap p.1 0 ≤ 9/2
    · have hq : coordinate d (u.chart p)<5 := by linarith
      have hn : (initialShell d).boundaryMap p.1 0<5 := by linarith
      rw [inserted_left hL _ hq,u.normal_formula p hp,stretch_apply,
        normal_segment ν p.1 hn _ (ImmersedRegion.collarParameter_nonneg p) (hdep.le.trans hR)]
      rw [show (inserted d hL).boundaryMap p.1=stretch d hL ((template d).boundaryMap p.1) from inserted_left hL _ hn,stretch_apply]
      change _=_ - _ • ν.map p.1
      abel
    · have hq : 4<coordinate d (u.chart p) := by linarith
      have hn : 4<(initialShell d).boundaryMap p.1 0 := by linarith
      rw [inserted_right hL _ hq,show (inserted d hL).boundaryMap p.1=(template d).boundaryMap p.1 from inserted_right hL _ hn]
      exact u.normal_formula p hp

/-- Common positive curvature and inward-collar radius for all unbounded
insertion lengths on the actual immersed annulus. All reference data are
constructed from its fixed finite embedded shoulder. -/
theorem exists_host_radius (d : ℕ) :
    ∃ R : ℝ, 0<R ∧ ∃ ν : (template d).UnitNormal, ∀ L (hL : 0≤L),
      (inserted d hL).CurvatureBound (insertedNormal ν hL) R ∧
        Nonempty ((inserted d hL).InnerNormalCollar (insertedNormal ν hL) R) := by
  let b := RoundAnnulus.collar (d+2) (shellCenter d) 9 5 1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e,he,ν,hc,⟨u⟩⟩ := b.exists_isTame_of_compact_source zero_lt_one (template d) rfl
  obtain ⟨δ,hδ,hδε,hguard⟩ := uniform_collar_coordinate u he (coordinate d) coordCont (show 0<(1/4:ℝ) by norm_num)
  let R := min δ (1/4:ℝ)
  have hR : 0<R := lt_min hδ (by norm_num)
  have hRe : R≤e := (min_le_left _ _).trans hδε
  refine ⟨R,hR,ν,fun L hL => ⟨inserted_curvature ν hL (hc.mono hRe),⟨insertedCollar ν (u.restrictScale hRe) hL (min_le_right _ _) ?_⟩⟩⟩
  intro p hp
  rw [(u.restrictScale hRe).source_eq] at hp
  exact hguard p (lt_of_lt_of_le hp (min_le_left _ _))

/-- One common positive native tame scale precedes every finite parameter
interval and every terminal length. The deformation starts at the fixed
embedded template. -/
theorem exists_common_host_track (d : ℕ) :
    ∃ R : ℝ, 0<R ∧ ∀ ell (he : 0≤ell),
      ∃ p : unitInterval → Point (RoundAnnulus.boundary (d+2)) R,
        Continuous p ∧ ∀ t, (p t).f=inserted d (mul_nonneg he (Real.smoothTransition.nonneg t.val)) := by
  obtain ⟨R,hR,ν,hn⟩ := exists_host_radius d
  refine ⟨R,hR,?_⟩
  intro ell he
  let h (t : ℝ) := mul_nonneg he (Real.smoothTransition.nonneg t)
  let p (t : ℝ) : Point (RoundAnnulus.boundary (d+2)) R :=
    ⟨inserted d (h t),rfl,insertedNormal ν (h t),hR,(hn _ (h t)).1,(hn _ (h t)).2⟩
  have hp : Continuous p := by
    apply Point.continuous_of_jointly_smooth_immersion (IP:=𝓘(ℝ,ℝ))
    have hs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t : ℝ => ell*Real.smoothTransition t) :=
      contMDiff_const.mul Real.smoothTransition.contDiff.contMDiff
    have hh : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ (d+2))) (𝓘(ℝ,ℝ).prod (𝓡∂ (d+2))) ∞
        (fun z : ℝ×RoundAnnulus.Source (d+2) => (ell*Real.smoothTransition z.1,z.2)) :=
      (hs.comp contMDiff_fst).prodMk contMDiff_snd
    exact (smooth_insert_map d).comp hh
  exact ⟨fun t => p t.val,hp.comp continuous_subtype_val,fun _ => rfl⟩

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.inserted_curvature,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.exists_host_radius,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.exists_common_host_track] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
