import ExtendibilityPaper.SectionNine.HairpinSeedGeometryArms
import ExtendibilityPaper.Geometry.RoundAnnulusTame

/-! A sheet-localized elongation inside an initially embedded shell. The
moving finger can pass through the stationary opposite wall of its annulus. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Metric Topology Filter
open scoped ContDiff Manifold RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Geometry Hairpin
variable {d : ℕ}

private def bump (d : ℕ) : ContDiffBump (0 : Hairpin.Ambient d) where
  rIn := 1/2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def side (L : ℝ) (x : Hairpin.Ambient d) :=
  x+(bump d (transverse d x)*shift L (x 0)) • axis d

private def hostMotion (L : ℝ) (x : Hairpin.Ambient d) :=
  x+((1-Real.smoothTransition (x 0-4))*bump d (transverse d x)*shift L (x 0)) • axis d

private theorem smooth_motion : ContDiff ℝ ∞ (fun z : ℝ×Hairpin.Ambient d => hostMotion z.1 z.2) := by
  unfold hostMotion transverse plane
  have h := smooth_shift.comp (f:=fun z : ℝ×Hairpin.Ambient d => (z.1,z.2 0)) (by fun_prop)
  have hb : ContDiff ℝ ∞ (bump d) := (bump d).contDiff
  fun_prop

def shellCenter (d : ℕ) : Hairpin.Ambient d := plane d 6 0

private theorem perp_frame (x : Hairpin.Ambient d) (ha : ‖axis d‖=1) :
    (((normalFrame (axis d) ha).symm x).1 : Hairpin.Ambient d)=transverse d x := by
  rw [normalFrame_symm_apply,coe_projectionToHyperplane,horizontalProjection_apply]
  simp [transverse,plane,axis,EuclideanSpace.inner_single_left]

private def sideDiffeomorph (d : ℕ) {L : ℝ} (hL : 0≤L) :
    Hairpin.Ambient d ≃ₘ[ℝ] Hairpin.Ambient d :=
  let e := axis d
  let F := normalFrame e (by simp [e,axis])
  let a (z : normalHyperplane e) := bump d (z : Hairpin.Ambient d)*L/2
  have ha : ContDiff ℝ ∞ a := by
    dsimp [a]; exact (((bump d).contDiff.comp (normalHyperplane e).subtypeL.contDiff).mul contDiff_const).div_const _
  F.symm.toDiffeomorph.trans ((verticalStretchDiffeomorph (b:=1/2) (by norm_num)
    ha ha (fun z => by dsimp [a]; exact div_nonneg (mul_nonneg ((bump d).nonneg (x:=z.val)) hL) (by norm_num))).trans F.toDiffeomorph)

private theorem side_diffeo_eq {L : ℝ} (hL : 0≤L) (x : Hairpin.Ambient d) :
    sideDiffeomorph d hL x=side L x := by
  let F := normalFrame (axis d) (by simp [axis])
  let u := ((F.symm x).1 : Hairpin.Ambient d)
  have hu : u=transverse d x := perp_frame _ _
  have hs : (F.symm x).2=x 0 := by change inner ℝ (axis d) x=_; simp [axis,EuclideanSpace.inner_single_left]
  have he : u+(F.symm x).2 • axis d=x := F.apply_symm_apply x
  rw [hs] at he
  change u+(bump d u*L/2+(F.symm x).2+bump d u*L/2*verticalStretchSign (1/2) (F.symm x).2) • axis d=_
  rw [hs,show bump d u*L/2+x 0+bump d u*L/2*verticalStretchSign (1/2) (x 0)=
    x 0 + bump d u*shift L (x 0) by unfold shift; ring,add_smul,←add_assoc,he,hu]
  rfl

private theorem motion_left (L : ℝ) {x : Hairpin.Ambient d} (hx : x 0≤4) :
    hostMotion L x=side L x := by simp [hostMotion,side,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)]

private theorem motion_right (L : ℝ) {x : Hairpin.Ambient d} (hx : 5≤x 0) :
    hostMotion L x=x := by simp [hostMotion,Real.smoothTransition.one_of_one_le (by linarith : 1≤x 0-4)]

private theorem motion_outside (L : ℝ) {x : Hairpin.Ambient d} (hx : 1≤‖transverse d x‖) :
    hostMotion L x=x := by
  have hu := (bump d).zero_of_le_dist (x:=transverse d x) (by simpa [bump] using hx)
  simp [hostMotion,hu]

private theorem dist_c_sq (x : Hairpin.Ambient d) :
    dist x (shellCenter d)^2=(x 0-6)^2+‖transverse d x‖^2 := by
  rw [dist_eq_norm]; exact norm_sub_axis_sq _ _ _

/-- Each source point has a local ambient diffeomorphism, including points
where the cutoff that protects the opposite wall has nonzero derivative. -/
private theorem local_motion {L : ℝ} (hL : 0≤L) (x : Hairpin.Ambient d) (hx : 4≤dist x (shellCenter d)) :
    ∃ e : Hairpin.Ambient d ≃ₘ[ℝ] Hairpin.Ambient d, hostMotion L =ᶠ[𝓝 x] e := by
  have hc : Continuous (fun y : Hairpin.Ambient d => y 0) := by fun_prop
  by_cases hl : x 0<4
  · refine ⟨sideDiffeomorph d hL,?_⟩
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hl] with y hy
    exact (motion_left L hy.le).trans (side_diffeo_eq hL y).symm
  by_cases hr : 5<x 0
  · refine ⟨Diffeomorph.refl _ _ ∞,?_⟩
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hr] with y hy
    exact motion_right L hy.le
  have ht : 1<‖transverse d x‖ := by
    by_contra! hh
    have hxx : (x 0-6)^2≤4 := by nlinarith [mul_nonneg (show 0≤x 0-4 by linarith) (show 0≤8-x 0 by linarith)]
    nlinarith [dist_c_sq x,sq_le_sq₀ (norm_nonneg _) (by norm_num) |>.mpr hh,
      sq_le_sq₀ (by norm_num : (0:ℝ)≤4) dist_nonneg |>.mpr hx]
  refine ⟨Diffeomorph.refl _ _ ∞,?_⟩
  have hperp : Continuous (fun y : Hairpin.Ambient d => ‖transverse d y‖) := by unfold transverse plane; fun_prop
  filter_upwards [(isOpen_lt continuous_const hperp).mem_nhds ht] with y hy
  exact motion_outside L hy.le

/-- The entire protected ring is stationary. -/
private theorem fixed_ring (L : ℝ) (x : Hairpin.Ambient d) (hx : 13/2≤dist x (shellCenter d)) :
    hostMotion L x=x := by
  by_cases h₀ : x 0≤ -1/4
  · simp [hostMotion,shift_neg h₀]
  by_cases h₁ : 5≤x 0
  · exact motion_right _ h₁
  apply motion_outside
  by_contra! h
  have hx' : (x 0-6)^2≤(25/4:ℝ)^2 := by nlinarith [mul_nonneg (show 0≤x 0+1/4 by linarith) (show 0≤49/4-x 0 by linarith)]
  nlinarith [dist_c_sq x,sq_le_sq₀ (norm_nonneg _) (by norm_num) |>.mpr h.le,
    sq_le_sq₀ (by norm_num : (0:ℝ)≤13/2) dist_nonneg |>.mpr hx]

def initialShell (d : ℕ) := RoundAnnulus.immersion (d+2) (shellCenter d) 9 5 (by norm_num) (by norm_num)

theorem base_mem (x : RoundAnnulus.Source (d+2)) :
    (initialShell d).map x∈RoundAnnulus.shell (d+2) (shellCenter d) 9 5 :=
  RoundAnnulus.physicalMap_range (d+2) (shellCenter d) 9 5 (by norm_num) (by norm_num) ▸ mem_range_self x

def host (d : ℕ) {L : ℝ} (hL : 0≤L) :
    ImmersedRegion (d+2) (RoundAnnulus.Source (d+2)) (RoundAnnulus.Boundary (d+2)) where
  boundary := RoundAnnulus.boundary _
  map := ⟨hostMotion L ∘ (initialShell d).map,
    (smooth_motion.comp (f:=fun x : Hairpin.Ambient d => (L,x))
      (contDiff_const.prodMk contDiff_id)).contMDiff.comp (initialShell d).map.contMDiff⟩
  differential_injective := by
    intro x
    obtain ⟨e,he⟩ := local_motion hL ((initialShell d).map x) (by have h := (base_mem x).1; norm_num at h; exact h)
    have hg := he.comp_tendsto ((initialShell d).map.contMDiff.continuous.tendsto x)
    change Function.Injective (mfderiv _ _ (hostMotion L ∘ (initialShell d).map) x)
    rw [hg.mfderiv_eq,mfderiv_comp x (e.contMDiff.mdifferentiableAt (by simp)) ((initialShell d).map.contMDiff.mdifferentiableAt (by simp))]
    exact (e.mfderivToContinuousLinearEquiv (by simp) _).injective.comp ((initialShell d).differential_injective x)


/-- The full initial host is physically embedded. -/
theorem host_zero (x : RoundAnnulus.Source (d+2)) :
    (host d (by norm_num : (0:ℝ)≤0)).map x=(initialShell d).map x := by
  change hostMotion 0 _=_
  simp [hostMotion,shift]

theorem initial_host_injective : Function.Injective (host d (by norm_num : (0:ℝ)≤0)).map := by
  intro x y h
  rw [host_zero,host_zero] at h
  exact RoundAnnulus.physicalMap_injective (d+2) (shellCenter d) 9 5 (by norm_num) (by norm_num) h

/-- The stationary material ring shares its entire outer face with the host. -/
def ring (d : ℕ) := RoundAnnulus.immersion (d+2) (shellCenter d) 9 (5/2) (by norm_num) (by norm_num)

private def shellHomeo (d : ℕ) := RoundAnnulus.physicalHomeomorph (d+2) (shellCenter d) 9 5 (by norm_num) (by norm_num)

private theorem inverse_shell (z : RoundAnnulus.shell (d+2) (shellCenter d) 9 5) :
    (initialShell d).map ((shellHomeo d).symm z)=z.val :=
  congrArg Subtype.val ((shellHomeo d).apply_symm_apply z)

theorem ring_bound (x : RoundAnnulus.Source (d+2)) :
    13/2 ≤ dist ((ring d).map x) (shellCenter d) ∧ dist ((ring d).map x) (shellCenter d) ≤ 9 := by
  have h : (ring d).map x∈RoundAnnulus.shell _ (shellCenter d) 9 (5/2) :=
    RoundAnnulus.physicalMap_range (d+2) (shellCenter d) 9 (5/2) (by norm_num) (by norm_num) ▸ mem_range_self x
  exact ⟨by linarith [h.1],h.2⟩

def ringOccurrence (d : ℕ) : C(RoundAnnulus.Source (d+2),RoundAnnulus.Source (d+2)) :=
  (⟨(shellHomeo d).symm,(shellHomeo d).symm.continuous⟩ : C(_,RoundAnnulus.Source (d+2))).comp
    ⟨fun x => ⟨(ring d).map x,by have h := ring_bound x; exact ⟨by linarith [h.1],h.2⟩⟩,
      (ring d).map.contMDiff.continuous.subtype_mk _⟩

theorem host_ring {L : ℝ} (hL : 0≤L) (x : RoundAnnulus.Source (d+2)) :
    (host d hL).map (ringOccurrence d x)=(ring d).map x := by
  change hostMotion L ((initialShell d).map ((shellHomeo d).symm _))=_
  rw [inverse_shell]
  exact fixed_ring L _ (ring_bound x).1

private theorem short_bounds (x : RoundBall.Source (d+2)) :
    |(short d).map x 0|≤1 ∧ ‖transverse d ((short d).map x)‖≤1/2 :=
  Retraction.materialCap_enclosed (a:=1/2) (by norm_num) (by norm_num)
    (R:=fun _ => (1/2:ℝ)) contDiff_const (fun _ => by norm_num) (mem_range_self x)

private theorem short_in_shell (x : RoundBall.Source (d+2)) :
    (short d).map x∈RoundAnnulus.shell (d+2) (shellCenter d) 9 5 := by
  let y := (short d).map x
  have hs := short_bounds x
  have ha : |y 0|≤1 := hs.1
  have ht : ‖transverse d y‖≤1/2 := hs.2
  have eq := dist_c_sq y
  have hl : 25≤(y 0-6)^2 := by nlinarith [mul_nonneg (show 0≤1-y 0 by linarith [(abs_le.mp ha).2]) (show 0≤11-y 0 by linarith [(abs_le.mp ha).2])]
  have hu : (y 0-6)^2≤49 := by nlinarith [mul_nonneg (show 0≤1+y 0 by linarith [(abs_le.mp ha).1]) (show 0≤13-y 0 by linarith [(abs_le.mp ha).2])]
  change 9-5≤dist y (shellCenter d) ∧ dist y (shellCenter d)≤9
  constructor <;> nlinarith [sq_nonneg ‖transverse d y‖,sq_le_sq₀ (norm_nonneg _) (by norm_num) |>.mpr ht,dist_nonneg (x:=y) (y:=shellCenter d)]

/-- The small capped disk is a material subregion of the initial shell. -/
def armOccurrence (d : ℕ) : C(RoundBall.Source (d+2),RoundAnnulus.Source (d+2)) :=
  (⟨(shellHomeo d).symm,(shellHomeo d).symm.continuous⟩ : C(_,RoundAnnulus.Source (d+2))).comp
    ⟨fun x => ⟨(short d).map x,short_in_shell x⟩,(short d).map.contMDiff.continuous.subtype_mk _⟩

/-- At every extension length, the very same material occurrence carries the
entire smoothly capped finger. -/
theorem host_arm {L : ℝ} (hL : 0≤L) (x : RoundBall.Source (d+2)) :
    (host d hL).map (armOccurrence d x)=(finger d hL).map x := by
  change hostMotion L ((initialShell d).map ((shellHomeo d).symm _))=_
  rw [inverse_shell]
  let y := (short d).map x
  have hb := short_bounds x
  have hx : y 0≤4 := by linarith [(abs_le.mp hb.1).2]
  have ht : bump d (transverse d y)=1 := (bump d).one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right]; exact hb.2)
  change hostMotion L y=_
  rw [motion_left L hx,side,ht,one_mul,finger_map]

theorem smooth_host {L : ℝ → ℝ} (hs : ContDiff ℝ ∞ L) (hL : ∀ t,0≤L t) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ (d+2))) (𝓡 (d+2)) ∞
      (fun z : ℝ×RoundAnnulus.Source (d+2) => (host d (hL z.1)).map z.2) :=
  smooth_motion.contMDiff.comp ((hs.contMDiff.comp contMDiff_fst).prodMk_space
    ((initialShell d).map.contMDiff.comp contMDiff_snd))

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.initial_host_injective,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.host_ring,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.host_arm,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.smooth_host] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
