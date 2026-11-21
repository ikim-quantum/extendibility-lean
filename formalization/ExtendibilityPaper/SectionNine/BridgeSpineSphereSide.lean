import ExtendibilityPaper.SectionNine.BridgeSpineFaceOrientation
import ExtendibilityPaper.Geometry.RegularLevelNormalSides

/-! Test the orientation of two physical traces at the boundary of a
round hole using their values on the sphere and the outgoing radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
abbrev unitExterior (d : ℕ) := {z : Ambient d | 1≤‖z‖}

private theorem tangent_agreement {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : RoundBall.Boundary d) {F G : Ambient d → Y} {A B : Ambient d →L[ℝ] Y}
    (df : HasFDerivWithinAt F A (unitExterior d) n.val) (dg : HasFDerivWithinAt G B (unitExterior d) n.val)
    (agree : ∀ m : RoundBall.Boundary d, F m=G m) {h : Ambient d} (th : ⟪n.val,h⟫=0) :
    A h=B h := by
  let c (m : RoundBall.Boundary d) : Ambient d := m.val
  let T := mfderiv (𝓡 (d-1)) (𝓡 d) c n
  obtain ⟨w,hw⟩ : h ∈ (mvfderiv (𝓡 (d-1)) c n).range := by
    rw [show (mvfderiv (𝓡 (d-1)) c n).range=(ℝ ∙ n.val)ᗮ from range_mvfderiv_subtypeVal (n:=d-1) n]
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr; rwa [real_inner_comm]
  have act {U : Ambient d → Y} {P : Ambient d →L[ℝ] Y} (dU : HasFDerivWithinAt U P (unitExterior d) n.val) :
      HasMFDerivAt (𝓡 (d-1)) 𝓘(ℝ,Y) (U ∘ c) n (P.comp T) := by
    rw [←hasMFDerivWithinAt_univ]
    exact dU.hasMFDerivWithinAt.comp n ((RoundBall.contMDiff_boundary_coe d).mdifferentiableAt (by simp) (x:=n)).hasMFDerivAt.hasMFDerivWithinAt
      (fun m _ => (mem_sphere_zero_iff_norm.mp m.property).ge)
  have a := (act df).mfderiv
  have b := (act dg).mfderiv
  rw [show F ∘ c=G ∘ c from funext agree] at a
  have eq := DFunLike.congr_fun (a.symm.trans b) w
  change T w=h at hw
  change A (T w)=B (T w) at eq
  rwa [hw] at eq

private theorem normal_nonpos (n : RoundBall.Boundary d) {U : Ambient d → ℝ} {P : Ambient d →L[ℝ] ℝ}
    (deriv : HasFDerivWithinAt U P (unitExterior d) n.val)
    (side : ∀ᶠ t in 𝓝[>] (0:ℝ), U ((1+t) • n.val) ≤ U n.val) : P n.val≤0 := by
  let ray (t : ℝ) := (1+t) • n.val
  have rayD : HasDerivAt ray n.val 0 := by
    simpa [ray] using (((hasDerivAt_id (0:ℝ)).const_add (1:ℝ)).smul_const n.val)
  have start : ray 0=n.val := by simp [ray]
  have into : MapsTo ray (Ici 0) (unitExterior d) := by
    intro t ht; change 1≤‖(1+t) • n.val‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [show 0≤t from ht]),
      mem_sphere_zero_iff_norm.mp n.property,mul_one]; linarith [show 0≤t from ht]
  have dr := (start.symm ▸ deriv : HasFDerivWithinAt U P (unitExterior d) (ray 0)).comp_hasDerivWithinAt 0
    rayD.hasDerivWithinAt into
  have lim := hasDerivWithinAt_iff_tendsto_slope.mp dr
  have dom : Ici (0:ℝ) \ {0}=Ioi 0 := by ext t; simp [lt_iff_le_and_ne,ne_comm]
  rw [dom] at lim
  apply le_of_tendsto lim
  filter_upwards [side,(self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t)] with t ht pos
  simpa [slope_def_field,ray,div_eq_mul_inv] using
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (inv_nonneg.mpr pos.le))

/-- A shared boundary trace on a regular level and both outward radial
germs entering its sublevel imply the differential orientation test. -/
theorem face_match_of_sphere_and_side (n : RoundBall.Boundary d) {F G : Ambient d → Ambient d}
    {r : ℝ} (hr : 0<r) (A B : Ambient d ≃L[ℝ] Ambient d) (L : Ambient d →L[ℝ] Ambient d) (onto : Surjective L)
    (df : HasFDerivWithinAt F (r • A.toContinuousLinearMap) (unitExterior d) n.val)
    (dg : HasFDerivWithinAt G (r • B.toContinuousLinearMap.comp L) (unitExterior d) n.val)
    (agree : ∀ m : RoundBall.Boundary d, F m=G m) (H : Ambient d → ℝ) (m : Ambient d →L[ℝ] ℝ)
    (dH : HasFDerivAt H m (F n)) (regular : m≠0) (level : ∀ k : RoundBall.Boundary d, H (F k)=0)
    (left : ∀ᶠ t in 𝓝[>] (0:ℝ), H (F ((1+t) • n.val))≤0)
    (right : ∀ᶠ t in 𝓝[>] (0:ℝ), H (G ((1+t) • n.val))≤0) : CoorientedFaceMatch A B L := by
  let s := innerSL ℝ n.val
  have unit : s n.val=1 := by
    change ⟪n.val,n.val⟫=1; rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp n.property]; norm_num
  have d1 := dH.comp_hasFDerivWithinAt n.val df
  have d2 := (agree n ▸ dH : HasFDerivAt H m (G n)).comp_hasFDerivWithinAt n.val dg
  have tan (h) (hh : s h=0) : A h=B (L h) ∧ m (A h)=0 := by
    have eq : r • A h=r • B (L h) := tangent_agreement n df dg agree hh
    have zero : m (r • A h)=0 := tangent_agreement n d1 (hasFDerivWithinAt_const (0:ℝ) n.val (unitExterior d)) level hh
    refine ⟨?_,?_⟩
    · simpa only [smul_smul,inv_mul_cancel₀ hr.ne',one_smul] using congrArg (r⁻¹ • ·) eq
    · simpa [map_smul,smul_eq_mul,hr.ne'] using zero
  have signA := normal_nonpos n d1 (by simpa only [comp_apply,level n] using left)
  have signB := normal_nonpos n d2 (by simpa only [comp_apply,←agree n,level n] using right)
  change m (r • A n.val)≤0 at signA
  change m (r • B (L n.val))≤0 at signB
  rw [map_smul,smul_eq_mul] at signA signB
  have signA' : m (A n.val)≤0 := le_of_not_gt (fun h => (not_lt_of_ge signA) (mul_pos hr h))
  have signB' : m (B (L n.val))≤0 := le_of_not_gt (fun h => (not_lt_of_ge signB) (mul_pos hr h))
  have nonzero (P : Ambient d →L[ℝ] Ambient d) (sur : Surjective P)
      (zero : ∀ h, s h=0 → m (P h)=0) : m (P n.val)≠0 := by
    intro bad
    apply regular
    apply ContinuousLinearMap.ext; intro z
    obtain ⟨h,rfl⟩ := sur z
    have e := zero (h-s h • n.val) (by simp [unit])
    simpa [map_sub,map_smul,bad] using e
  exact ⟨s,m,n.val,unit,tan,mul_pos_of_neg_of_neg
    (lt_of_le_of_ne signA' (nonzero A.toContinuousLinearMap A.surjective (fun h hh => (tan h hh).2)))
    (lt_of_le_of_ne signB' (nonzero (B.toContinuousLinearMap.comp L) (B.surjective.comp onto) (fun h hh => (tan h hh).1 ▸ (tan h hh).2)))⟩

end ExtendibilityPaper.SectionNine.BridgeSpine
