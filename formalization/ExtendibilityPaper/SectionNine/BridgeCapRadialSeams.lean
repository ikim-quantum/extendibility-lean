import ExtendibilityPaper.SectionNine.BridgeCapRoundingComparison
import ExtendibilityPaper.SectionNine.BridgeCapPhysicalRounding

/-! Lift a comparison of seam profiles to the physical space of the
bridge. The angular parameter runs over the whole rim simultaneously. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × E
local notation "Z" => P × ℝ

def rayDirection (x : E) : E := ‖x‖⁻¹ • x

private theorem unit_direction {x : E} (hx : x ≠ 0) : ‖rayDirection x‖=1 := by
  simp [rayDirection,norm_smul,(norm_ne_zero_iff.mpr hx)]

private theorem recover_direction (x : E) : ‖x‖ • rayDirection x = x := by
  by_cases zero : x=0
  · simp [zero,rayDirection]
  rw [rayDirection,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr zero),one_smul]

private theorem direction_scale {v : E} (hv : ‖v‖=1) {a : ℝ} (ha : 0 < a) :
    rayDirection (a • v) = v := by
  rw [rayDirection,norm_smul,Real.norm_of_nonneg ha.le,hv,mul_one,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]

private def radialMap (D : Z → Z) (p : P) : P :=
  (p.1,(D ((p.1,rayDirection p.2),‖p.2‖)).2 • rayDirection p.2)

private theorem radial_fixed {D : Z → Z} {p : P}
    (h : D ((p.1,rayDirection p.2),‖p.2‖)=((p.1,rayDirection p.2),‖p.2‖)) :
    radialMap D p=p := by
  simp only [radialMap,h,recover_direction]

private theorem radial_smooth {D : Z → Z} (sm : ContDiff ℝ ∞ D) {c : ℝ} (hc : 0<c)
    (core : ∀ b r, r≤c → D (b,r)=(b,r)) : ContDiff ℝ ∞ (radialMap D) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases zero : p.2=0
  · apply contDiffAt_id.congr_of_eventuallyEq
    have nb := (isOpen_lt continuous_snd.norm continuous_const).mem_nhds
      (show ‖p.2‖<c by simpa only [zero,norm_zero] using hc)
    filter_upwards [nb] with q hq
    exact radial_fixed (core _ _ hq.le)
  · have norm : ContDiffAt ℝ ∞ (fun q : P => ‖q.2‖) p :=
      (contDiffAt_norm ℝ zero).comp p contDiffAt_snd
    have dir : ContDiffAt ℝ ∞ (fun q : P => rayDirection q.2) p :=
      (norm.inv (norm_ne_zero_iff.mpr zero)).smul contDiffAt_snd
    exact contDiffAt_fst.prodMk (((sm.contDiffAt.comp p
      ((contDiffAt_fst.prodMk dir).prodMk norm)).snd).smul dir)

private theorem radial_inverse (D : Z ≃ₘ[ℝ] Z) (base : ∀ b r, (D (b,r)).1=b)
    (axis : ∀ b r, r ≤ 0 → D (b,r)=(b,r)) (p : P) :
    radialMap D.symm (radialMap D p)=p := by
  rcases p with ⟨t,x⟩
  by_cases z : x=0
  · simp [z,radialMap,rayDirection]
  let v := rayDirection x
  let b := (t,v)
  let a := (D (b,‖x‖)).2
  have out : D (b,‖x‖)=(b,a) := Prod.ext (base _ _) rfl
  have pos : 0<a := by
    by_contra! no
    have equal := D.injective (out.trans (axis b a no).symm)
    have en : ‖x‖=a := congrArg Prod.snd equal
    linarith [norm_pos_iff.mpr z]
  have unit : ‖v‖=1 := unit_direction z
  have inv : D.symm (b,a)=(b,‖x‖) := by rw [←out,D.symm_apply_apply]
  change (t,(D.symm ((t,rayDirection (a • v)),‖a • v‖)).2 • rayDirection (a • v))=(t,x)
  rw [direction_scale unit pos,norm_smul,Real.norm_of_nonneg pos.le,unit,mul_one]
  change (t,(D.symm (b,a)).2 • v)=(t,x)
  rw [inv]; exact Prod.ext rfl (recover_direction x)

private def radialDiffeomorph (D : Z ≃ₘ[ℝ] Z) (base : ∀ b r, (D (b,r)).1=b)
    {c : ℝ} (hc : 0<c) (core : ∀ b r, r≤c → D (b,r)=(b,r)) : P ≃ₘ[ℝ] P := by
  have coreInv (b : P) (r : ℝ) (hr : r≤c) : D.symm (b,r)=(b,r) := by
    calc
      D.symm (b,r) = D.symm (D (b,r)) := congrArg D.symm (core b r hr).symm
      _ = _ := D.symm_apply_apply _
  have baseInv (b : P) (r : ℝ) : (D.symm (b,r)).1=b := by
    have h := base (D.symm (b,r)).1 (D.symm (b,r)).2
    simpa only [Prod.mk.eta,D.apply_symm_apply] using h.symm
  exact { toFun := radialMap D, invFun := radialMap D.symm,
          left_inv := radial_inverse D base (fun b r hr => core b r (hr.trans hc.le)),
          right_inv := radial_inverse D.symm baseInv (fun b r hr => coreInv b r (hr.trans hc.le)),
          contMDiff_toFun := (radial_smooth D.contDiff hc core).contMDiff,
          contMDiff_invFun := (radial_smooth D.symm.contDiff hc coreInv).contMDiff }

/-- Two positive radial profiles on the seam bands can depend smoothly on
direction as well as height. Their comparison is one ambient diffeomorphism,
including at the axis. All axial slices on which the two profiles agree
pointwise are fixed, as are points away from the swept radii. -/
theorem compare_radial_seams (f g : P → ℝ) (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    {c M : ℝ} (hc : 0<c) (lower : ∀ b, c ≤ min (f b) (g b)) (bounded : ∀ b, |g b-f b|≤M)
    {w : ℝ} (hw : 0<w) (small : w<c) :
    ∃ H : P ≃ₘ[ℝ] P, (∀ p, (H p).1=p.1) ∧
      (∀ t x, (‖(H (t,x)).2‖ ≤ g (t,rayDirection x) ↔ ‖x‖ ≤ f (t,rayDirection x))) ∧
      (∀ t x, rayDirection (H (t,x)).2=rayDirection x) ∧
      ∀ t x, let b := (t,rayDirection x)
        (f b=g b ∨ ‖x‖ ≤ min (f b) (g b)-w ∨ max (f b) (g b)+w ≤ ‖x‖) → H (t,x)=(t,x) := by
  obtain ⟨D,base,_,side,fix⟩ := compare_seam_graphs f g sf sg M bounded hw
  have core (b : P) (r : ℝ) (hr : r≤c-w) : D (b,r)=(b,r) :=
    fix b r (Or.inr (Or.inl (hr.trans (sub_le_sub_right (lower b) w))))
  let H := radialDiffeomorph D base (sub_pos.mpr small) core
  have positive (b : P) {r : ℝ} (hr : 0<r) : 0<(D (b,r)).2 := by
    by_contra! h
    have fixed := core b _ (h.trans (sub_nonneg.mpr small.le))
    have eq := D.injective ((show D (b,r)=(b,(D (b,r)).2) from Prod.ext (base _ _) rfl).trans fixed.symm)
    exact hr.not_ge ((show r=(D (b,r)).2 from congrArg Prod.snd eq) ▸ h)
  refine ⟨H,fun _ => rfl,?_,?_,?_⟩
  · intro t x
    let b := (t,rayDirection x)
    change ‖(D (b,‖x‖)).2 • rayDirection x‖ ≤ g b ↔ _
    by_cases z : x=0
    · subst x
      change ‖_ • rayDirection (0:E)‖ ≤ g b ↔ ‖(0:E)‖ ≤ f b
      simp only [rayDirection,smul_zero,norm_zero]
      exact iff_of_true (hc.le.trans ((lower b).trans (min_le_right _ _)))
        (hc.le.trans ((lower b).trans (min_le_left _ _)))
    rw [norm_smul,Real.norm_of_nonneg (positive b (norm_pos_iff.mpr z)).le,unit_direction z,mul_one]
    exact (side b _).1
  · intro t x
    by_cases z : x=0
    · subst x
      change rayDirection ((D ((t,rayDirection (0:E)),‖(0:E)‖)).2 • rayDirection (0:E))=rayDirection 0
      simp [rayDirection]
    exact direction_scale (unit_direction z) (positive _ (norm_pos_iff.mpr z))
  · intro t x
    dsimp only
    intro h
    exact radial_fixed (fix (t,rayDirection x) ‖x‖ h)

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
