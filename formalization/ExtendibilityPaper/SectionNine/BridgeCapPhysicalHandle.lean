import ExtendibilityPaper.SectionNine.BridgeCapRigidCoordinates
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! A physical handle between two opposing unit hemispheres. Its transverse
width increases away from the ports, including at the two attaching rims. -/
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m

private def k (r : ℝ) := 2 / (1 + r^2)
def lengthAt (r : ℝ) := 4 - k r
def radialAt (u r : ℝ) := (k r + (1-u^2)) * r

/-- Handle coordinate `u` ranges from minus one to one. The two filled
end centers are at axial coordinates minus three and three. -/
def physicalHandle (p : ℝ × E) : ℝ × E :=
  (p.1 * lengthAt ‖p.2‖, (k ‖p.2‖ + (1-p.1^2)) • p.2)

theorem smooth_physicalHandle : ContDiff ℝ ∞ (@physicalHandle m) := by
  have sk : ContDiff ℝ ∞ (fun p : ℝ × E => k ‖p.2‖) :=
    contDiff_const.div (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)) (fun _ => by positivity)
  exact (contDiff_fst.mul (contDiff_const.sub sk)).prodMk
    ((sk.add (contDiff_const.sub (contDiff_fst.pow 2))).smul contDiff_snd)

private theorem length_ge_two (r : ℝ) : 2 ≤ lengthAt r := by
  have h : k r ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg r])
  unfold lengthAt
  linarith

private theorem length_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : lengthAt a ≤ lengthAt b := by
  have h : k b ≤ k a := div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by nlinarith [sq_le_sq₀ ha (ha.trans hab) |>.mpr hab])
  exact sub_le_sub_left h _

private theorem scale_pos {u : ℝ} (hu : |u| ≤ 1) (r : ℝ) : 0 < k r + (1-u^2) := by
  have square := (sq_le_sq₀ (abs_nonneg u) zero_le_one).mpr hu
  rw [sq_abs] at square
  have pos : 0 < k r := by unfold k; positivity
  linarith

/-- At a common physical height, the transverse radius strictly orders
material radii, even on the boundary of an attaching face. -/
private theorem order_radial {u v a b : ℝ} (hu : |u| ≤ 1) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (ax : u * lengthAt a = v * lengthAt b) :
    radialAt u a < radialAt v b := by
  have aPos : 0 < lengthAt a := by linarith [length_ge_two a]
  have bPos : 0 < lengthAt b := by linarith [length_ge_two b]
  have normAx := congrArg abs ax
  rw [abs_mul,abs_mul,abs_of_pos aPos,abs_of_pos bPos] at normAx
  have huv : |v| ≤ |u| := by
    by_contra! h
    have t := mul_lt_mul_of_pos_right h bPos
    linarith [mul_le_mul_of_nonneg_left (length_mono ha hab.le) (abs_nonneg u)]
  have sq := (sq_le_sq₀ (abs_nonneg v) (abs_nonneg u)).mpr huv
  have sq1 := (sq_le_sq₀ (abs_nonneg u) zero_le_one).mpr hu
  simp only [sq_abs,one_pow] at sq sq1
  have prod : a*b < 1 := (mul_le_of_le_one_right ha hb).trans_lt (hab.trans_le hb)
  have first : k a * a < k b * b := by
    unfold k
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr prod)]
  have second := mul_le_mul (show 1-u^2 ≤ 1-v^2 by linarith) hab.le ha (by linarith : 0 ≤ 1-v^2)
  unfold radialAt
  linarith only [show (k a+(1-u^2))*a = k a*a + (1-u^2)*a by ring,
    show (k b+(1-v^2))*b = k b*b + (1-v^2)*b by ring,first,second]

theorem physicalHandle_injective :
    InjOn (@physicalHandle m) (Icc (-1:ℝ) 1 ×ˢ closedBall (0:E) 1) := by
  rintro ⟨u,x⟩ ⟨hu,hx⟩ ⟨v,y⟩ ⟨hv,hy⟩ eq
  have au := abs_le.mpr hu
  have av := abs_le.mpr hv
  have ax : u * lengthAt ‖x‖ = v * lengthAt ‖y‖ := congrArg Prod.fst eq
  have tr : (k ‖x‖ + (1-u^2)) • x = (k ‖y‖ + (1-v^2)) • y := congrArg Prod.snd eq
  have radii := congrArg norm tr
  simp only [norm_smul,Real.norm_of_nonneg (scale_pos au ‖x‖).le,
    Real.norm_of_nonneg (scale_pos av ‖y‖).le] at radii
  have same : ‖x‖ = ‖y‖ := by
    rcases lt_trichotomy ‖x‖ ‖y‖ with lt|same|gt
    · exact False.elim ((order_radial au (norm_nonneg _) lt (mem_closedBall_zero_iff.mp hy) ax).ne radii)
    · exact same
    · exact False.elim ((order_radial av (norm_nonneg _) gt (mem_closedBall_zero_iff.mp hx) ax.symm).ne radii.symm)
  rw [same] at ax tr
  have eu := mul_right_cancel₀ (by linarith [length_ge_two ‖y‖] : lengthAt ‖y‖ ≠ 0) ax
  subst v
  exact Prod.ext rfl ((smul_right_injective E (scale_pos au ‖y‖).ne') tr)

/-- The same transverse material coordinate occurs on the two round ports. -/
theorem physicalHandle_ports (x : E) :
    physicalHandle ((1:ℝ),x) =
        (3 + (‖x‖^2-1)/(1+‖x‖^2),(2/(1+‖x‖^2)) • x) ∧
      physicalHandle ((-1:ℝ),x) =
        (-(3 + (‖x‖^2-1)/(1+‖x‖^2)),(2/(1+‖x‖^2)) • x) := by
  have h : lengthAt ‖x‖ = 3 + (‖x‖^2-1)/(1+‖x‖^2) := by
    unfold lengthAt k
    field_simp; ring
  simp [physicalHandle,h,k]

/-- The actual lateral wall has squared transverse radius
`(2 - (t/3)^2)^2` at physical axial coordinate `t`. -/
theorem physicalHandle_wall (u : ℝ) (x : E) (hx : ‖x‖ = 1) :
    physicalHandle (u,x) = (3*u, (2-u^2) • x) := by
  simp only [physicalHandle,hx,lengthAt,k,one_pow]
  norm_num
  ring_nf
  simp

private theorem physical_derivative (u : ℝ) (x : E) (a : ℝ) (v : E) :
    let c := 2 / (1+‖x‖^2)^2
    let w := 2 * ⟪x,v⟫_ℝ
    fderiv ℝ physicalHandle (u,x) (a,v) =
      (a * lengthAt ‖x‖ + u*c*w,
       (k ‖x‖ + (1-u^2)) • v + (-c*w - 2*u*a) • x) := by
  dsimp only
  let X (t : ℝ) := x+t • v
  let U (t : ℝ) := u+t*a
  have dx : HasDerivAt X v 0 := by simpa [X] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have du : HasDerivAt U a 0 := by simpa [U] using ((hasDerivAt_id (0:ℝ)).mul_const a).const_add u
  have x0 : X 0 = x := by simp [X]
  have u0 : U 0 = u := by simp [U]
  have ds : HasDerivAt (fun t => ‖X t‖^2) (2*⟪x,v⟫_ℝ) 0 := by
    simpa only [x0,two_smul,add_apply,innerSL_apply_apply,two_mul,comp_def] using
      (hasStrictFDerivAt_norm_sq (X 0)).hasFDerivAt.comp_hasDerivAt 0 dx
  have dk : HasDerivAt (fun t => k ‖X t‖) (-(2/(1+‖x‖^2)^2)*(2*⟪x,v⟫_ℝ)) 0 := by
    convert! (hasDerivAt_const (0:ℝ) (2:ℝ)).div (ds.const_add 1) (by rw [x0]; positivity) using 1
    simp only [x0,zero_mul,zero_sub]
    ring
  have d₁ := du.mul (dk.const_sub 4)
  have d₂ := (dk.add ((du.pow 2).const_sub 1)).smul dx
  have both := HasDerivAt.prodMk d₁ d₂
  have original := ((smooth_physicalHandle.differentiable (by simp) ((U 0),(X 0))).hasFDerivAt).comp_hasDerivAt (f:=fun t : ℝ => (U t,X t)) 0 (HasDerivAt.prodMk du dx)
  have eq := original.unique both
  simpa only [Pi.add_apply,Pi.pow_apply,x0,u0,Nat.reduceSub,pow_one,Nat.cast_ofNat,
    lengthAt,sub_eq_add_neg,neg_mul,neg_neg,mul_assoc] using eq

/-- The reference handle is regular on the entire material cylinder,
including both rims where projection to the transverse plane loses rank. -/
theorem physicalHandle_regular {u : ℝ} {x : E} (hu : |u| ≤ 1) (hx : ‖x‖ ≤ 1) :
    Injective (fderiv ℝ physicalHandle (u,x)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,v⟩ zero
  let s := ‖x‖^2
  let c := 2/(1+s)^2
  let w := 2*⟪x,v⟫_ℝ
  let l := lengthAt ‖x‖
  let b := k ‖x‖ + (1-u^2)
  have sl : s ≤ 1 := by simpa [s] using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hx
  have us : u^2 ≤ 1 := by simpa using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hu
  have sn : 0 ≤ s := sq_nonneg _
  have posC : 0 < c := by dsimp [c]; positivity
  have posL : 0 < l := by dsimp [l]; linarith [length_ge_two ‖x‖]
  have posB : 0 < b := scale_pos hu _
  rw [physical_derivative] at zero
  have ax : a*l+u*c*w=0 := congrArg Prod.fst zero
  have tr : b • v + (-c*w-2*u*a) • x=0 := congrArg Prod.snd zero
  have inn := congrArg (fun z : E => (2:ℝ)*⟪x,z⟫_ℝ) tr
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,inner_zero_right,mul_zero] at inn
  have lin : (b-2*s*c)*w - 4*s*u*a = 0 := by dsimp only [s,w]; linarith only [inn]
  have diag : b-2*s*c = 2*(1-s)/(1+s)^2 + (1-u^2) := by
    change 2/(1+s) + (1-u^2) - 2*s*(2/(1+s)^2) = _
    field_simp; ring
  have coeff : 0 < l*(b-2*s*c) + 4*s*u^2*c := by
    rw [diag]
    have h₁ : 0 ≤ 2*(1-s)/(1+s)^2 := by positivity
    have h₂ : 0 ≤ 1-u^2 := by linarith
    by_cases edge : s=1 ∧ u^2=1
    · rw [edge.1,edge.2]
      linarith
    · have strict : 0 < 2*(1-s)/(1+s)^2 + (1-u^2) := by
        rcases lt_or_eq_of_le sl with h|h
        · exact add_pos_of_pos_of_nonneg (by positivity) h₂
        · exact add_pos_of_nonneg_of_pos h₁ (sub_pos.mpr (lt_of_le_of_ne us (fun e => edge ⟨h,e⟩)))
      exact add_pos_of_pos_of_nonneg (mul_pos posL strict) (by positivity)
  have prod : (l*(b-2*s*c) + 4*s*u^2*c)*w = 0 := by
    linear_combination l*lin + 4*s*u*ax
  have wz := (mul_eq_zero.mp prod).resolve_left coeff.ne'
  rw [wz,mul_zero,add_zero] at ax
  have az := (mul_eq_zero.mp ax).resolve_right posL.ne'
  rw [wz,az] at tr
  simp only [mul_zero,sub_self,zero_smul,add_zero] at tr
  exact Prod.ext az ((smul_eq_zero.mp tr).resolve_left posB.ne')

def handleBody (m : ℕ) : Set (ℝ × Ambient m) :=
  physicalHandle '' (Icc (-1:ℝ) 1 ×ˢ closedBall 0 1) ∪
    {p | (|p.1|-3)^2 + ‖p.2‖^2 ≤ 1}

private theorem length_one : lengthAt 1 = 3 := by norm_num [lengthAt,k]
private theorem length_zero : lengthAt 0 = 2 := by norm_num [lengthAt,k]

private theorem right_cap_test {u r : ℝ} (hu : |u| ≤ 1) (hr : 0 ≤ r) (small : r ≤ 1) :
    (u*lengthAt r-3)^2 + (radialAt u r)^2 ≤ 1 ↔ u = 1 := by
  have base : (3-lengthAt r)^2 + (k r*r)^2 = 1 := by
    unfold lengthAt k
    field_simp
    ring
  have radius : 0 ≤ k r*r := mul_nonneg (by unfold k; positivity) hr
  have maxL := (length_mono hr small).trans_eq length_one
  have posL : 0 < lengthAt r := by linarith [length_ge_two r]
  have bound := (sq_le_sq₀ (abs_nonneg u) zero_le_one).mpr hu
  rw [sq_abs,one_pow] at bound
  have radial : k r*r ≤ radialAt u r :=
    mul_le_mul_of_nonneg_right (by linarith) hr
  constructor
  · intro inside
    by_contra ne
    have axial := mul_lt_mul_of_pos_right (lt_of_le_of_ne (abs_le.mp hu).2 ne) posL
    rw [one_mul] at axial
    have gap := (sq_lt_sq₀ (by linarith : 0 ≤ 3-lengthAt r)
      (by linarith : 0 ≤ 3-u*lengthAt r)).mpr (by linarith)
    nlinarith only [base,inside,gap,(sq_le_sq₀ radius (radius.trans radial)).mpr radial]
  · rintro rfl
    simp only [radialAt,one_pow,sub_self,add_zero,one_mul]
    nlinarith only [base]

/-- Each ball meets the physical handle exactly along its own attaching
face, even at the rim. Thus there are no extra identifications in the
Euclidean realization of the attachment. -/
theorem physicalHandle_meets_caps {u : ℝ} {x : E} (hu : |u| ≤ 1) (hx : ‖x‖ ≤ 1) :
    (let p := physicalHandle (u,x); (p.1-3)^2+‖p.2‖^2 ≤ 1 ↔ u=1) ∧
    (let p := physicalHandle (u,x); (p.1+3)^2+‖p.2‖^2 ≤ 1 ↔ u= -1) := by
  simp only [physicalHandle,norm_smul,Real.norm_of_nonneg (scale_pos hu _).le]
  constructor
  · exact right_cap_test hu (norm_nonneg x) hx
  · have h := right_cap_test (u:=-u) (by simpa using hu) (norm_nonneg x) hx
    rw [show (-u)*lengthAt ‖x‖-3 = -(u*lengthAt ‖x‖+3) by ring,neg_sq] at h
    simpa [radialAt,neg_eq_iff_eq_neg] using h

private theorem axial_inverse_bound {t r : ℝ} (h : |t| ≤ lengthAt r) :
    |t / lengthAt r| ≤ 1 := by
  have pos : 0 < lengthAt r := by linarith [length_ge_two r]
  rwa [abs_div,abs_of_pos pos,div_le_one pos]

private theorem handle_hits {t : ℝ} {y : E} {r₀ : ℝ}
    (hr : r₀ ∈ Icc (0:ℝ) 1) (ht : |t| ≤ lengthAt r₀)
    (lo : radialAt (t/lengthAt r₀) r₀ ≤ ‖y‖) (hi : ‖y‖ ≤ 2-(t/3)^2) :
    (t,y) ∈ physicalHandle '' (Icc (-1:ℝ) 1 ×ˢ closedBall (0:E) 1) := by
  let g (r : ℝ) := radialAt (t / lengthAt r) r
  have ck : Continuous k := continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun r => by positivity)
  have cd : Continuous lengthAt := continuous_const.sub ck
  have cu : Continuous (fun r : ℝ => t / lengthAt r) :=
    continuous_const.div cd (fun r => by linarith [length_ge_two r])
  have cg : Continuous g := (ck.add (continuous_const.sub (cu.pow 2))).mul continuous_id
  have g1 : g 1 = 2-(t/3)^2 := by
    simp only [g,radialAt,length_one,mul_one]; norm_num [k]; ring
  obtain ⟨r,hr',hit⟩ := intermediate_value_Icc hr.2 cg.continuousOn
    (show ‖y‖ ∈ Icc (g r₀) (g 1) from ⟨lo,g1 ▸ hi⟩)
  let u := t / lengthAt r
  have au : |u| ≤ 1 := axial_inverse_bound (ht.trans (length_mono hr.1 hr'.1))
  let b := k r + (1-u^2)
  have pb : 0 < b := scale_pos au r
  change b*r = ‖y‖ at hit
  have eq : ‖b⁻¹ • y‖ = r := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pb.le),←hit,←mul_assoc,inv_mul_cancel₀ pb.ne',one_mul]
  refine ⟨(u,b⁻¹ • y),⟨abs_le.mp au,mem_closedBall_zero_iff.mpr (eq ▸ hr'.2)⟩,?_⟩
  simp only [physicalHandle,eq]
  exact Prod.ext (div_mul_cancel₀ _ (by linarith [length_ge_two r]))
    (show b • b⁻¹ • y = y by rw [smul_smul,mul_inv_cancel₀ pb.ne',one_smul])

/-- Exact outer boundary of the two balls together with the handle. For
axial coordinates between the centers it is the wall of the handle. Beyond
the centers it is the exposed hemisphere of the corresponding ball. -/
theorem handleBody_slice (t : ℝ) (y : E) :
    (t,y) ∈ handleBody m ↔
      if |t| ≤ 3 then ‖y‖ ≤ 2-(t/3)^2 else (|t|-3)^2 + ‖y‖^2 ≤ 1 := by
  have wall (ht : |t| ≤ 3) : 1 ≤ 2-(t/3)^2 := by
    have q := (sq_le_sq₀ (abs_nonneg t) (by norm_num : (0:ℝ) ≤ 3)).mpr ht
    rw [sq_abs] at q
    linarith
  change (_ ∈ _ ∨ (|t|-3)^2+‖y‖^2 ≤ 1) ↔ _
  constructor
  · rintro (⟨⟨u,x⟩,⟨hu,hx⟩,eq⟩|cap)
    · have au := abs_le.mpr hu
      have ax : u*lengthAt ‖x‖ = t := congrArg Prod.fst eq
      have tr : (k ‖x‖+(1-u^2)) • x = y := congrArg Prod.snd eq
      have radius : radialAt u ‖x‖ = ‖y‖ := by
        rw [←tr,norm_smul,Real.norm_of_nonneg (scale_pos au _).le]; rfl
      have hx₁ := mem_closedBall_zero_iff.mp hx
      have ht : |t| ≤ 3 := by
        rw [←ax,abs_mul,abs_of_nonneg (by linarith [length_ge_two ‖x‖] : 0 ≤ lengthAt ‖x‖)]
        exact (mul_le_of_le_one_left (by linarith [length_ge_two ‖x‖]) au).trans
          ((length_mono (norm_nonneg _) hx₁).trans_eq length_one)
      rw [ite_eq_left ht,←radius]
      have endAx : u*lengthAt ‖x‖ = (t/3)*lengthAt 1 := by rw [length_one,ax]; ring
      have atWall : radialAt (t/3) 1 = 2-(t/3)^2 := by norm_num [radialAt,k]; ring
      rw [←atWall]
      rcases lt_or_eq_of_le hx₁ with lt|rim
      · exact (order_radial au (norm_nonneg _) lt le_rfl endAx).le
      · rw [rim,length_one] at endAx
        rw [rim,mul_right_cancel₀ (by norm_num : (3:ℝ) ≠ 0) endAx]
    · split_ifs with ht
      · exact (show ‖y‖ ≤ 1 by nlinarith [sq_nonneg (|t|-3),sq_nonneg (‖y‖-1)]).trans (wall ht)
      · exact cap
  · intro h
    split_ifs at h with ht
    · by_cases cap : (|t|-3)^2+‖y‖^2 ≤ 1
      · exact Or.inr cap
      left
      by_cases center : |t| ≤ 2
      · apply handle_hits (r₀:=0) ⟨le_rfl,zero_le_one⟩ (length_zero ▸ center) _ h
        simpa only [radialAt,mul_zero] using norm_nonneg y
      have cd : Continuous lengthAt := continuous_const.sub
        (continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun r : ℝ => by positivity))
      obtain ⟨r,hr,eq⟩ := intermediate_value_Icc zero_le_one cd.continuousOn
        (show |t| ∈ Icc (lengthAt 0) (lengthAt 1) from ⟨length_zero ▸ le_of_not_ge center,length_one ▸ ht⟩)
      apply handle_hits hr eq.ge _ h
      have pos : 0 < lengthAt r := by linarith [length_ge_two r]
      have square : (t / lengthAt r)^2 = 1 := by
        rw [←sq_abs,abs_div,abs_of_pos pos,←eq,div_self pos.ne',one_pow]
      have circle : (lengthAt r-3)^2 + (k r*r)^2 = 1 := by
        unfold lengthAt k; field_simp; ring
      rw [radialAt,square,sub_self,add_zero]
      rw [eq] at circle
      have strict := lt_of_not_ge cap
      exact (sq_le_sq₀ (mul_nonneg (by unfold k; positivity) hr.1) (norm_nonneg _)).mp (by linarith)
    · exact Or.inr h

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
