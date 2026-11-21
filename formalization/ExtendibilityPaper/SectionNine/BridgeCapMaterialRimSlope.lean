import ExtendibilityPaper.SectionNine.BridgeCapPhysicalHandle

/-! At fixed physical height an outward radial ray crosses both material
faces of the reentrant corner in their increasing directions. This gives
a test for an arbitrary smooth monotone rounding in the material charts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m

/-- The two signed material coordinates of the corner. The cap occupies
the side with second coordinate nonpositive, and the handle wall has
first coordinate zero. The unsigned axial coordinate is near three. -/
def rimCoordinates (a r : ℝ) : ℝ × ℝ := (r-1,1-a/lengthAt r)

/-- Physical transverse radius at fixed physical axial coordinate. -/
def rimRadius (a r : ℝ) := radialAt (a/lengthAt r) r

private def multiplier (r : ℝ) := 2/(1+r^2)
private def spanSlope (r : ℝ) := 4*r/(1+r^2)^2
private def endSlope (a r : ℝ) := a*spanSlope r/(lengthAt r)^2
private def wallSlope (a r : ℝ) := multiplier r + (1-(a/lengthAt r)^2) +
    r*(-spanSlope r + 2*(a/lengthAt r)*endSlope a r)

private theorem span_pos (r : ℝ) : 0<lengthAt r := by
  change 0<4-2/(1+r^2)
  have : 2/(1+r^2)≤2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg r])
  linarith

private theorem slopes (a r : ℝ) :
    HasDerivAt (rimCoordinates a) (1,endSlope a r) r ∧
    HasDerivAt (rimRadius a) (wallSlope a r) r := by
  have dk : HasDerivAt multiplier (-spanSlope r) r := by
    convert! (hasDerivAt_const r (2:ℝ)).div (((hasDerivAt_id r).pow 2).const_add 1) (by change (1+r^2:ℝ)≠0; positivity) using 1
    simp only [spanSlope,id_eq,Pi.pow_apply]; ring
  have dL : HasDerivAt lengthAt (spanSlope r) r := by
    change HasDerivAt (fun x => 4-multiplier x) _ r
    simpa only [neg_neg] using dk.const_sub 4
  have du : HasDerivAt (fun r => a/lengthAt r) (-endSlope a r) r := by
    convert! (hasDerivAt_const r a).div dL (span_pos r).ne' using 1
    dsimp only [endSlope]; ring
  refine ⟨?_,?_⟩
  · change HasDerivAt (fun x => (x-1,1-a/lengthAt x)) (1,endSlope a r) r
    simpa only [id_eq,neg_neg] using ((hasDerivAt_id r).sub_const 1).prodMk (du.const_sub 1)
  · convert! (dk.add ((du.pow 2).const_sub 1)).mul (hasDerivAt_id r) using 1
    simp only [wallSlope,id_eq,Pi.pow_apply,Pi.add_apply]
    ring

private theorem positive_rim_neighborhood :
    ∃ ε : ℝ, 0<ε ∧ ∀ a r, |a-3|<ε → |r-1|<ε →
      0<r ∧ 0<rimRadius a r ∧ 0<endSlope a r ∧ 0<wallSlope a r := by
  let q : ℝ × ℝ := (3,1)
  have cs : Continuous lengthAt := by
    change Continuous (fun r : ℝ => 4-2/(1+r^2))
    fun_prop (disch := intro x; positivity)
  have ce : Continuous (fun p : ℝ × ℝ => endSlope p.1 p.2) := by
    unfold endSlope spanSlope
    fun_prop (disch := intro p; first | positivity | exact pow_ne_zero _ (span_pos _).ne')
  have cm : Continuous multiplier := continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun x => by positivity)
  have cu : Continuous (fun p : ℝ × ℝ => p.1/lengthAt p.2) := continuous_fst.div (cs.comp continuous_snd) (fun _ => (span_pos _).ne')
  have ds : Continuous spanSlope := by unfold spanSlope; fun_prop (disch := intro r; positivity)
  have cw : Continuous (fun p : ℝ × ℝ => wallSlope p.1 p.2) :=
    ((cm.comp continuous_snd).add (continuous_const.sub (cu.pow 2))).add
      (continuous_snd.mul ((ds.comp continuous_snd).neg.add ((continuous_const.mul cu).mul ce)))
  have cr : Continuous (fun p : ℝ × ℝ => rimRadius p.1 p.2) :=
    ((cm.comp continuous_snd).add (continuous_const.sub (cu.pow 2))).mul continuous_snd
  let U := {p : ℝ × ℝ | 0<p.2 ∧ 0<rimRadius p.1 p.2 ∧ 0<endSlope p.1 p.2 ∧ 0<wallSlope p.1 p.2}
  have openU : IsOpen U := (isOpen_lt continuous_const (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))).inter
    ((isOpen_lt continuous_const cr).inter ((isOpen_lt continuous_const ce).inter (isOpen_lt continuous_const cw)))
  have here : q∈U := by
    change 0<(1:ℝ) ∧ 0<(2/(1+1^2)+(1-(3/(4-2/(1+1^2)))^2))*1 ∧ 0<endSlope 3 1 ∧ 0<wallSlope 3 1
    have l : lengthAt 1=3 := by change 4-(2:ℝ)/(1+1^2)=3; norm_num
    norm_num [wallSlope,endSlope,spanSlope,multiplier,l]
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp ((show IsOpen U from openU).mem_nhds here)
  exact ⟨ε,hε,fun a r ha hr => sub (show (a,r)∈ball q ε by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]; exact ⟨ha,hr⟩)⟩

/-- A monotone rounding in the two material normal coordinates has positive
physical radial derivative at its boundary. The normal profile may be chosen
independently on every angular ray. Agreement is only required as a germ at
the point under consideration. -/
theorem monotone_rim_outward :
    ∃ ε : ℝ, 0<ε ∧ ∀ (a r : ℝ) (v : E), |a-3|<ε → |r-1|<ε → ‖v‖=1 →
    ∀ (Φ : E → ℝ) (ψ : ℝ × ℝ → ℝ),
      DifferentiableAt ℝ Φ (rimRadius a r • v) → DifferentiableAt ℝ ψ (rimCoordinates a r) →
      (fun z => Φ (rimRadius a z • v)) =ᶠ[𝓝 r] (ψ ∘ rimCoordinates a) →
      let L := fderiv ℝ ψ (rimCoordinates a r)
      0≤L (1,0) → 0≤L (0,1) → 0<L (1,0)+L (0,1) →
        0<fderiv ℝ Φ (rimRadius a r • v) (rimRadius a r • v) := by
  obtain ⟨ε,hε,neighborhood⟩ := positive_rim_neighborhood
  refine ⟨ε,hε,?_⟩
  intro a r v ha hr _ Φ ψ dΦ dψ agree L lx ly strict
  obtain ⟨_,radius,endPos,wallPos⟩ := neighborhood a r ha hr
  obtain ⟨dc,dr⟩ := slopes a r
  have derivative := (dΦ.hasFDerivAt.comp_hasDerivAt r (dr.smul_const v)).unique
    ((dψ.hasFDerivAt.comp_hasDerivAt r dc).congr_of_eventuallyEq agree)
  change (fderiv ℝ Φ (rimRadius a r • v)) (wallSlope a r • v)=L (1,endSlope a r) at derivative
  have block : L (1,endSlope a r)=L (1,0)+endSlope a r*L (0,1) := by
    rw [show ((1,endSlope a r):ℝ × ℝ)=(1,0)+endSlope a r • (0,1) by ext <;> simp,map_add,map_smul,smul_eq_mul]
  rw [map_smul,smul_eq_mul,block] at derivative
  have positive : 0<L (1,0)+endSlope a r*L (0,1) := by
    rcases lt_or_eq_of_le ly with h|h
    · exact add_pos_of_nonneg_of_pos lx (mul_pos endPos h)
    · rw [←h,mul_zero,add_zero]; linarith
  rw [←derivative] at positive
  rw [map_smul,smul_eq_mul]
  exact mul_pos radius ((mul_pos_iff_of_pos_left wallPos).mp positive)

/-- The fixed-height ray used in the derivative test is the actual physical
handle parametrization, on either end and for the full angular sphere. -/
theorem physical_rim_ray (s a r : ℝ) (hs : |s|=1) (hr : 0≤r) (v : E) (unit : ‖v‖=1) :
    physicalHandle (s*a/lengthAt r,r • v)=(s*a,rimRadius a r • v) := by
  have sq : s^2=1 := by rw [←sq_abs,hs,one_pow]
  have norm : ‖r • v‖=r := by rw [norm_smul,Real.norm_of_nonneg hr,unit,mul_one]
  rw [physicalHandle,norm,div_mul_cancel₀ _ (span_pos _).ne',smul_smul]
  congr 2
  dsimp only [rimRadius,radialAt]
  rw [div_pow,mul_pow,sq,one_mul,div_pow]

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
