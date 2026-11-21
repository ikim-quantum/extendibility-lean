import ExtendibilityPaper.SectionNine.BridgeCapMaterialRimSlope
import ExtendibilityPaper.SectionNine.BridgeCapRoundedMaterialSource

/-! Disk recognition for monotone roundings in the material corner
coordinates.

Every physical point near the corner circle lies on a fixed-height
material ray at a material radius near one. A defining function whose
zeros in the two axial bands stay near the corner circle, and which along
each such ray is a differentiable function of the two material corner
coordinates with nonnegative partial derivatives of positive sum, is
therefore outward transverse, and the body is a disk.

This is a sufficient criterion for monotone material roundings. It does
not describe every smooth rounding of the corner. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry TameParameterSpace

private theorem rimRadius_formula (a r : ℝ) :
    rimRadius a r=(2/(1+r^2)+(1-(a/(4-2/(1+r^2)))^2))*r := rfl

private theorem span_positive (r : ℝ) : 0<4-2/(1+r^2) := by
  have : 2/(1+r^2)≤2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg r])
  linarith

private theorem continuous_rimRadius : Continuous (fun p : ℝ × ℝ => rimRadius p.1 p.2) := by
  simp only [rimRadius_formula]
  fun_prop (disch := intro p; first | positivity | exact (span_positive _).ne')

private theorem rimRadius_corner : rimRadius 3 1=1 := by
  rw [rimRadius_formula]; norm_num

/-- At corner height the physical radius has derivative two thirds in the
material radius at the corner. -/
private theorem rimRadius_corner_slope : HasDerivAt (rimRadius 3) (2/3) 1 := by
  have dk : HasDerivAt (fun r : ℝ => 2/(1+r^2)) (-1) 1 :=
    ((hasDerivAt_const (1:ℝ) (2:ℝ)).div (((hasDerivAt_id (1:ℝ)).pow 2).const_add 1)
      (by norm_num)).congr_deriv (by norm_num)
  have dL : HasDerivAt (fun r : ℝ => 4-2/(1+r^2)) 1 1 :=
    (dk.const_sub 4).congr_deriv (by norm_num)
  have du : HasDerivAt (fun r : ℝ => 3/(4-2/(1+r^2))) (-(1/3)) 1 :=
    ((hasDerivAt_const (1:ℝ) (3:ℝ)).div dL (by norm_num)).congr_deriv (by norm_num)
  exact ((dk.add ((du.pow 2).const_sub 1)).mul (hasDerivAt_id (1:ℝ))).congr_deriv (by norm_num)

/-- At corner height the physical radius crosses one strictly, from below
to above, at material radius one. -/
private theorem rimRadius_corner_crossing :
    ∃ η₀ : ℝ, 0<η₀ ∧ ∀ η : ℝ, 0<η → η<η₀ → rimRadius 3 (1-η)<1 ∧ 1<rimRadius 3 (1+η) := by
  have positive : ∀ᶠ r in 𝓝[≠] (1:ℝ), 0<slope (rimRadius 3) 1 r :=
    (hasDerivAt_iff_tendsto_slope.mp rimRadius_corner_slope).eventually
      (lt_mem_nhds (by norm_num : (0:ℝ)<2/3))
  rw [eventually_nhdsWithin_iff,Metric.eventually_nhds_iff] at positive
  obtain ⟨η₀,hη₀,slopePos⟩ := positive
  refine ⟨η₀,hη₀,fun η hη small => ⟨?_,?_⟩⟩
  · have h := slopePos (y:=1-η) (by rw [Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos hη]; exact small)
      (by rw [mem_compl_singleton_iff]; linarith)
    rw [slope_def_field,rimRadius_corner] at h
    by_contra above
    exact (not_le.mpr h) (div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  · have h := slopePos (y:=1+η) (by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hη]; exact small)
      (by rw [mem_compl_singleton_iff]; linarith)
    rw [slope_def_field,rimRadius_corner,add_sub_cancel_left] at h
    linarith [(div_pos_iff_of_pos_right hη).mp h]

/-- Every physical radius near one, at every unsigned axial coordinate near
three, is attained on the fixed-height material ray at a material radius
near one. The radius is found by the intermediate value theorem between two
material radii on either side of one, which bracket the target uniformly in
the axial coordinate. -/
theorem rim_radius_cover {ε : ℝ} (hε : 0<ε) :
    ∃ σ : ℝ, 0<σ ∧ σ≤1/2 ∧ ∀ a b : ℝ, |a-3|<σ → |b-1|<σ →
      0<b ∧ ∃ r : ℝ, 0<r ∧ |r-1|<ε ∧ b=rimRadius a r := by
  obtain ⟨η₀,hη₀,cross⟩ := rimRadius_corner_crossing
  let η := min (min ε η₀) 1/2
  have hη : 0<η := div_pos (lt_min (lt_min hε hη₀) one_pos) two_pos
  have bound : min (min ε η₀) 1/2 < min (min ε η₀) 1 := half_lt_self (lt_min (lt_min hε hη₀) one_pos)
  have ηε : η<ε := bound.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ηη : η<η₀ := bound.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have η1 : η<1 := bound.trans_le (min_le_right _ _)
  obtain ⟨lo,hi⟩ := cross η hη ηη
  let U := {p : ℝ × ℝ | rimRadius p.1 (1-η)<p.2 ∧ p.2<rimRadius p.1 (1+η)}
  have openU : IsOpen U :=
    (isOpen_lt (continuous_rimRadius.comp (continuous_fst.prodMk continuous_const)) continuous_snd).inter
      (isOpen_lt continuous_snd (continuous_rimRadius.comp (continuous_fst.prodMk continuous_const)))
  have here : ((3,1) : ℝ × ℝ)∈U := ⟨lo,hi⟩
  obtain ⟨σ₀,hσ₀,sub⟩ := Metric.mem_nhds_iff.mp (openU.mem_nhds here)
  refine ⟨min σ₀ (1/2),lt_min hσ₀ (by norm_num),min_le_right _ _,?_⟩
  intro a b ha hb
  have mem : (a,b)∈U := sub (show (a,b)∈ball ((3,1) : ℝ × ℝ) σ₀ by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨ha.trans_le (min_le_left _ _),hb.trans_le (min_le_left _ _)⟩)
  have bpos : 0<b := by linarith [(abs_lt.mp (hb.trans_le (min_le_right _ _))).1]
  have cont : ContinuousOn (rimRadius a) (Icc (1-η) (1+η)) :=
    (continuous_rimRadius.comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨r,⟨rl,rh⟩,eq⟩ := intermediate_value_Icc (by linarith) cont ⟨mem.1.le,mem.2.le⟩
  exact ⟨bpos,r,by linarith,abs_lt.mpr ⟨by linarith,by linarith⟩,eq.symm⟩

variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m
local notation "V" => Ambient (m+1)

/-- An ordinary monotone material profile of `Φ` at the physical point
`(t,x)`, with material window `ε`. The direction of `x` is its physical
normalization and the axial coordinate enters through `|t|`, so both ends
are covered. For every material radius `r` in the window whose fixed-height
ray passes through `x`, the restriction of `Φ` to that ray is, as a germ at
`r`, a differentiable function `ψ` of the two material corner coordinates
whose partial derivatives are nonnegative with positive sum. No material
radius is supplied and no transversality is assumed. -/
def MonotoneMaterialProfile (ε : ℝ) (Φ : P → ℝ) (t : ℝ) (x : E) : Prop :=
  ∀ r : ℝ, 0<r → |r-1|<ε → ‖x‖=rimRadius |t| r →
    ∃ ψ : ℝ × ℝ → ℝ, DifferentiableAt ℝ ψ (rimCoordinates |t| r) ∧
      (fun z => Φ (t,rimRadius |t| z • (‖x‖⁻¹ • x))) =ᶠ[𝓝 r] (ψ ∘ rimCoordinates |t|) ∧
      0≤fderiv ℝ ψ (rimCoordinates |t| r) (1,0) ∧
      0≤fderiv ℝ ψ (rimCoordinates |t| r) (0,1) ∧
      0<fderiv ℝ ψ (rimCoordinates |t| r) (1,0)+fderiv ℝ ψ (rimCoordinates |t| r) (0,1)

/-- A profile given along every unit material ray through a zero yields the
profile at every nonzero physical zero. -/
theorem monotoneMaterialProfile_of_rays {ε : ℝ} {Φ : P → ℝ} {t : ℝ}
    (rays : ∀ (v : E) (r : ℝ), ‖v‖=1 → 0<r → |r-1|<ε → Φ (t,rimRadius |t| r • v)=0 →
      ∃ ψ : ℝ × ℝ → ℝ, DifferentiableAt ℝ ψ (rimCoordinates |t| r) ∧
        (fun z => Φ (t,rimRadius |t| z • v)) =ᶠ[𝓝 r] (ψ ∘ rimCoordinates |t|) ∧
        0≤fderiv ℝ ψ (rimCoordinates |t| r) (1,0) ∧
        0≤fderiv ℝ ψ (rimCoordinates |t| r) (0,1) ∧
        0<fderiv ℝ ψ (rimCoordinates |t| r) (1,0)+fderiv ℝ ψ (rimCoordinates |t| r) (0,1))
    {x : E} (zero : Φ (t,x)=0) (hx : x≠0) : MonotoneMaterialProfile ε Φ t x := by
  intro r hr near eq
  have pos : 0<‖x‖ := norm_pos_iff.mpr hx
  apply rays (‖x‖⁻¹ • x) r (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ pos.ne']) hr near
  rw [←eq,smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
  exact zero

/-- Near the corner circle a monotone material profile forces a positive
physical radial derivative. The material radius is produced by
`rim_radius_cover`, and the sign is `monotone_rim_outward`. -/
theorem monotone_material_outward {ε : ℝ} (hε : 0<ε) :
    ∃ σ : ℝ, 0<σ ∧ σ≤1/2 ∧ ∀ (Φ : P → ℝ) (t : ℝ) (x : E),
      DifferentiableAt ℝ (fun y => Φ (t,y)) x → abs (|t|-3)<σ → abs (‖x‖-1)<σ →
      MonotoneMaterialProfile ε Φ t x → 0<fderiv ℝ (fun y => Φ (t,y)) x x := by
  obtain ⟨ε₁,hε₁,outward⟩ := monotone_rim_outward (m:=m)
  obtain ⟨σ₀,hσ₀,half,cover⟩ := rim_radius_cover (lt_min hε hε₁)
  refine ⟨min σ₀ ε₁,lt_min hσ₀ hε₁,(min_le_left _ _).trans half,?_⟩
  intro Φ t x dΦ ht hx profile
  obtain ⟨pos,r,hr,near,eq⟩ := cover |t| ‖x‖ (ht.trans_le (min_le_left _ _)) (hx.trans_le (min_le_left _ _))
  obtain ⟨ψ,dψ,agree,lx,ly,strict⟩ := profile r hr (near.trans_le (min_le_left _ _)) eq
  have unit : ‖‖x‖⁻¹ • x‖=1 := by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ pos.ne']
  have point : rimRadius |t| r • (‖x‖⁻¹ • x)=x := by
    rw [←eq,smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
  have h := outward |t| r (‖x‖⁻¹ • x) (ht.trans_le (min_le_right _ _)) (near.trans_le (min_le_right _ _))
    unit (fun y => Φ (t,y)) ψ (by rw [point]; exact dΦ) dψ agree lx ly strict
  rwa [point] at h

/-- A compact body which agrees with the capped handle away from the two
corner heights, and whose defining function on the two axial bands has all
its zeros near the corner circles with a monotone material profile there, is
a transverse seam rounding. The radial derivative condition is derived, not
assumed. -/
theorem monotone_material_seam_rounding {ε : ℝ} (hε : 0<ε) :
    ∃ σ : ℝ, 0<σ ∧ σ≤1/2 ∧ ∀ (Ω : Set P), IsCompact Ω → ∀ {δ : ℝ}, 0<δ → δ≤1/4 →
      (∀ t x, δ≤abs (|t|-3) → ((t,x)∈Ω ↔ (t,x)∈handleBody m)) →
      ∀ (Φ : P → ℝ), (∀ t x, abs (|t|-3)<2*δ → ContDiffAt ℝ ∞ Φ (t,x)) →
      (∀ t x, abs (|t|-3)<2*δ → ((t,x)∈Ω ↔ Φ (t,x)≤0)) →
      (∀ t, abs (|t|-3)<2*δ → Φ (t,0)<0) →
      (∀ t x, abs (|t|-3)<2*δ → Φ (t,x)=0 → abs (|t|-3)<σ ∧ abs (‖x‖-1)<σ) →
      (∀ t x, abs (|t|-3)<2*δ → Φ (t,x)=0 → MonotoneMaterialProfile ε Φ t x) →
      ∃ S : TransverseSeamRounding m Ω, S.width=δ ∧ S.defining=Φ := by
  obtain ⟨σ,hσ,half,outward⟩ := monotone_material_outward (m:=m) hε
  refine ⟨σ,hσ,half,?_⟩
  intro Ω compact δ hd small outside Φ smooth section_mem center near profile
  refine ⟨⟨δ,hd,small,compact,outside,Φ,smooth,section_mem,center,?_⟩,rfl,rfl⟩
  intro t x band zero
  obtain ⟨ht,hx⟩ := near t x band zero
  exact outward Φ t x (((smooth t x band).differentiableAt (by simp)).comp x
    ((differentiableAt_const t).prodMk differentiableAt_id)) ht hx (profile t x band zero)

variable [NeZero m]

/-- Disk recognition for monotone material roundings. Under the hypotheses
of `monotone_material_seam_rounding` the body is the image of the closed
unit ball under a global diffeomorphism which is the capped handle chart
followed by a correction supported in the two bands and away from the axis,
and every global chart of the ambient product sends the body to the image of
a smooth disk embedding. -/
theorem disk_of_monotone_material_rounding {ε : ℝ} (hε : 0<ε) :
    ∃ σ : ℝ, 0<σ ∧ σ≤1/2 ∧ ∀ (Ω : Set P), IsCompact Ω → ∀ {δ : ℝ}, 0<δ → δ≤1/4 →
      (∀ t x, δ≤abs (|t|-3) → ((t,x)∈Ω ↔ (t,x)∈handleBody m)) →
      ∀ (Φ : P → ℝ), (∀ t x, abs (|t|-3)<2*δ → ContDiffAt ℝ ∞ Φ (t,x)) →
      (∀ t x, abs (|t|-3)<2*δ → ((t,x)∈Ω ↔ Φ (t,x)≤0)) →
      (∀ t, abs (|t|-3)<2*δ → Φ (t,0)<0) →
      (∀ t x, abs (|t|-3)<2*δ → Φ (t,x)=0 → abs (|t|-3)<σ ∧ abs (‖x‖-1)<σ) →
      (∀ t x, abs (|t|-3)<2*δ → Φ (t,x)=0 → MonotoneMaterialProfile ε Φ t x) →
      (∃ (D : V ≃ₘ[ℝ] P) (H : P ≃ₘ[ℝ] P),
        (D.trans H) '' closedBall 0 1=Ω ∧ (∀ t x, δ≤abs (|t|-3) → H (t,x)=(t,x)) ∧
        (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → H (t,x)=(t,x)) ∧
        ∀ t x, δ≤abs (|t|-3) → ((t,x)∈D '' closedBall 0 1 ↔ (t,x)∈handleBody m)) ∧
      ∀ coordinates : P ≃ₘ[ℝ] V, ∃ B : SmoothDiskEmbedding (m+1), B.image=coordinates '' Ω := by
  obtain ⟨σ,hσ,half,rounding⟩ := monotone_material_seam_rounding (m:=m) hε
  refine ⟨σ,hσ,half,?_⟩
  intro Ω compact δ hd small outside Φ smooth section_mem center near profile
  obtain ⟨S,rfl,-⟩ := rounding Ω compact hd small outside Φ smooth section_mem center near profile
  exact ⟨disk_of_transverse_seam_rounding Ω S.compact S.width_pos S.width_le S.outside S.defining
    S.smooth S.section_mem S.center S.outward,fun coordinates => S.disk_embedding coordinates⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
