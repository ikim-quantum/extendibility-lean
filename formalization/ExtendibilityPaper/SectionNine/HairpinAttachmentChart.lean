import ExtendibilityPaper.SectionNine.HairpinAnnulusBuffer

/-! A smooth chart at the inner face where each end of the fixed bridge
joins the arm. Positive height points into the filled hole. -/
noncomputable section
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff RealInnerProductSpace Topology
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Geometry Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder Set Metric Real
variable {d : ℕ}

private def clipped (s : ℝ) := (1-smoothTransition (s-1))*s

private theorem clipped_lt (s : ℝ) : clipped s<49 := by
  unfold clipped
  by_cases h : 2≤s
  · rw [smoothTransition.one_of_one_le (by linarith : 1≤s-1)]; norm_num
  by_cases hn : 0≤s
  · nlinarith [mul_nonneg (smoothTransition.nonneg (s-1)) hn]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (smoothTransition.le_one (s-1))) (le_of_not_ge hn)]

def graphHeight (s : ℝ) := 6-√(49-clipped s)
@[simp] theorem graphHeight_zero : graphHeight 0 = -1 := by
  norm_num [graphHeight,clipped,Real.sqrt_eq_iff_mul_self_eq]

theorem graph_smooth : ContDiff ℝ ∞ graphHeight := by
  have hc : ContDiff ℝ ∞ clipped := by unfold clipped; fun_prop
  exact contDiff_const.sub ((contDiff_const.sub hc).sqrt (fun s => (sub_pos.mpr (clipped_lt s)).ne'))

abbrev PortPlane (d : ℕ) := normalHyperplane (axis d)

def attachmentChart (d : ℕ) : (PortPlane d × ℝ) ≃ₘ[ℝ] Hairpin.Ambient d :=
  let f := verticalStretchDiffeomorph (b:=1) (by norm_num)
    (graph_smooth.comp (contDiff_norm_sq ℝ (E:=PortPlane d)))
    (contDiff_const (c:=(0:ℝ))) (fun _ => le_rfl)
  (f.trans (normalFrame (axis d) (by simp [axis])).toDiffeomorph).trans (templateChart d)

theorem attachmentChart_apply (v : PortPlane d) (t : ℝ) :
    attachmentChart d (v,t)=templateChart d ((v:Hairpin.Ambient d)+(graphHeight (‖v‖^2)+t) • axis d) := by
  simp [attachmentChart,verticalStretch,normalFrame_apply]

private theorem plane_zero_axis (v : PortPlane d) : (v:Hairpin.Ambient d) 0=0 := by
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  simpa [axis,EuclideanSpace.inner_single_left] using h

/-- The attachment chart is an ordinary translated spherical graph
on this whole proximal slice. This gives the parametrization to match
to an axial tube independently of the arm length. -/
theorem attachmentChart_graph (v : PortPlane d) (t : ℝ)
    (h : graphHeight (‖v‖^2)+t≤ -1/4) :
    attachmentChart d (v,t)=(v:Hairpin.Ambient d)+(graphHeight (‖v‖^2)+t-8) • axis d := by
  rw [attachmentChart_apply]
  let a := graphHeight (‖v‖^2)+t
  let z := (v:Hairpin.Ambient d)+a • axis d
  have hz : z 0=a := by simp [z,axis,plane_zero_axis]
  have ht : transverse d z=v := by
    rw [transverse,hz]; simp [z,axis,plane]
  have hx : templateChart d z 0=a-8 := by
    rw [template_axial,hz,shift_neg h,add_zero]
  have hscale : radialScale (a-8)=1 := by
    change (√(1-((1-smoothTransition ((a-8)-1))*smoothTransition ((a-8)+2)*(a-8))/8))⁻¹=1
    simp [smoothTransition.zero_of_nonpos (by change a≤ -1/4 at h; linarith : (a-8)+2≤0)]
  have hper := template_transverse z
  rw [hx,hscale,one_smul,ht] at hper
  change templateChart d z-plane d (templateChart d z 0) 0=_ at hper
  rw [hx] at hper
  change templateChart d z=(v:Hairpin.Ambient d)+(a-8) • axis d
  simpa only [plane,axis,zero_smul,add_zero] using (sub_eq_iff_eq_add.mp hper)

private theorem old_dist_sq (v : PortPlane d) (t : ℝ) (hv : ‖v‖≤1) :
    dist ((templateChart d).symm (attachmentChart d (v,t))) (shellCenter d)^2 =
      49+t*(t-2*√(49-‖v‖^2)) := by
  rw [attachmentChart_apply,(templateChart d).symm_apply_apply]
  let a := graphHeight (‖v‖^2)+t
  let z := (v:Hairpin.Ambient d)+a • axis d
  have hz : z 0=a := by simp [z,axis,plane_zero_axis]
  have ht : transverse d z=v := by
    rw [transverse,hz]; simp [z,axis,plane]
  have hq : ‖v‖^2≤1 := by nlinarith [(sq_le_sq₀ (norm_nonneg v) (by norm_num : (0:ℝ)≤1)).mpr hv]
  have he : graphHeight (‖v‖^2)=6-√(49-‖v‖^2) := by
    unfold graphHeight clipped
    rw [smoothTransition.zero_of_nonpos (by linarith : ‖v‖^2-1≤0)]
    ring_nf
  change ‖z-plane d 6 0‖^2=_
  rw [norm_sub_axis_sq,hz,ht]
  dsimp only [a]
  rw [he]
  change (_+t-6)^2+‖v‖^2=_
  nlinarith [Real.sq_sqrt (by linarith : 0≤49-‖v‖^2)]

private theorem chart_origin : attachmentChart d (0,0)=plane d (-9) 0 := by
  rw [attachmentChart_apply]
  have hz : graphHeight 0=(-1:ℝ) := by norm_num [graphHeight,clipped]
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,hz,add_zero,Submodule.coe_zero,zero_add]
  let z := (-1:ℝ) • axis d
  have hz₀ : z 0=(-1:ℝ) := by simp [z,axis]
  have hx : (templateChart d z) 0=(-9:ℝ) := by rw [template_axial,hz₀,shift_neg (by norm_num)]; norm_num
  have ht : transverse d (templateChart d z)=0 := by
    rw [template_transverse]
    simp [transverse,z,axis,plane]
  change templateChart d z=_
  exact sub_eq_zero.mp (by simpa only [transverse,hx] using ht)

/-- The full chart contains a neighborhood of the inner pole on which
the narrow annulus is exactly the side of nonpositive chart height.
Both the original broad ring and the core have the same source label
throughout this neighborhood for every arm length. -/
theorem attachment_neighborhood (d : ℕ) : ∃ U : Set (PortPlane d × ℝ), IsOpen U ∧ (0,0)∈U ∧
    ∀ z∈U, (attachmentChart d z∈range (innerRing d).map ↔ z.2≤0) ∧
      ∃ x : RoundAnnulus.Source (d+2), ∃ y : RoundBall.Source (d+2),
        ringOccurrence d x=coreOccurrence d y ∧ (markedRing d).map x=attachmentChart d z ∧
          ∀ L (hL : 0≤L), (Shoulder.core d hL).map y=attachmentChart d z := by
  let E := attachmentChart d
  let rad := fun z : PortPlane d × ℝ => dist ((templateChart d).symm (E z)) (shellCenter d)
  have hrad : Continuous rad := ((templateChart d).symm.continuous.comp E.continuous).dist continuous_const
  have hh : Continuous (fun z : PortPlane d × ℝ => E z 0) := (PiLp.continuous_apply 2 _ 0).comp E.continuous
  have htr : Continuous (fun z : PortPlane d × ℝ => ‖transverse d (E z)‖) := by unfold transverse plane; fun_prop
  let U : Set (PortPlane d × ℝ) := {z | ‖z.1‖<1 ∧ |z.2|<1} ∩
    (rad ⁻¹' Ioo (13/2) 8 ∩ ((fun z => E z 0) ⁻¹' Ioo (-10) (-8) ∩ {z | ‖transverse d (E z)‖<1/8}))
  have ho : IsOpen U := ((isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)).inter ((isOpen_Ioo.preimage hrad).inter
      ((isOpen_Ioo.preimage hh).inter (isOpen_lt htr continuous_const)))
  have hrad₀ : rad (0,0)=7 := by
    have h := old_dist_sq (0:PortPlane d) 0 (by simp)
    change (rad (0,0))^2=_ at h
    nlinarith [show 0≤rad (0,0) from dist_nonneg]
  have hor : E (0,0)=plane d (-9) 0 := chart_origin
  refine ⟨U,ho,?_,?_⟩
  · change (_ ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _) ∧ _
    simp [hor,hrad₀,transverse]
    norm_num
  rintro ⟨v,t⟩ ⟨⟨hv,ht⟩,⟨hlo,hhi⟩,⟨ha,hb⟩,hper⟩
  let q := E (v,t)
  have he := old_dist_sq v t hv.le
  change (rad (v,t))^2=_ at he
  have dist_side : (7≤rad (v,t)) ↔ t≤0 := by
    have hq : ‖v‖^2<1 := by nlinarith [(sq_lt_sq₀ (norm_nonneg v) (by norm_num : (0:ℝ)≤1)).mpr hv]
    have hroot : 6<√(49-‖v‖^2) := by nlinarith [Real.sqrt_nonneg (49-‖v‖^2),Real.sq_sqrt (by linarith : 0≤49-‖v‖^2)]
    have hsign : t-2*√(49-‖v‖^2)<0 := by linarith [(abs_lt.mp ht).2]
    constructor
    · intro h; by_contra! hn
      nlinarith [mul_neg_of_pos_of_neg hn hsign,mul_self_le_mul_self (by norm_num : (0:ℝ)≤7) h]
    · intro h; by_contra! hn
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h hsign.le,sq_lt_sq₀ (show 0≤rad (v,t) from dist_nonneg) (by norm_num : (0:ℝ)≤7) |>.mpr hn]
  constructor
  · have hrange : q∈range (innerRing d).map ↔
        (templateChart d).symm q∈range (RoundAnnulus.physicalMap (d+2) (shellCenter d) 8 1) := by
      constructor
      · rintro ⟨x,hx⟩
        exact ⟨x,((templateChart d).toEquiv.eq_symm_apply).mpr hx⟩
      · rintro ⟨x,hx⟩
        exact ⟨x,((templateChart d).toEquiv.eq_symm_apply).mp hx⟩
    rw [show attachmentChart d (v,t)=q from rfl,hrange,RoundAnnulus.physicalMap_range _ _ _ _ (by norm_num) (by norm_num)]
    change (8-1≤rad (v,t) ∧ rad (v,t)≤8) ↔ t≤0
    norm_num only at *
    exact (and_iff_left hhi.le).trans dist_side
  · have hm : (templateChart d).symm q∈range (RoundAnnulus.physicalMap (d+2) (shellCenter d) 9 (5/2)) := by
      rw [RoundAnnulus.physicalMap_range _ _ _ _ (by norm_num) (by norm_num)]
      exact ⟨by change 9-5/2≤rad (v,t); linarith,by change rad (v,t)≤9; linarith⟩
    obtain ⟨x,hx⟩ := hm
    have hx' : (markedRing d).map x=q := (congrArg (templateChart d) hx).trans ((templateChart d).apply_symm_apply q)
    obtain ⟨y,hy⟩ := (core_cylinder (by norm_num : 0≤(0:ℝ)) q ha.le (by linarith)).mpr hper.le
    have eq : ringOccurrence d x=coreOccurrence d y := by
      apply initial_injective
      rw [inserted_core,inserted_ring,hy,hx']
    refine ⟨x,y,eq,hx',?_⟩
    intro L hL
    rw [←inserted_core hL,←eq,inserted_ring,hx']

end ExtendibilityPaper.SectionNine.HairpinJoin
