import ExtendibilityPaper.SectionNine.BridgeFrameRimContact
import ExtendibilityPaper.SectionNine.BridgeFrameCoreSheet
import ExtendibilityPaper.SectionNine.BridgeFrameRadiusProfile

/-! Both inequivalent planar contact germs arise from genuine solid radial
profiles with positive continuous widths. The cap is the half-plane below
axial height zero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame.RimContact

private theorem strict_slow : StrictMonoOn slow (Icc (0:ℝ) 1) := by
  intro a ha b hb h
  have pb : 0<b := ha.1.trans_lt h
  rcases eq_or_lt_of_le ha.1 with e|pa
  · subst a; simpa [slow] using expNegInvGlue.pos_of_pos pb
  · simp only [slow,expNegInvGlue,ite_eq_right pa.not_ge,ite_eq_right pb.not_ge]
    exact Real.exp_strictMono (neg_lt_neg (inv_lt_inv₀ pb pa |>.mpr h))

private theorem strict_fast : StrictMonoOn fast (Icc (0:ℝ) 1) := by
  intro a ha b hb h
  have cube (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : x^3∈Icc (0:ℝ) 1 := ⟨pow_nonneg hx.1 _,pow_le_one₀ hx.1 hx.2⟩
  exact strict_slow (cube a ha) (cube b hb) ((Odd.strictMono_pow (by decide : Odd 3)) h)

def widthFromEdge (H : ℝ→ℝ) (s : ℝ) := 2-invFunOn H (Icc 0 1) (min (max s 0) (H 1))

private theorem profile_geometry (H : ℝ→ℝ) (hc : Continuous H) (hh : StrictMonoOn H (Icc 0 1)) (h₀ : H 0=0) :
    Continuous (widthFromEdge H) ∧ (∀ s,0<widthFromEdge H s) ∧
      ∀ x∈Icc (0:ℝ) 1, ∀ s∈Icc 0 (H 1), 2-x≤widthFromEdge H s ↔ s≤H x := by
  let I := Icc (0:ℝ) 1
  have h0 : (0:ℝ)∈I := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ)∈I := ⟨zero_le_one,le_rfl⟩
  have img : H '' I=Icc 0 (H 1) := by rw [hc.continuousOn.image_Icc_of_monotoneOn zero_le_one hh.monotoneOn,h₀]
  have hH : 0≤H 1 := h₀ ▸ hh.monotoneOn h0 h1 zero_le_one
  let u (s : ℝ) := min (max s 0) (H 1)
  have hu (s : ℝ) : u s∈H '' I := by rw [img]; exact ⟨le_min (le_max_right ..) hH,min_le_right ..⟩
  have cu : Continuous u := (continuous_id.max continuous_const).min continuous_const
  refine ⟨continuous_const.sub ((continuousOn_compact_sheet_inverse isCompact_Icc hc.continuousOn hh.injOn).comp_continuous cu hu),?_,?_⟩
  · intro s
    have hi : invFunOn H I (u s)∈I := invFunOn_mem (hu s)
    change 0<2-invFunOn H I (u s); linarith [hi.2]
  · intro x hx s hs
    have mem : s∈H '' I := by rwa [img]
    have hh' := (surjOn_image H I).rightInvOn_invFunOn mem
    have hi : invFunOn H I s∈I := invFunOn_mem mem
    change 2-x≤2-invFunOn H I (min (max s 0) (H 1)) ↔ _
    rw [max_eq_left hs.1,min_eq_left hs.2,sub_le_sub_iff_left,←hh.le_iff_le hi hx,hh']

/-- Two members of the solid-radius class whose two-dimensional local
source boundaries have inequivalent smooth contact with the marked cap. -/
theorem solid_profiles_with_flat_edges {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SolidProfile (radiusProfile (widthFromEdge slow)) V ∧ SolidProfile (radiusProfile (widthFromEdge fast)) V ∧
      (∀ x∈Icc (0:ℝ) 1, ∀ s∈Icc 0 (slow 1), 2-x≤widthFromEdge slow s ↔ s ≤ slow x) ∧
      (∀ x∈Icc (0:ℝ) 1, ∀ s∈Icc 0 (fast 1), 2-x≤widthFromEdge fast s ↔ s ≤ fast x) := by
  obtain ⟨sc,sp,sa⟩ := profile_geometry _ smooth_slow.continuous strict_slow expNegInvGlue.zero
  obtain ⟨fc,fp,fa⟩ := profile_geometry _ smooth_fast.continuous strict_fast (by simp [fast])
  exact ⟨solid_radius_profile _ sc.continuousOn (fun s _ => sp s),solid_radius_profile _ fc.continuousOn (fun s _ => fp s),sa,fa⟩

end ExtendibilityPaper.SectionNine.BridgeFrame.RimContact
