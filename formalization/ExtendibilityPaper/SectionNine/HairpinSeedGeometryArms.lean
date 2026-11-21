import ExtendibilityPaper.SectionNine.HairpinSeedGeometry
import ExtendibilityPaper.SectionNine.TwoArms
import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportJoint
import ExtendibilityPaper.Geometry.RawFamilyParametricInterval
import ExtendibilityPaper.Geometry.TameParameterBuffer

/-! The actual two smoothly capped material arms, with their initial
and terminal cuts, fixed proximal caps, positive separation, and finite guard. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Geometry Hairpin WorkingCollar TameParameterSpace

def ordinate (r : ℝ) (i : Bool) := if i then -r else r

def lengthAt (W len t : ℝ) := Real.smoothTransition t*(len/W+2)

private theorem length_nonneg {W len : ℝ} (hW : 0<W) (hl : 0≤len) (t : ℝ) :
    0≤lengthAt W len t := mul_nonneg (Real.smoothTransition.nonneg t) (by positivity)

def placed (d : ℕ) {W len : ℝ} (r : ℝ) (hW : 0<W) (hl : 0≤len) (i : Bool) (t : ℝ) :
    SmoothDiskEmbedding (d+2) :=
  (finger d (length_nonneg hW hl t)).similarity (plane d (-W) (ordinate r i)) W hW (LinearIsometryEquiv.refl ℝ _)

theorem smooth_placed (d : ℕ) {W len : ℝ} (r : ℝ) (hW : 0<W) (hl : 0≤len) (i : Bool) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ (d+2))) (𝓡 (d+2)) ∞
      (fun z : ℝ×RoundBall.Source (d+2) => (placed d r hW hl i z.1).map z.2) := by
  let h := smooth_finger (d:=d) (Real.smoothTransition.contDiff.mul contDiff_const) (length_nonneg hW hl)
  change ContMDiff _ _ ∞ (fun z : ℝ×RoundBall.Source (d+2) => plane d (-W) (ordinate r i) + W • (finger d (length_nonneg hW hl z.1)).map z.2)
  exact contMDiff_const.add (((W • ContinuousLinearMap.id ℝ (Hairpin.Ambient d)).contDiff.contMDiff).comp h)

theorem initial_behind (d : ℕ) {W len : ℝ} (r : ℝ) (hW : 0<W) (hl : 0≤len) (i : Bool)
    {x : Hairpin.Ambient d} (hx : x∈(placed d r hW hl i 0).image) : -2*W≤x 0 ∧ x 0≤0 := by
  rw [placed,SmoothDiskEmbedding.similarity_image] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  have hh := finger_bounds (length_nonneg hW hl 0) hy
  simp only [lengthAt,Real.smoothTransition.zero_of_nonpos le_rfl,zero_mul,zero_add] at hh
  simp only [show ∀ z : Hairpin.Ambient d, LinearIsometryEquiv.refl ℝ _ z=z from fun _ => rfl,PiLp.add_apply,PiLp.smul_apply,plane_zero,smul_eq_mul]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hh.1 hW.le,mul_le_mul_of_nonneg_left hh.2.1 hW.le]

theorem transverse_band (d : ℕ) {W len : ℝ} (r : ℝ) (hW : 0<W) (hl : 0≤len) (i : Bool) (t : ℝ)
    {x : Hairpin.Ambient d} (hx : x∈(placed d r hW hl i t).image) : |x 1-ordinate r i|≤W/2 := by
  rw [placed,SmoothDiskEmbedding.similarity_image] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  have hh := (second_transverse_le d y).trans (finger_bounds _ hy).2.2
  simp only [show ∀ z : Hairpin.Ambient d, LinearIsometryEquiv.refl ℝ _ z=z from fun _ => rfl,PiLp.add_apply,PiLp.smul_apply,plane_one,smul_eq_mul,add_sub_cancel_left,abs_mul,abs_of_pos hW]
  linarith [mul_le_mul_of_nonneg_left hh hW.le]

/-- The two capped disks remain disjoint through the whole stretching motion,
with a quantitative gap independent of the final length. -/
theorem arm_separation (d : ℕ) {W len : ℝ} (r : ℝ) (hW : 0<W) (hl : 0≤len) (t : ℝ)
    {x y : Hairpin.Ambient d} (hx : x∈(placed d r hW hl false t).image)
    (hy : y∈(placed d r hW hl true t).image) : 2*r-W≤dist x y := by
  have hx' := (abs_le.mp (transverse_band d r hW hl false t hx)).1
  have hy' := (abs_le.mp (transverse_band d r hW hl true t hy)).2
  have hd : x 1-y 1≤dist x y := by
    rw [dist_eq_norm]
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x-y) 1)
  simp only [ordinate,Bool.false_eq_true,if_false,if_true] at hx' hy'
  linarith

/-- Beyond the retained terminal cut, a straight cylindrical buffer of width
one whole block precedes the distal curved cap. -/
theorem terminal_contains (d : ℕ) {W len : ℝ} (r : ℝ) (hW : 0<W) (hl : 0≤len) (i : Bool)
    (x : Hairpin.Ambient d) (hx₀ : -W≤x 0) (hxl : x 0≤len+W)
    (hrad : ‖x-plane d (x 0) (ordinate r i)‖≤W/2) : x∈(placed d r hW hl i 1).image := by
  let c := plane d (-W) (ordinate r i)
  let y := W⁻¹ • (x-c)
  have hy : c+W • y=x := by simp [y,smul_smul,hW.ne']
  have hy₀ : y 0=(x 0+W)/W := by simp [y,c,div_eq_inv_mul]
  have ht : transverse d y = W⁻¹ • (x-plane d (x 0) (ordinate r i)) := by
    simp only [transverse,y,PiLp.smul_apply,PiLp.sub_apply,c,plane_zero,smul_eq_mul,sub_neg_eq_add]
    unfold plane
    simp only [zero_smul,add_zero,smul_sub,smul_add,smul_smul,add_mul,mul_add,neg_smul,mul_neg]
    simp only [add_smul,smul_neg,smul_smul]
    abel
  rw [placed,SmoothDiskEmbedding.similarity_image]
  refine ⟨y,(finger_cylinder (length_nonneg hW hl 1) y ?_ ?_).mpr ?_,hy⟩
  · rw [hy₀]
    exact (by norm_num : -(1/2:ℝ)≤0).trans (div_nonneg (by linarith) hW.le)
  · simp only [lengthAt,Real.smoothTransition.one_of_one_le le_rfl,one_mul,hy₀]
    rw [div_le_iff₀ hW]
    field_simp
    nlinarith
  · rw [ht,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hW)]
    calc
      _ ≤ W⁻¹*(W/2) := mul_le_mul_of_nonneg_left hrad (inv_nonneg.mpr hW.le)
      _ = _ := by field_simp

/-- An actual smooth disk parameter and a single bounded physical data domain
for the pair on each compact deformation interval. -/
theorem exists_buffered_arms (d : ℕ) {W len : ℝ} (r : ℝ) (hW : 0<W) (hl : 0≤len) (a : ℝ) (ha : 0≤a) :
    ∃ R : ℝ, 0<R ∧ ∃ p : Bool → unitInterval → Point (RoundBall.boundary (d+2)) R,
      (∀ i, Continuous (p i)) ∧
      (∀ i t, (p i t).f=(placed d r hW hl i t.val).toImmersedRegion) ∧
      ∃ B : ℝ, 0<B ∧ ∀ i t, (p i t).HasDataBuffer (closedBall 0 B) a := by
  let u := RoundBall.collar (d+2) 0 1 zero_lt_one
  obtain ⟨R,hR,p,hp,hf⟩ := u.exists_uniform_tame_family (IP := (𝓡∂ 1)) zero_lt_one
    (P:=unitInterval ⊕ unitInterval)
    (fun z => MovingAnnuli.MaterialSum.merge (fun i (t:unitInterval) => (placed d r hW hl i t.val).toImmersedRegion) z)
    (fun z => by obtain ⟨i,t,rfl⟩ := MovingAnnuli.MaterialSum.tag_surj z; rw [MovingAnnuli.MaterialSum.merge_tag]; rfl)
    (by
      let φ (z : (unitInterval ⊕ unitInterval) × RoundBall.Source (d+2)) := (MovingAnnuli.MaterialSum.fold z.1,z.2)
      have hφ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ (d+2))) ((𝓡∂ 1).prod (𝓡∂ (d+2))) ∞ φ :=
        (MovingAnnuli.MaterialSum.smooth_fold.comp contMDiff_fst).prodMk contMDiff_snd
      rintro ⟨z,x⟩
      obtain ⟨i,t,rfl⟩ := MovingAnnuli.MaterialSum.tag_surj z
      apply (((smooth_placed d r hW hl i).comp
        ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd)).comp hφ).contMDiffAt.congr_of_eventuallyEq
      filter_upwards [(continuous_fst.tendsto (MovingAnnuli.MaterialSum.tag i t,x)).eventually
        (MovingAnnuli.MaterialSum.tagged_nhds i t)] with z hz
      nth_rw 1 [←hz]
      rw [MovingAnnuli.MaterialSum.merge_tag]
      rfl)
  obtain ⟨B,hB,hguard⟩ := Point.exists_uniform_dataGuard p hp ha
  refine ⟨R,hR,fun i t => p (MovingAnnuli.MaterialSum.tag i t),
    fun i => hp.comp (MovingAnnuli.MaterialSum.smooth_tag (I:=𝓡∂ 1) i).continuous,?_,
    B,hB,fun i t => hguard _⟩
  intro i t
  simpa only [MovingAnnuli.MaterialSum.merge_tag] using hf (MovingAnnuli.MaterialSum.tag i t)

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.smooth_placed,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.arm_separation,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.terminal_contains,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.exists_buffered_arms] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
