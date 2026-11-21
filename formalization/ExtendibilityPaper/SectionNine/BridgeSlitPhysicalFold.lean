import ExtendibilityPaper.SectionNine.BridgeSlitRimAmbient
import ExtendibilityPaper.SectionNine.BridgeThreeDiskReferenceRegular

/-! The reference fold at a rim in the original ambient space. The
transverse unit direction of a meridian is preserved by the fold. The two
sheets therefore unfold to the two sides of an ordinary ambient coordinate
chart, including its equator. -/
noncomputable section
open Set Metric Function Topology
open scoped InnerProductSpace ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSlitRim
open BridgeSpine.ThreeDiskReference
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {p : V}

def splitAxis (p v : V) : ℝ × V := (⟪p,v⟫_ℝ,perp p v)
def joinAxis (p : V) (z : ℝ × V) : V := z.1 • p + z.2

theorem join_split (v : V) : joinAxis p (splitAxis p v) = v := by
  simpa only [joinAxis,splitAxis,add_comm] using perp_add (p:=p) v

theorem split_join (hp : ‖p‖ = 1) {z : ℝ × V} (hz : ⟪p,z.2⟫_ℝ = 0) :
    splitAxis p (joinAxis p z) = z := by
  have axis : ⟪p,joinAxis p z⟫_ℝ = z.1 := by
    simp [joinAxis,inner_add_right,real_inner_smul_right,hz,hp]
  refine Prod.ext axis ?_
  change joinAxis p z - ⟪p,joinAxis p z⟫_ℝ • p = _
  rw [axis,joinAxis]
  abel

private theorem read_perpendicular (hp : ‖p‖ = 1) (v : V) :
    ⟪p,(ambientRead (splitAxis p v)).2⟫_ℝ = 0 := by
  change ⟪p,_ • perp p v⟫_ℝ = _
  rw [real_inner_smul_right,inner_perp hp,mul_zero]

private theorem write_perpendicular (hp : ‖p‖ = 1) (v : V) :
    ⟪p,(ambientWrite (splitAxis p v)).2⟫_ℝ = 0 := by
  change ⟪p,_ • perp p v⟫_ℝ = _
  rw [real_inner_smul_right,inner_perp hp,mul_zero]

private theorem contDiff_splitAxis : ContDiff ℝ ∞ (splitAxis p) := by
  have inner : ContDiff ℝ ∞ (fun v : V => ⟪p,v⟫_ℝ) := contDiff_const.inner ℝ contDiff_id
  exact inner.prodMk (contDiff_id.sub (inner.smul contDiff_const))
private theorem contDiff_joinAxis : ContDiff ℝ ∞ (joinAxis p) := by unfold joinAxis; fun_prop

/-- Ordinary coordinates of the uncut reference ball at its equatorial rim. -/
def physicalChart (hp : ‖p‖=1) : OpenPartialHomeomorph V V where
  toFun v := joinAxis p (ambientRead (splitAxis p v))
  invFun v := joinAxis p (ambientWrite (splitAxis p v))
  source := splitAxis p ⁻¹' readDomain
  target := splitAxis p ⁻¹' writeDomain
  open_source := isOpen_readDomain.preimage contDiff_splitAxis.continuous
  open_target := isOpen_writeDomain.preimage contDiff_splitAxis.continuous
  map_source' v hv := by
    change splitAxis p (joinAxis p _) ∈ writeDomain
    rw [split_join hp (read_perpendicular hp v)]
    exact ambientChart.map_source hv
  map_target' v hv := by
    change splitAxis p (joinAxis p _) ∈ readDomain
    rw [split_join hp (write_perpendicular hp v)]
    exact ambientChart.map_target hv
  left_inv' v hv := by
    rw [split_join hp (read_perpendicular hp v),write_read hv.1 hv.2,join_split]
  right_inv' v hv := by
    rw [split_join hp (write_perpendicular hp v),read_write hv.1 hv.2,join_split]
  continuousOn_toFun v hv := (contDiff_joinAxis.continuous.continuousAt.comp
    ((smooth_ambientRead hv.1).continuousAt.comp contDiff_splitAxis.continuous.continuousAt)).continuousWithinAt
  continuousOn_invFun v hv := (contDiff_joinAxis.continuous.continuousAt.comp
    ((smooth_ambientWrite hv.1).continuousAt.comp contDiff_splitAxis.continuous.continuousAt)).continuousWithinAt

theorem smooth_physicalChart (hp : ‖p‖=1) {v : V} (hv : v ∈ (physicalChart hp).source) :
    ContDiffAt ℝ ∞ (physicalChart hp) v :=
  contDiff_joinAxis.contDiffAt.comp _ ((smooth_ambientRead hv.1).comp v contDiff_splitAxis.contDiffAt)

theorem smooth_physicalChart_symm (hp : ‖p‖=1) {v : V} (hv : v ∈ (physicalChart hp).target) :
    ContDiffAt ℝ ∞ (physicalChart hp).symm v :=
  contDiff_joinAxis.contDiffAt.comp _ ((smooth_ambientWrite hv.1).comp v contDiff_splitAxis.contDiffAt)

theorem physicalChart_rim (hp : ‖p‖=1) {v : V} (hv : v ∈ rim p) :
    v ∈ (physicalChart hp).source ∧ physicalChart hp v = v := by
  have h : perp p v = v := by simp [perp,hv.2]
  have unit : ‖(splitAxis p v).2‖=1 := by change ‖perp p v‖=1; rw [h,hv.1]
  exact ⟨rim_mem_chart hv.2 unit,(congrArg (joinAxis p) (read_at_rim hv.2 unit)).trans (join_split v)⟩

def direction (p v : V) : V := ‖perp p v‖⁻¹ • perp p v

/-- Folding preserves the tangential label wherever the direction is used. -/
theorem direction_fold (hp : ‖p‖=1) {v : V} (hv : v∈halfBall p) :
    direction p (fold p v) = direction p v := by
  have d : 0 < foldDen p v := zero_lt_one.trans_le (one_le_foldDen hp hv)
  have pos : 0 < (4*(1+‖v‖^2)/foldDen p v) := by positivity
  unfold direction
  rw [perp_fold hp,norm_smul,Real.norm_of_nonneg pos.le,(mul_inv_rev _ _),smul_smul]
  rw [mul_assoc,inv_mul_cancel₀ pos.ne',mul_one]

/-- Place the square-root normal coordinates and their tangential label
back in the ambient Euclidean space. -/
def place (p θ : V) (z : Half) : V := z.1 • p + (1+z.2.val) • θ

theorem folded_reference_rim_coordinates (hp : ‖p‖=1) {v : V} (hv : v∈halfBall p) :
    let w := profile p (fold p v)
    ∃ z : Half, z.1 = -(cayley w).im ∧ z.2.val = -(cayley w).re ∧
      place p (direction p (fold p v)) (chart (Quot.mk Glue (.inl z))) = physicalChart hp v ∧
      place p (direction p (fold p v)) (chart (Quot.mk Glue (.inr z))) = mirror p (physicalChart hp v) := by
  obtain ⟨z,s,t,left,right⟩ := reference_halfBall_chart hp hv
  have coord : ∀ (x : Half), (x.1,x.2.val) = meridian (profile p v) →
      place p (direction p v) x = physicalChart hp v := by
    intro x h
    have h₁ := congrArg (fun y : ℝ × ℝ => y.1) h
    have h₂ := congrArg (fun y : ℝ × ℝ => y.2) h
    change x.1 • p + (1+x.2.val) • (‖perp p v‖⁻¹ • perp p v) =
      (meridian (profile p v)).1 • p + ((1+(meridian (profile p v)).2)/‖perp p v‖) • perp p v
    simpa only [smul_smul,div_eq_mul_inv] using congrArg₂ (fun a b : ℝ =>
      a • p + ((1+b)*‖perp p v‖⁻¹) • perp p v) h₁ h₂
  rw [direction_fold hp hv]
  refine ⟨z,s,t,coord _ left,?_⟩
  rw [← coord _ left]
  have x := (congrArg (fun y : ℝ × ℝ => y.1) right).trans
    (congrArg Neg.neg (congrArg (fun y : ℝ × ℝ => y.1) left).symm)
  have y := (congrArg (fun y : ℝ × ℝ => y.2) right).trans
    (congrArg (fun y : ℝ × ℝ => y.2) left).symm
  have ortho : ⟪p,direction p v⟫_ℝ = 0 := by simp [direction,real_inner_smul_right,inner_perp hp]
  unfold place mirror
  simp only [inner_add_right,real_inner_smul_right,ortho,mul_zero,add_zero,real_inner_self_eq_norm_sq,hp,one_pow,mul_one]
  change (chart _).1 • p + (1+(chart _).2.val) • direction p v = _
  rw [show (chart (Quot.mk Glue (.inr z))).1 = -(chart (Quot.mk Glue (.inl z))).1 from x,
      show (chart (Quot.mk Glue (.inr z))).2.val = (chart (Quot.mk Glue (.inl z))).2.val from y]
  module

end ExtendibilityPaper.SectionNine.BridgeSlitRim

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSlitRim.folded_reference_rim_coordinates,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.physicalChart_rim,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.smooth_physicalChart,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.smooth_physicalChart_symm] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
