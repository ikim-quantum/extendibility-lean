import ExtendibilityPaper.SectionNine.BridgeAttachmentDiagramNeighborhoodGluing
import ExtendibilityPaper.SectionNine.BridgeThreeDiskReference

/-! The attaching diagram of the reference three-disk attachment.

The axis is the base point of the unit sphere. The label of both end faces
and of the far face of the middle disk is the stereographic chart of the
closed hemisphere away from the axis, `stdCap (-pole) 0`. It is an open face
chart on the whole parameter space. The label of the near face of the middle
disk is this chart followed by the transition `fold ∘ sigma` of the round
reference. The transition is defined on the ambient space and preserves the
unit sphere only on a part of it, so the near label is normalized to the
sphere. It is an open face chart on the open set of parameters whose back
label has height less than `4/5` over the axis. On that set the
normalization does nothing.

The four closed attaching maps are the restrictions of these charts to the
closed unit disk. They are smooth injective immersions, rim included, and
the two faces of the middle disk are disjoint. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
variable {m : ℕ}
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)

/-- A standard cap parametrization is an open face chart on the whole
parameter space. -/
theorem stdCap_openFaceChart (q : S) {a : ℝ} (lo : -1 < a) (hi : a < 1) :
    OpenFaceChartOn (stdCap q a) univ := by
  have pos := capRadius_pos lo hi
  have tgt (y : E) : y ∈ (chartAt E q).target := chart_target q ▸ mem_univ y
  have whole : ContMDiffOn (𝓡 m) (𝓡 m) ∞ (chartAt E q).symm (chartAt E q).target :=
    contMDiffOn_chart_symm
  have scale : ContMDiff (𝓡 m) (𝓡 m) ∞ (fun x : E => capRadius a • x) :=
    (contDiff_const_smul (capRadius a)).contMDiff
  have sF : ContMDiff (𝓡 m) (𝓡 m) ∞ (stdCap q a) :=
    whole.comp_contMDiff scale (fun x => tgt _)
  have back (x : E) : (capRadius a)⁻¹ • chartAt E q (stdCap q a x) = x := by
    change (capRadius a)⁻¹ • chartAt E q ((chartAt E q).symm (capRadius a • x)) = x
    rw [(chartAt E q).right_inv (tgt _),smul_smul,inv_mul_cancel₀ pos.ne',one_smul]
  refine ⟨isOpen_univ,subset_univ _,sF.contMDiffOn,?_,?_⟩
  · intro x _ y _ eq
    rw [←back x,←back y,eq]
  · intro x _
    have hF : MDifferentiableAt (𝓡 m) (𝓡 m) (stdCap q a) x :=
      sF.contMDiffAt.mdifferentiableAt (by simp)
    have src : stdCap q a x ∈ (chartAt E q).source := (chartAt E q).map_target (tgt _)
    have he : ContMDiffAt (𝓡 m) (𝓡 m) ∞ (chartAt E q) (stdCap q a x) :=
      (contMDiffOn_chart (I:=𝓡 m) (n:=∞) (x:=q)).contMDiffAt
        ((chartAt E q).open_source.mem_nhds src)
    have hs : ContMDiffAt (𝓡 m) (𝓡 m) ∞ (fun y : E => (capRadius a)⁻¹ • y)
        (chartAt E q (stdCap q a x)) :=
      (contDiff_const_smul (capRadius a)⁻¹).contMDiff.contMDiffAt
    have hG : MDifferentiableAt (𝓡 m) (𝓡 m)
        ((fun y : E => (capRadius a)⁻¹ • y) ∘ chartAt E q) (stdCap q a x) :=
      (hs.comp _ he).mdifferentiableAt (by simp)
    have comp := mfderiv_comp x hG hF
    have ev : ((fun y : E => (capRadius a)⁻¹ • y) ∘ chartAt E q) ∘ stdCap q a = id :=
      funext back
    rw [ev,mfderiv_id] at comp
    have left : LeftInverse
        (mfderiv (𝓡 m) (𝓡 m) ((fun y : E => (capRadius a)⁻¹ • y) ∘ chartAt E q) (stdCap q a x))
        (mfderiv (𝓡 m) (𝓡 m) (stdCap q a) x) :=
      fun v => (DFunLike.congr_fun comp v).symm
    exact left.injective

/-- An open face chart followed by an ambient map which is smooth and
regular along the chart, has unit norm there and is injective on it, and
then normalized to the sphere, is an open face chart. -/
theorem OpenFaceChartOn.normalized_comp {F : E → S} {U W : Set E} (c : OpenFaceChartOn F U)
    (hW : IsOpen W) (sub : W ⊆ U) (disk : closedBall (0:E) 1 ⊆ W) {T : V → V}
    (smooth : ∀ x ∈ W, ContDiffAt ℝ ∞ T (F x).val)
    (regular : ∀ x ∈ W, RegularAt T (F x).val)
    (unit : ∀ x ∈ W, ‖T (F x).val‖ = 1)
    (inj : InjOn (fun x => T (F x).val) W) :
    OpenFaceChartOn (fun x => unitDirection (T (F x).val)) W := by
  have val {x : E} (hx : x ∈ W) : (unitDirection (T (F x).val) : V) = T (F x).val := by
    have ne : T (F x).val ≠ 0 := by
      intro h
      have := unit x hx
      rw [h,norm_zero] at this
      norm_num at this
    rw [unitDirection_val ne,unit x hx,inv_one,one_smul]
  have sF {x : E} (hx : x ∈ W) : ContMDiffAt (𝓡 m) (𝓡 m) ∞ F x :=
    c.smooth.contMDiffAt (c.isOpen.mem_nhds (sub hx))
  have sι {x : E} (hx : x ∈ W) : ContMDiffAt (𝓡 m) (𝓡 (m+1)) ∞ (fun y => (F y : V)) x :=
    (RoundBall.contMDiff_boundary_coe (m+1)).contMDiffAt.comp x (sF hx)
  have sT {x : E} (hx : x ∈ W) : ContMDiffAt (𝓡 m) (𝓡 (m+1)) ∞ (fun y => T (F y).val) x :=
    (smooth x hx).contMDiffAt.comp x (sι hx)
  have sN {x : E} (hx : x ∈ W) :
      ContMDiffAt (𝓡 m) (𝓡 m) ∞ (fun y => unitDirection (T (F y).val)) x := by
    have ne : T (F x).val ≠ 0 := by
      intro h
      have := unit x hx
      rw [h,norm_zero] at this
      norm_num at this
    exact (smooth_unitDirection ne).comp x (sT hx)
  refine ⟨hW,disk,fun x hx => (sN hx).contMDiffWithinAt,?_,?_⟩
  · intro x hx y hy eq
    apply inj hx hy
    change T (F x).val = T (F y).val
    rw [←val hx,←val hy]
    exact congrArg Subtype.val eq
  · intro x hx
    rw [injective_iff_map_eq_zero]
    intro v hv
    -- The ambient value of the normalized map is the ambient map along the chart.
    have ev : (fun y => ((unitDirection (T (F y).val) : S) : V)) =ᶠ[𝓝 x]
        fun y => T (F y).val :=
      (hW.eventually_mem hx).mono fun y hy => val hy
    have dι : MDifferentiableAt (𝓡 m) (𝓡 (m+1)) (fun n : S => (n : V))
        (unitDirection (T (F x).val)) :=
      (RoundBall.contMDiff_boundary_coe (m+1)).contMDiffAt.mdifferentiableAt (by simp)
    have dN : MDifferentiableAt (𝓡 m) (𝓡 m) (fun y => unitDirection (T (F y).val)) x :=
      (sN hx).mdifferentiableAt (by simp)
    have left := mfderiv_comp x dι dN
    have dT : MDifferentiableAt (𝓡 (m+1)) (𝓡 (m+1)) T (F x).val :=
      (smooth x hx).contMDiffAt.mdifferentiableAt (by simp)
    have dι' : MDifferentiableAt (𝓡 m) (𝓡 (m+1)) (fun n : S => (n : V)) (F x) :=
      (RoundBall.contMDiff_boundary_coe (m+1)).contMDiffAt.mdifferentiableAt (by simp)
    have dF : MDifferentiableAt (𝓡 m) (𝓡 m) F x := (sF hx).mdifferentiableAt (by simp)
    have dιF : MDifferentiableAt (𝓡 m) (𝓡 (m+1)) ((fun n : S => (n : V)) ∘ F) x :=
      dι'.comp x dF
    have right := mfderiv_comp x dT dιF
    have inner := mfderiv_comp x dι' dF
    have same : mfderiv (𝓡 m) (𝓡 (m+1)) ((fun n : S => (n : V)) ∘
        fun y => unitDirection (T (F y).val)) x =
        mfderiv (𝓡 m) (𝓡 (m+1)) (T ∘ (fun n : S => (n : V)) ∘ F) x :=
      Filter.EventuallyEq.mfderiv_eq ev
    have zero : mfderiv (𝓡 m) (𝓡 (m+1)) (T ∘ (fun n : S => (n : V)) ∘ F) x v = 0 := by
      rw [←same,left]
      change mfderiv (𝓡 m) (𝓡 (m+1)) (fun n : S => (n : V)) (unitDirection (T (F x).val))
        (mfderiv (𝓡 m) (𝓡 m) (fun y => unitDirection (T (F y).val)) x v) = 0
      rw [hv,map_zero]
    rw [right,inner] at zero
    change mfderiv (𝓡 (m+1)) (𝓡 (m+1)) T (F x).val
      (mfderiv (𝓡 m) (𝓡 (m+1)) (fun n : S => (n : V)) (F x)
        (mfderiv (𝓡 m) (𝓡 m) F x v)) = 0 at zero
    rw [mfderiv_eq_fderiv] at zero
    have z₁ := (injective_iff_map_eq_zero _).mp (regular x hx).injective_fderiv _ zero
    have z₂ := (injective_iff_map_eq_zero _).mp
      (RoundBall.boundary_coe_derivative_injective (d:=m+1) (F x)) _ z₁
    exact (injective_iff_map_eq_zero _).mp (c.regular x (sub hx)) _ z₂

/-! The reference charts. -/

/-- The axis of the reference. -/
def refPole (m : ℕ) : RoundBall.Boundary (m+1) := RoundBall.boundaryBasepoint (m+1)

theorem norm_refPole : ‖(refPole m : V)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (refPole m).property

/-- The label of the closed hemisphere away from the axis. -/
def backChart (m : ℕ) : Ambient m → RoundBall.Boundary (m+1) := stdCap (-refPole m) 0

theorem backChart_openFaceChart : OpenFaceChartOn (backChart m) univ :=
  stdCap_openFaceChart (-refPole m) (by norm_num) (by norm_num)

theorem norm_backChart (x : E) : ‖(backChart m x : V)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (backChart m x).property

/-- The closed unit disk labels exactly the back hemisphere. -/
theorem backChart_image :
    (fun x => (backChart m x : V)) '' closedBall (0:E) 1 = backHemisphere (refPole m : V) := by
  have img := stdCap_image (-refPole m) (a:=0) (by norm_num) (by norm_num)
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩
    have mem : backChart m x ∈ stdCap (-refPole m) 0 '' closedBall (0:E) 1 := ⟨x,hx,rfl⟩
    rw [img] at mem
    change 0 ≤ ⟪-(refPole m : V),(backChart m x : V)⟫_ℝ at mem
    rw [inner_neg_left] at mem
    exact ⟨norm_backChart x,by linarith⟩
  · rintro ⟨n,u⟩
    have mem : (⟨w,mem_sphere_zero_iff_norm.mpr n⟩ : S) ∈
        stdCap (-refPole m) 0 '' closedBall (0:E) 1 := by
      rw [img]
      change 0 ≤ ⟪-(refPole m : V),w⟫_ℝ
      rw [inner_neg_left]
      linarith
    obtain ⟨x,hx,eq⟩ := mem
    exact ⟨x,hx,congrArg Subtype.val eq⟩

theorem backChart_mem {x : E} (hx : x ∈ closedBall (0:E) 1) :
    (backChart m x : V) ∈ backHemisphere (refPole m : V) :=
  backChart_image (m:=m) ▸ mem_image_of_mem _ hx

/-- The parameters on which the near label is a chart. -/
def nearDomain (m : ℕ) : Set (Ambient m) :=
  {x | ⟪(refPole m : Ambient (m+1)),(backChart m x : Ambient (m+1))⟫_ℝ < 4/5}

theorem isOpen_nearDomain : IsOpen (nearDomain m) := by
  have cont : Continuous fun x : E => (backChart m x : V) :=
    continuous_subtype_val.comp
      (contMDiffOn_univ.mp (backChart_openFaceChart (m:=m)).smooth).continuous
  exact isOpen_lt (continuous_const.inner cont) continuous_const

theorem closedBall_subset_nearDomain : closedBall (0:E) 1 ⊆ nearDomain m := fun x hx => by
  have := (backChart_mem hx).2
  change ⟪(refPole m : V),(backChart m x : V)⟫_ℝ < 4/5
  linarith

/-- The label of the near face of the middle disk: the back label followed
by the transition, normalized to the sphere. -/
def nearChart (m : ℕ) (x : Ambient m) : RoundBall.Boundary (m+1) :=
  unitDirection (transition (refPole m : Ambient (m+1)) (backChart m x : Ambient (m+1)))

theorem nearChart_openFaceChart : OpenFaceChartOn (nearChart m) (nearDomain m) := by
  refine (backChart_openFaceChart (m:=m)).normalized_comp isOpen_nearDomain (subset_univ _)
    closedBall_subset_nearDomain
    (fun x hx => contDiffAt_transition norm_refPole (norm_backChart x) hx)
    (fun x hx => transition_regularAt norm_refPole (norm_backChart x) hx)
    (fun x hx => norm_transition norm_refPole (norm_backChart x) (le_of_lt hx)) ?_
  intro x hx y hy eq
  have ev := transition_injOn (norm_refPole (m:=m))
    (show (backChart m x : V) ∈ {w : V | ‖w‖ = 1 ∧ ⟪(refPole m : V),w⟫_ℝ ≤ 4/5} from
      ⟨norm_backChart x,le_of_lt hx⟩)
    (show (backChart m y : V) ∈ {w : V | ‖w‖ = 1 ∧ ⟪(refPole m : V),w⟫_ℝ ≤ 4/5} from
      ⟨norm_backChart y,le_of_lt hy⟩) eq
  exact (backChart_openFaceChart (m:=m)).injOn (mem_univ x) (mem_univ y) (Subtype.ext ev)

/-- On its domain the near label is the transition of the back label. -/
theorem nearChart_val {x : E} (hx : x ∈ nearDomain m) :
    (nearChart m x : V) = transition (refPole m : V) (backChart m x : V) := by
  have unit := norm_transition (norm_refPole (m:=m)) (norm_backChart x) (le_of_lt hx)
  have ne : transition (refPole m : V) (backChart m x : V) ≠ 0 := by
    intro h
    rw [h,norm_zero] at unit
    norm_num at unit
  rw [nearChart,unitDirection_val ne,unit,inv_one,one_smul]

/-- The open face charts of the middle disk of the reference: the near
label for `false` and the back label for `true`. -/
def refMiddleChart (m : ℕ) (i : Bool) : Ambient m → RoundBall.Boundary (m+1) :=
  bif i then backChart m else nearChart m

/-- The open face charts of the two ends of the reference. -/
def refEndChart (m : ℕ) (_ : Bool) : Ambient m → RoundBall.Boundary (m+1) := backChart m

theorem refMiddleChart_openFaceChart (i : Bool) : ∃ U, OpenFaceChartOn (refMiddleChart m i) U := by
  cases i
  · exact ⟨_,nearChart_openFaceChart⟩
  · exact ⟨_,backChart_openFaceChart⟩

theorem refEndChart_openFaceChart (i : Bool) : ∃ U, OpenFaceChartOn (refEndChart m i) U :=
  ⟨_,backChart_openFaceChart⟩

/-- The closed attaching maps of the middle disk of the reference. -/
def refMiddle (m : ℕ) (i : Bool) (x : RoundBall.Source m) : RoundBall.Boundary (m+1) :=
  refMiddleChart m i x.val

/-- The closed attaching maps of the two ends of the reference. -/
def refEnd (m : ℕ) (i : Bool) (x : RoundBall.Source m) : RoundBall.Boundary (m+1) :=
  refEndChart m i x.val

theorem refMiddle_true (x : RoundBall.Source m) : refMiddle m true x = backChart m x.val := rfl

theorem refEnd_apply (i : Bool) (x : RoundBall.Source m) : refEnd m i x = backChart m x.val := rfl

theorem refMiddle_false_val (x : RoundBall.Source m) :
    (refMiddle m false x : V) = transition (refPole m : V) (backChart m x.val : V) :=
  nearChart_val (closedBall_subset_nearDomain x.property)

section Closed
variable [NeZero m]

/-- The restriction of an open face chart to the closed unit disk is a
closed attaching disk. -/
theorem OpenFaceChartOn.closed_data {F : E → S} {U : Set E} (c : OpenFaceChartOn F U) :
    ContMDiff (𝓡∂ m) (𝓡 m) ∞ (fun x : RoundBall.Source m => F x.val) ∧
      Injective (fun x : RoundBall.Source m => F x.val) ∧
      ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (fun x : RoundBall.Source m => F x.val) x) := by
  have eq : closedFace F 1 = fun x : RoundBall.Source m => F x.val := by
    funext x
    rw [closedFace_apply,one_smul]
  have data := c.closedFace_data one_pos c.disk
  rw [eq] at data
  exact data

/-- The closed attaching maps of the middle disk of the reference are
smooth injective immersions. -/
theorem refMiddle_data (i : Bool) :
    ContMDiff (𝓡∂ m) (𝓡 m) ∞ (refMiddle m i) ∧ Injective (refMiddle m i) ∧
      ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (refMiddle m i) x) := by
  obtain ⟨U,c⟩ := refMiddleChart_openFaceChart (m:=m) i
  exact c.closed_data

/-- The closed attaching maps of the ends of the reference are smooth
injective immersions. -/
theorem refEnd_data (i : Bool) :
    ContMDiff (𝓡∂ m) (𝓡 m) ∞ (refEnd m i) ∧ Injective (refEnd m i) ∧
      ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (refEnd m i) x) :=
  (backChart_openFaceChart (m:=m)).closed_data

end Closed

/-- The two faces of the middle disk of the reference are disjoint. -/
theorem refMiddleChart_disjoint :
    Disjoint (refMiddleChart m false '' closedBall (0:E) 1)
      (refMiddleChart m true '' closedBall (0:E) 1) := by
  rw [disjoint_left]
  rintro n ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  have near : (refMiddleChart m false x : V) ∈
      transition (refPole m : V) '' backHemisphere (refPole m : V) :=
    ⟨_,backChart_mem hx,(nearChart_val (closedBall_subset_nearDomain hx)).symm⟩
  have far : (refMiddleChart m false x : V) ∈ backHemisphere (refPole m : V) := by
    rw [←eq]
    exact backChart_mem hy
  exact disjoint_left.mp (attaching_disks_disjoint (norm_refPole (m:=m))) near far

theorem refMiddle_disjoint : Disjoint (range (refMiddle m false)) (range (refMiddle m true)) := by
  refine (refMiddleChart_disjoint (m:=m)).mono ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact ⟨x.val,x.property,rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨x.val,x.property,rfl⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
