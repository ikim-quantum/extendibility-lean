import ExtendibilityPaper.SectionNine.BridgeNearMiddleCollarChart
import ExtendibilityPaper.SectionNine.BridgeReferenceFaceCharts
import ExtendibilityPaper.SectionNine.BridgeCapCollarSewing
import ExtendibilityPaper.SectionNine.BridgeCapCollarGermExtension

/-! The transverse coordinate of the middle disk at the near face of the
reference.

The near face of the middle disk is labelled by `nearChart`, the back label
followed by the transition `fold ∘ sigma`. The radial product of the middle
ball at that face is

  `b (t,x) = (1 - t) • nearChart x`,

and the product in which the near end is the uncut ball is

  `a (t,x) = transition ((1 - t) • backChart x)`.

They agree on `t = 0` and nowhere else in general: the transition does not
commute with the radial dilations. Here one diffeomorphism `J` of the
ambient space is constructed with `J (b q) = a q` for all `q` in an open
neighborhood of the whole closed face `{0} × closedBall 0 1`, so a little
beyond the rim as well. It maps the closed unit ball onto itself, fixes the
unit sphere pointwise and is the identity off any prescribed open
neighborhood of the near face. In particular it is the identity on an open
neighborhood of the back hemisphere, the other attaching disk of the middle
ball.

Nothing is supplied. Both radial products are charts of the ambient space.
The transition from `a` to `b` fixes the zero section, and its normal
derivative is positive because the transition maps the ball into the ball
near the back hemisphere. The collar germ extension then gives a compactly
supported diffeomorphism of the flat collar, which is transplanted to the
ambient space through `b`.

The first statement is for two arbitrary open face charts related by an
ambient chart. The reference is its instance for the chart of
`near_face_chart`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
variable {m : ℕ}
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m
local notation "V" => Ambient (m+1)

private theorem chart_derivative_inj (e : OpenPartialHomeomorph P P)
    (se : ContDiffOn ℝ ∞ e e.source) (si : ContDiffOn ℝ ∞ e.symm e.target)
    {p : P} (hp : p ∈ e.source) : Injective (fderiv ℝ e p) := by
  have forward := (se.contDiffAt (e.open_source.mem_nhds hp)).differentiableAt (by simp)
  have back := (si.contDiffAt (e.open_target.mem_nhds (e.map_source hp))).differentiableAt
    (by simp)
  have idNear : e.symm ∘ e =ᶠ[𝓝 p] id :=
    mem_of_superset (e.open_source.mem_nhds hp) (fun _ h => e.left_inv h)
  have D := (back.hasFDerivAt.comp p forward.hasFDerivAt).unique
    ((hasFDerivAt_id p).congr_of_eventuallyEq idNear)
  intro v w eq
  have action (z : P) := congrArg (fun L : P →L[ℝ] P => L z) D
  exact (action v).symm.trans ((congrArg (fderiv ℝ e.symm (e p)) eq).trans (action w))

/-- A map fixing the zero section near a point of it, regular there, and
not leaving the nonnegative side along the normal ray, has positive normal
derivative. -/
private theorem collar_normal_pos {C : P → P} {U : Set P} (op : IsOpen U)
    (plane : ∀ x, (0,x) ∈ U → C (0,x) = (0,x)) (x : E) (hx : (0,x) ∈ U)
    (side : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ (C (t,x)).1)
    (sm : DifferentiableAt ℝ C (0,x)) (inj : Injective (fderiv ℝ C (0,x))) :
    0 < ((fderiv ℝ C (0,x)) (1,0)).1 := by
  let L := fderiv ℝ C (0,x)
  have tangent (v : E) : L (0,v) = (0,v) := by
    let ι (y : E) : P := (0,y)
    have hi : HasFDerivAt ι (ContinuousLinearMap.inr ℝ ℝ E) x := hasFDerivAt_prodMk_right 0 x
    have eqNear : C ∘ ι =ᶠ[𝓝 x] ι :=
      ((continuous_const.prodMk continuous_id).continuousAt.eventually (op.mem_nhds hx)).mono
        (fun y h => plane y h)
    exact congrArg (fun D : E →L[ℝ] P => D v)
      ((sm.hasFDerivAt.comp x hi).unique (hi.congr_of_eventuallyEq eqNear))
  have pos : 0 ≤ (L (1,0)).1 := by
    have ray : HasDerivAt (fun t : ℝ => (t,x)) ((1,0) : P) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const _ _)
    have der := sm.hasFDerivAt.fst.comp_hasDerivAt (0:ℝ) ray
    apply ge_of_tendsto der.tendsto_slope_zero_right
    filter_upwards [side,self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with t ht pt
    simp only [comp_apply,zero_add,plane x hx,sub_zero,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr pt.le) ht
  apply lt_of_le_of_ne pos
  intro zero
  have eq : L (1,0) = L (0,(L (1,0)).2) := by
    rw [tangent]
    exact Prod.ext zero.symm rfl
  exact one_ne_zero (congrArg Prod.fst (inj eq))

/-- The correction of the radial collar of a face chart.

`F` and `H` are open face charts and `e` is an ambient smooth chart with
`H = e ∘ F`, defined along the closed face of `F` and mapping the ball into
the ball near it. Then the radial collar `(1 - t) • H x` and the product
`e ((1 - t) • F x)` differ by one diffeomorphism `J` of the ambient space
on an open neighborhood of the whole closed face. `J` maps the closed unit
ball onto itself, fixes the unit sphere pointwise and is the identity off
the prescribed open neighborhood `N` of the closed face of `H`. -/
theorem exists_face_collar_correction {F H : E → S} {UF UH : Set E}
    (cF : OpenFaceChartOn F UF) (cH : OpenFaceChartOn H UH)
    (e : OpenPartialHomeomorph V V) (se : ContDiffOn ℝ ∞ e e.source)
    (sie : ContDiffOn ℝ ∞ e.symm e.target)
    (inside : ∀ x ∈ closedBall (0:E) 1, (F x : V) ∈ e.source)
    (agree : ∀ x ∈ UH, (H x : V) = e (F x : V))
    (inward : ∀ x ∈ closedBall (0:E) 1, ∀ᶠ v in 𝓝 (F x : V), ‖v‖ ≤ 1 → ‖e v‖ ≤ 1)
    {N : Set V} (hN : IsOpen N) (face : ∀ x ∈ closedBall (0:E) 1, (H x : V) ∈ N) :
    ∃ J : V ≃ₘ[ℝ] V, J '' closedBall 0 1 = closedBall 0 1 ∧ (∀ z, ‖z‖ = 1 → J z = z) ∧
      (∀ z ∉ N, J z = z) ∧
      ∃ W : Set P, IsOpen W ∧ {0} ×ˢ closedBall (0:E) 1 ⊆ W ∧
        ∀ q ∈ W, |q.1| < 1 ∧ q.2 ∈ UF ∧ q.2 ∈ UH ∧ outerCollar F q ∈ e.source ∧
          J (outerCollar H q) = e (outerCollar F q) := by
  obtain ⟨β,βsrc,βeq,sβ,siβ⟩ := cF.exists_outerCollar_chart
  obtain ⟨b,bsrc,beq,sb,sib⟩ := cH.exists_outerCollar_chart
  have memβ {q : P} : q ∈ β.source ↔ |q.1| < 1 ∧ q.2 ∈ UF := by rw [βsrc]; rfl
  have memb {q : P} : q ∈ b.source ↔ |q.1| < 1 ∧ q.2 ∈ UH := by rw [bsrc]; rfl
  let a := β.trans e
  have aeq (q : P) : a q = e (outerCollar F q) := congrArg e (βeq q)
  have sa : ContDiffOn ℝ ∞ a a.source := se.comp (sβ.mono (fun _ h => h.1)) (fun _ h => h.2)
  have sia : ContDiffOn ℝ ∞ a.symm a.target :=
    siβ.comp (sie.mono (fun _ h => h.1)) (fun _ h => h.2)
  -- the two collars agree on the zero section
  have zero (x : E) (hx : x ∈ UH) : a (0,x) = b (0,x) := by
    rw [aeq,beq,outerCollar_zero,outerCollar_zero,agree x hx]
  have normb {q : P} (hq : q ∈ b.source) : ‖b q‖ = 1-q.1 := by
    rw [beq]
    exact norm_outerCollar H (abs_lt.mp (memb.mp hq).1).2.le
  have sideb (q : P) (hq : q ∈ b.source) : ‖b q‖ < 1 ↔ 0 < q.1 := by
    rw [normb hq]
    constructor <;> intro h <;> linarith
  -- the transition between the collars
  let C := a.trans b.symm
  let U := C.source ∩ b.source
  have sC : ContDiffOn ℝ ∞ C C.source := sib.comp (sa.mono (fun _ h => h.1)) (fun _ h => h.2)
  have iC : ContDiffOn ℝ ∞ C.symm C.target :=
    sia.comp (sb.mono (fun _ h => h.1)) (fun _ h => h.2)
  have opU : IsOpen U := C.open_source.inter b.open_source
  have cover : ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ U := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have t0 : t = 0 := mem_singleton_iff.mp ht
    subst t
    have hb : ((0:ℝ),x) ∈ b.source := memb.mpr ⟨by simp,cH.disk hx⟩
    have hβ : ((0:ℝ),x) ∈ β.source := memβ.mpr ⟨by simp,cF.disk hx⟩
    have ha : ((0:ℝ),x) ∈ a.source := by
      refine ⟨hβ,?_⟩
      change β (0,x) ∈ e.source
      rw [βeq,outerCollar_zero]
      exact inside x hx
    exact ⟨⟨ha,show a (0,x) ∈ b.target by rw [zero x (cH.disk hx)]; exact b.map_source hb⟩,hb⟩
  have plane (x : E) (h : ((0:ℝ),x) ∈ U) : C (0,x) = (0,x) := by
    change b.symm (a (0,x)) = _
    rw [zero x (memb.mp h.2).2,b.left_inv h.2]
  have same (q : P) (h : q ∈ U) : b (C q) = a q := b.right_inv h.1.2
  have pos (x : E) (hx : x ∈ closedBall (0:E) 1) : 0 < ((fderiv ℝ C (0,x)) (1,0)).1 := by
    have hq : ((0:ℝ),x) ∈ U := cover ⟨rfl,hx⟩
    refine collar_normal_pos opU plane x hq ?_
      ((sC.contDiffAt (C.open_source.mem_nhds hq.1)).differentiableAt (by simp))
      (chart_derivative_inj C sC iC hq.1)
    have ray : Continuous fun t : ℝ => outerCollar F (t,x) := by
      change Continuous fun t : ℝ => (1-t) • (F x : V)
      exact (continuous_const.sub continuous_id).smul continuous_const
    have near : ∀ᶠ t in 𝓝 (0:ℝ), (t,x) ∈ U :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (opU.mem_nhds hq)
    have inw : ∀ᶠ t in 𝓝 (0:ℝ), ‖outerCollar F (t,x)‖ ≤ 1 → ‖e (outerCollar F (t,x))‖ ≤ 1 := by
      have tend : Tendsto (fun t : ℝ => outerCollar F (t,x)) (𝓝 0) (𝓝 (F x : V)) := by
        have := ray.tendsto 0
        rwa [outerCollar_zero] at this
      exact tend.eventually (inward x hx)
    filter_upwards [near.filter_mono nhdsWithin_le_nhds,inw.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with t ht it pt
    have tpos : 0 < t := pt
    have le : ‖a (t,x)‖ ≤ 1 := by
      rw [aeq]
      apply it
      rw [norm_outerCollar F (abs_lt.mp (memβ.mp ht.1.1.1).1).2.le]
      change 1-t ≤ 1
      linarith
    have back : (C (t,x)) ∈ b.source := b.symm.map_source ht.1.2
    have val := normb back
    rw [same _ ht] at val
    linarith
  -- a compact neighborhood of the flat face inside the preimage of `N`
  have opO : IsOpen (b.source ∩ b ⁻¹' N) := b.continuousOn.isOpen_inter_preimage b.open_source hN
  have faceO : ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ b.source ∩ b ⁻¹' N := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have t0 : t = 0 := mem_singleton_iff.mp ht
    subst t
    have hq : ((0:ℝ),x) ∈ U := cover ⟨rfl,hx⟩
    refine ⟨hq.2,?_⟩
    change b (0,x) ∈ N
    rw [beq,outerCollar_zero]
    exact face x hx
  obtain ⟨L,cL,faceL,LO⟩ := exists_compact_between
    (isCompact_singleton.prod (isCompact_closedBall (0:E) 1)) opO faceO
  obtain ⟨D,⟨W,hW,hFW,hWsub,eqD⟩,planeD,outD⟩ :=
    CapHandle.extend_collar_germ_supported opU isOpen_interior cover faceL
      (sC.mono inter_subset_left) plane pos
  -- the correction, also recording that the whole zero section is kept
  let U' : Set P := W ∪ {q | q ∈ b.source ∧ q.1 = 0}
  have useB : U' ⊆ b.source := by
    rintro q (hq | hq)
    · exact (hWsub hq).1.2
    · exact hq.1
  have sameD (q : P) (hq : q ∈ U') : b (D q) = a q := by
    rcases hq with hq | hq
    · rw [eqD hq]
      exact same q (hWsub hq).1
    · have eq : q = (0,q.2) := Prod.ext hq.2 rfl
      rw [eq,planeD,zero q.2 (memb.mp hq.1).2]
  obtain ⟨G,ball,fixed,onU⟩ := CapHandle.sew_supported_collar_germ a b sb sib sideb D cL
    (fun q hq => (LO hq).1) (fun q hq => outD q (fun h => hq (interior_subset h))) planeD
    useB sameD
  have undo (z : V) (h : G z = z) : G.symm z = z := by
    conv_lhs => rw [←h]
    exact G.symm_apply_apply z
  have fixedSphere (z : V) (hz : ‖z‖ = 1) : G z = z := by
    by_cases mem : z ∈ b '' L
    · obtain ⟨q,hq,rfl⟩ := mem
      have src : q ∈ b.source := (LO hq).1
      have q0 : q.1 = 0 := by
        have := normb src
        rw [hz] at this
        linarith
      have key := onU q (Or.inr ⟨src,q0⟩)
      have eq : q = (0,q.2) := Prod.ext q0 rfl
      have az : a q = b q := by
        rw [eq]
        exact zero q.2 (memb.mp src).2
      rwa [az] at key
    · exact fixed z mem
  refine ⟨G.symm,?_,fun z hz => undo z (fixedSphere z hz),?_,W,hW,hFW,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      rw [←ball] at hz
      obtain ⟨y,hy,rfl⟩ := hz
      rw [G.symm_apply_apply]
      exact hy
    · intro z hz
      exact ⟨G z,ball ▸ mem_image_of_mem G hz,G.symm_apply_apply z⟩
  · intro z hz
    apply undo
    apply fixed
    rintro ⟨q,hq,rfl⟩
    exact hz (LO hq).2
  · intro q hq
    have hU := (hWsub hq).1
    have hβ := memβ.mp hU.1.1.1
    have he : outerCollar F q ∈ e.source := by
      have : β q ∈ e.source := hU.1.1.2
      rwa [βeq] at this
    refine ⟨hβ.1,hβ.2,(memb.mp hU.2).2,he,?_⟩
    have key := onU q (Or.inl hq)
    rw [←beq,←aeq,←key,G.symm_apply_apply]

/-! The reference. -/

/-- Near the back hemisphere the transition maps the ball into the ball. -/
theorem transition_inward {x : E} (hx : x ∈ closedBall (0:E) 1) :
    ∀ᶠ v in 𝓝 (backChart m x : V), ‖v‖ ≤ 1 → ‖transition (refPole m : V) v‖ ≤ 1 := by
  have hp := norm_refPole (m:=m)
  have hb := backChart_mem hx
  have pos : 0 < ⟪(refPole m : V),sigma (refPole m : V) (backChart m x : V)⟫_ℝ := by
    rw [inner_sigma_sphere hp hb.1]
    exact div_pos (by linarith [hb.2]) (by linarith [hb.2])
  have cont : ContinuousAt (fun v : V => ⟪(refPole m : V),sigma (refPole m : V) v⟫_ℝ)
      (backChart m x : V) :=
    continuousAt_const.inner (contDiffAt_sigma hp hb.1.le).continuousAt
  filter_upwards [cont.eventually (lt_mem_nhds pos)] with v hv nv
  exact norm_fold_le hp ⟨norm_sigma_le hp nv,hv.le⟩

/-- The closed near face of the middle disk in the ambient space. -/
def nearFace (m : ℕ) : Set (Ambient (m+1)) :=
  (fun x : Ambient m => (nearChart m x : Ambient (m+1))) '' closedBall (0:Ambient m) 1

theorem nearFace_subset_transition_image :
    nearFace m ⊆ transition (refPole m : V) '' backHemisphere (refPole m : V) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,backChart_mem hx,(nearChart_val (closedBall_subset_nearDomain hx)).symm⟩

theorem isCompact_nearFace : IsCompact (nearFace m) :=
  (isCompact_closedBall (0:E) 1).image_of_continuousOn
    ((nearChart_openFaceChart (m:=m)).contDiffOn_val.continuousOn.mono closedBall_subset_nearDomain)

theorem isCompact_backHemisphere : IsCompact (backHemisphere (refPole m : V)) := by
  rw [←backChart_image]
  exact (isCompact_closedBall (0:E) 1).image_of_continuousOn
    ((backChart_openFaceChart (m:=m)).contDiffOn_val.continuousOn.mono (subset_univ _))

/-- The near face is disjoint from the back hemisphere, the other attaching
disk of the middle ball. -/
theorem nearFace_disjoint_backHemisphere :
    Disjoint (nearFace m) (backHemisphere (refPole m : V)) :=
  (attaching_disks_disjoint (norm_refPole (m:=m))).mono_left nearFace_subset_transition_image

/-- The correction of the transverse coordinate of the middle disk at the
near face of the reference, for a given inverse chart `e` of the transition
around the back hemisphere and a prescribed open neighborhood `N` of the
near face.

On an open neighborhood `W` of the whole closed face, `J` takes the radial
product `(1 - t) • nearChart x` to `e ((1 - t) • backChart x)`, the product
of the uncut ball. `J` maps the closed unit ball onto itself, fixes the unit
sphere pointwise and is the identity off `N`. -/
theorem exists_near_middle_collar_correction_of_chart (e : OpenPartialHomeomorph V V)
    (sub : backHemisphere (refPole m : V) ⊆ e.source)
    (eq : ∀ x, e x = transition (refPole m : V) x) (se : ContDiffOn ℝ ∞ e e.source)
    (sie : ContDiffOn ℝ ∞ e.symm e.target) {N : Set V} (hN : IsOpen N)
    (face : nearFace m ⊆ N) :
    ∃ J : V ≃ₘ[ℝ] V, J '' closedBall 0 1 = closedBall 0 1 ∧ (∀ z, ‖z‖ = 1 → J z = z) ∧
      (∀ z ∉ N, J z = z) ∧
      ∃ W : Set P, IsOpen W ∧ {0} ×ˢ closedBall (0:E) 1 ⊆ W ∧
        ∀ q ∈ W, |q.1| < 1 ∧ q.2 ∈ nearDomain m ∧ outerCollar (backChart m) q ∈ e.source ∧
          J (outerCollar (nearChart m) q) = e (outerCollar (backChart m) q) := by
  obtain ⟨J,ball,sphere,off,W,hW,hFW,prop⟩ := exists_face_collar_correction
    (backChart_openFaceChart (m:=m)) (nearChart_openFaceChart (m:=m)) e se sie
    (fun x hx => sub (backChart_mem hx))
    (fun x hx => by rw [eq]; exact nearChart_val hx)
    (fun x hx => by simpa only [eq] using transition_inward (m:=m) hx)
    hN (fun x hx => face ⟨x,hx,rfl⟩)
  exact ⟨J,ball,sphere,off,W,hW,hFW,fun q hq =>
    ⟨(prop q hq).1,(prop q hq).2.2.1,(prop q hq).2.2.2.1,(prop q hq).2.2.2.2⟩⟩

/-- The correction of the transverse coordinate of the middle disk at the
near face of the reference.

There is a diffeomorphism `J` of the ambient space which maps the closed
unit ball onto itself and fixes the unit sphere pointwise, hence both
attaching disks. It is the identity on an open neighborhood `O` of the back
hemisphere, the other attaching disk of the middle ball. On an open
neighborhood `W` of the whole closed near face, rim included, it takes the
radial product of the middle ball to the product of the uncut ball:

  `J ((1 - t) • nearChart x) = transition ((1 - t) • backChart x)`. -/
theorem exists_near_middle_collar_correction :
    ∃ (J : V ≃ₘ[ℝ] V) (O : Set V) (W : Set P),
      J '' closedBall 0 1 = closedBall 0 1 ∧ (∀ z, ‖z‖ = 1 → J z = z) ∧
      IsOpen O ∧ backHemisphere (refPole m : V) ⊆ O ∧ (∀ z ∈ O, J z = z) ∧
      IsOpen W ∧ {0} ×ˢ closedBall (0:E) 1 ⊆ W ∧
      ∀ q ∈ W, |q.1| < 1 ∧ q.2 ∈ nearDomain m ∧
        J (outerCollar (nearChart m) q) =
          transition (refPole m : V) (outerCollar (backChart m) q) := by
  obtain ⟨e,sub,eq,se,sie⟩ := near_face_chart (norm_refPole (m:=m))
  obtain ⟨N,O,hN,hO,faceN,backO,disj⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_nearFace (m:=m)) isCompact_backHemisphere nearFace_disjoint_backHemisphere
  obtain ⟨J,ball,sphere,off,W,hW,hFW,prop⟩ :=
    exists_near_middle_collar_correction_of_chart e sub eq se sie hN faceN
  refine ⟨J,O,W,ball,sphere,hO,backO,fun z hz => off z (disjoint_right.mp disj hz),hW,hFW,
    fun q hq => ⟨(prop q hq).1,(prop q hq).2.1,?_⟩⟩
  rw [(prop q hq).2.2.2,eq]

/-- On the near face itself the correction does nothing: it fixes the label
of every parameter of the neighborhood, beyond the rim as well. -/
theorem near_middle_collar_correction_face {J : V ≃ₘ[ℝ] V} (sphere : ∀ z, ‖z‖ = 1 → J z = z)
    (x : E) : J (nearChart m x : V) = (nearChart m x : V) :=
  sphere _ (mem_sphere_zero_iff_norm.mp (nearChart m x).property)

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.exists_face_collar_correction,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.transition_inward,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.nearFace_disjoint_backHemisphere,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.exists_near_middle_collar_correction_of_chart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.exists_near_middle_collar_correction] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
