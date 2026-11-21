import ExtendibilityPaper.SectionNine.BridgeHandleUnmarkedRecognition
import ExtendibilityPaper.SectionNine.BridgeCapBoundaryLocalRounding

/-! Disk recognition for the capped body of a standard handle presentation.

The hypotheses concern the tube alone. In its own cylinder coordinate the
tube contains every point of the open cylinder outside two small corner
neighborhoods of the rims. At a frontier point of the capped body at a rim
height not beyond the cap center, the body is locally the nonpositive set
of a smooth function with positive radial derivative. Frontier points
beyond the cap centers lie on the round caps and are treated here, as are
the compactness of the body, the interior position of the axis and the
agreement with the cap-and-handle union away from the rim heights. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}

private theorem handle_height (q : ℝ × Ambient m) :
    (physicalHandle q).1=q.1*(4-2/(1+‖q.2‖^2)) := rfl

/-- The handle over the closed cylinder stays between the two cap centers. -/
theorem physicalHandle_height_le {q : ℝ × Ambient m} (hu : |q.1|≤1) (hx : ‖q.2‖≤1) :
    |(physicalHandle q).1|≤3 := by
  rw [handle_height,abs_mul]
  have den : (0:ℝ)<1+‖q.2‖^2 := by positivity
  have sq : ‖q.2‖^2≤1 := by nlinarith [norm_nonneg q.2]
  have lo : (1:ℝ)≤2/(1+‖q.2‖^2) := (le_div_iff₀ den).mpr (by linarith)
  have hi : (2:ℝ)/(1+‖q.2‖^2)≤2 := (div_le_iff₀ den).mpr (by nlinarith [sq_nonneg ‖q.2‖])
  rw [abs_of_nonneg (by linarith : (0:ℝ)≤4-2/(1+‖q.2‖^2))]
  nlinarith [abs_nonneg q.1]

/-- Near a corner of the cylinder the handle is near the height of the cap
center. -/
theorem physicalHandle_height_gt {ε : ℝ} (hε : 0<ε) (small : ε≤1/16) {q : ℝ × Ambient m}
    (hu : 1-ε < |q.1|) (hx : 1-ε<‖q.2‖) : 3-4*ε < |(physicalHandle q).1| := by
  rw [handle_height,abs_mul]
  have den : (0:ℝ)<1+‖q.2‖^2 := by positivity
  set s : ℝ := 2/(1+‖q.2‖^2) with hs
  have prod : s*(1+‖q.2‖^2)=2 := by rw [hs]; field_simp
  have spos : 0<s := by rw [hs]; positivity
  have big : 2*(1-ε)<1+‖q.2‖^2 := by nlinarith [sq_nonneg ε,norm_nonneg q.2]
  have sbound : s*(1-ε)<1 := by nlinarith
  have hi : s≤2 := by rw [hs]; exact (div_le_iff₀ den).mpr (by nlinarith [sq_nonneg ‖q.2‖])
  rw [abs_of_nonneg (by linarith : (0:ℝ)≤4-s)]
  nlinarith

/-- At a point of a round cap beyond its center height and off the axis,
the cap itself is an outward local defining function of any body which
agrees with the caps beyond the center heights. -/
private theorem cap_boundary (Ω : Set (ℝ × Ambient m))
    (beyond : ∀ p : ℝ × Ambient m, 3 < |p.1| → (p∈Ω ↔ (|p.1|-3)^2+‖p.2‖^2≤1))
    {t : ℝ} {x : Ambient m} (ht : 3 < |t|) (hx : x≠0) :
    ∃ φ : ℝ × Ambient m → ℝ, ContDiffAt ℝ ∞ φ (t,x) ∧
      (∀ᶠ q in 𝓝 (t,x), (q∈Ω ↔ φ q≤0)) ∧ 0<fderiv ℝ (fun y => φ (t,y)) x x := by
  have tne : t≠0 := by
    rintro rfl
    rw [abs_zero] at ht
    linarith
  refine ⟨fun q => ‖q.2‖^2-(1-(|q.1|-3)^2),?_,?_,?_⟩
  · have a : ContDiffAt ℝ ∞ (fun q : ℝ × Ambient m => |q.1|) (t,x) :=
      (contDiffAt_abs (n:=(⊤:ℕ∞)) tne).comp (t,x) contDiffAt_fst
    have b : ContDiffAt ℝ ∞ (fun q : ℝ × Ambient m => ‖q.2‖^2) (t,x) :=
      (contDiff_norm_sq ℝ).contDiffAt.comp (t,x) contDiffAt_snd
    exact b.sub (contDiffAt_const.sub ((a.sub contDiffAt_const).pow 2))
  · have near : ∀ᶠ q : ℝ × Ambient m in 𝓝 (t,x), 3 < |q.1| :=
      (continuous_fst.abs.continuousAt (x:=(t,x))).eventually (lt_mem_nhds ht)
    filter_upwards [near] with q hq
    rw [beyond q hq]
    constructor <;> intro h <;> linarith
  · have posX : 0<‖x‖^2 := by
      have := norm_pos_iff.mpr hx
      positivity
    change 0 < (fderiv ℝ (fun y : Ambient m => ‖y‖^2-(1-(|t|-3)^2)) x) x
    rw [fderiv_sub_const (f:=fun y : Ambient m => ‖y‖^2) (1-(|t|-3)^2),fderiv_norm_sq_apply]
    simpa [real_inner_self_eq_norm_sq] using (mul_pos (by norm_num : (0:ℝ)<2) posX)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {f : ImmersedRegion (m+1) M N}

namespace StandardHandlePresentation

/-- The capped body lies in the union of the caps and the handle. -/
theorem cappedBody_subset_handleBody (A : StandardHandlePresentation f) :
    A.cappedBody ⊆ handleBody m := by
  rintro p (hp|hp)
  · rw [roundCaps_eq] at hp
    exact Or.inr hp
  · obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := hp
    have cyl := A.attachment.cylinder hy
    exact Or.inl ⟨_,⟨Ioo_subset_Icc_self cyl.1,cyl.2⟩,rfl⟩

/-- Beyond the center heights the capped body consists of the round caps. -/
theorem cappedBody_beyond (A : StandardHandlePresentation f) (p : ℝ × Ambient m) (hp : 3 < |p.1|) :
    p∈A.cappedBody ↔ (|p.1|-3)^2+‖p.2‖^2≤1 := by
  constructor
  · rintro (h|h)
    · rw [roundCaps_eq] at h
      exact h
    · obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := h
      have cyl := A.attachment.cylinder hy
      have le := physicalHandle_height_le (q:=A.attachment.coord y)
        (abs_le.mpr ⟨cyl.1.1.le,cyl.1.2.le⟩) (mem_closedBall_zero_iff.mp cyl.2)
      linarith
  · intro h
    refine Or.inl ?_
    rw [roundCaps_eq]
    exact h

/-- The open round caps lie in the capped body. -/
theorem open_caps_subset (A : StandardHandlePresentation f) :
    {p : ℝ × Ambient m | (|p.1|-3)^2+‖p.2‖^2<1} ⊆ interior A.cappedBody := by
  apply interior_maximal
  · intro p hp
    refine Or.inl ?_
    rw [roundCaps_eq]
    exact le_of_lt (show (|p.1|-3)^2+‖p.2‖^2<1 from hp)
  · exact isOpen_lt (((continuous_fst.abs.sub continuous_const).pow 2).add
      (continuous_snd.norm.pow 2)) continuous_const

/-- The capped body of a standard handle presentation is a disk when the
tube fills its cylinder away from the two rims and its free boundary at the
rim heights is locally outward transverse. Only frontier points at heights
`3 - 8 ε < |t| ≤ 3` are tested, and the test is local. -/
theorem disk_of_rim_transversal [NeZero m] [T2Space M] [CompactSpace M]
    (A : StandardHandlePresentation f) {ε : ℝ} (hε : 0<ε) (small : ε≤1/16)
    (tubeFull : ∀ q∈Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1, (|q.1|≤1-ε ∨ ‖q.2‖≤1-ε) →
      q∈A.attachment.coord '' A.attachment.tube)
    (transverse : ∀ t x, 3-8*ε < |t| → |t|≤3 → (t,x)∈frontier A.cappedBody →
      ∃ φ : ℝ × Ambient m → ℝ, ContDiffAt ℝ ∞ φ (t,x) ∧
        (∀ᶠ q in 𝓝 (t,x), (q∈A.cappedBody ↔ φ q≤0)) ∧ 0<fderiv ℝ (fun y => φ (t,y)) x x) :
    ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=A.cappedBody := by
  have outside : ∀ (t : ℝ) (x : Ambient m), 4*ε≤abs (|t|-3) →
      ((t,x)∈A.cappedBody ↔ (t,x)∈handleBody m) := by
    intro t x far
    refine ⟨fun h => A.cappedBody_subset_handleBody h,?_⟩
    rintro (⟨q,⟨hu,hx⟩,eq⟩|cap)
    · have au : |q.1|≤1 := abs_le.mpr ⟨hu.1,hu.2⟩
      have ax : ‖q.2‖≤1 := mem_closedBall_zero_iff.mp hx
      have meet := physicalHandle_meets_caps (u:=q.1) (x:=q.2) au ax
      by_cases top : q.1=1
      · have ball := meet.1.mpr top
        rw [show ((q.1,q.2) : ℝ × Ambient m)=q from rfl,eq] at ball
        exact Or.inl ⟨true,by
          have same : ((t,x) : ℝ × Ambient m).1-3*portSign true=t-3 := by norm_num [portSign]
          rw [same]; exact ball⟩
      by_cases bot : q.1= -1
      · have ball := meet.2.mpr bot
        rw [show ((q.1,q.2) : ℝ × Ambient m)=q from rfl,eq] at ball
        exact Or.inl ⟨false,by
          have same : ((t,x) : ℝ × Ambient m).1-3*portSign false=t+3 := by norm_num [portSign]
          rw [same]; exact ball⟩
      have inner : q∈Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1 :=
        ⟨⟨lt_of_le_of_ne hu.1 (Ne.symm bot),lt_of_le_of_ne hu.2 top⟩,hx⟩
      by_cases near : |q.1|≤1-ε ∨ ‖q.2‖≤1-ε
      · exact Or.inr ⟨q,tubeFull q inner near,eq⟩
      · exfalso
        rw [not_or,not_le,not_le] at near
        have gt := physicalHandle_height_gt hε small near.1 near.2
        have le := physicalHandle_height_le au ax
        have ht : (physicalHandle q).1=t := congrArg Prod.fst eq
        rw [ht] at gt le
        rw [abs_of_nonpos (by linarith : |t|-3≤0)] at far
        linarith
    · refine Or.inl ?_
      rw [roundCaps_eq]
      exact cap
  have center : ∀ t : ℝ, abs (|t|-3)<2*(4*ε) → (t,(0:Ambient m))∈interior A.cappedBody := by
    intro t band
    apply A.open_caps_subset
    change (|t|-3)^2+‖(0:Ambient m)‖^2<1
    rw [norm_zero]
    have := abs_lt.mp band
    nlinarith
  have boundary : ∀ (t : ℝ) (x : Ambient m), abs (|t|-3)<2*(4*ε) → (t,x)∈frontier A.cappedBody →
      ∃ φ : ℝ × Ambient m → ℝ, ContDiffAt ℝ ∞ φ (t,x) ∧
        (∀ᶠ q in 𝓝 (t,x), (q∈A.cappedBody ↔ φ q≤0)) ∧ 0<fderiv ℝ (fun y => φ (t,y)) x x := by
    intro t x band front
    by_cases low : |t|≤3
    · exact transverse t x (by have := abs_lt.mp band; linarith) low front
    · apply cap_boundary A.cappedBody A.cappedBody_beyond (lt_of_not_ge low)
      rintro rfl
      exact front.2 (center t band)
  obtain ⟨D,H,eq,_⟩ := disk_of_boundary_local_rounding A.cappedBody A.compact_cappedBody
    (δ:=4*ε) (by positivity) (by linarith) outside center boundary
  exact ⟨D.trans H,eq⟩

/-- The same recognition with the test confined to the rounded part of
the free boundary. A frontier point strictly between the two center
heights near which the capped body is the cap-and-handle union lies on the
wall of the handle, which is outward transverse. Only the remaining
frontier points at the rim heights are tested. -/
theorem disk_of_rim_rounding [NeZero m] [T2Space M] [CompactSpace M]
    (A : StandardHandlePresentation f) {ε : ℝ} (hε : 0<ε) (small : ε≤1/16)
    (tubeFull : ∀ q∈Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1, (|q.1|≤1-ε ∨ ‖q.2‖≤1-ε) →
      q∈A.attachment.coord '' A.attachment.tube)
    (rounded : ∀ t x, 3-8*ε < |t| → |t|≤3 → (t,x)∈frontier A.cappedBody →
      (|t|<3 → ¬ ∀ᶠ q in 𝓝 (t,x), (q∈A.cappedBody ↔ q∈handleBody m)) →
      ∃ φ : ℝ × Ambient m → ℝ, ContDiffAt ℝ ∞ φ (t,x) ∧
        (∀ᶠ q in 𝓝 (t,x), (q∈A.cappedBody ↔ φ q≤0)) ∧ 0<fderiv ℝ (fun y => φ (t,y)) x x) :
    ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=A.cappedBody := by
  apply A.disk_of_rim_transversal hε small tubeFull
  intro t x lo hi front
  by_cases wall : |t|<3 ∧ ∀ᶠ q in 𝓝 (t,x), (q∈A.cappedBody ↔ q∈handleBody m)
  · obtain ⟨lt,loc⟩ := wall
    have hx : x≠0 := by
      rintro rfl
      apply front.2
      apply A.open_caps_subset
      change (|t|-3)^2+‖(0:Ambient m)‖^2<1
      rw [norm_zero]
      nlinarith
    refine ⟨fun q => ‖q.2‖^2-(2-(q.1/3)^2)^2,?_,?_,?_⟩
    · have a : ContDiffAt ℝ ∞ (fun q : ℝ × Ambient m => q.1) (t,x) := contDiffAt_fst
      have b : ContDiffAt ℝ ∞ (fun q : ℝ × Ambient m => ‖q.2‖^2) (t,x) :=
        (contDiff_norm_sq ℝ).contDiffAt.comp (t,x) contDiffAt_snd
      exact b.sub ((contDiffAt_const.sub ((a.div_const 3).pow 2)).pow 2)
    · have near : ∀ᶠ q : ℝ × Ambient m in 𝓝 (t,x), |q.1| < 3 :=
        (continuous_fst.abs.continuousAt (x:=(t,x))).eventually (gt_mem_nhds lt)
      filter_upwards [near,loc] with q hq same
      rw [same,show q=(q.1,q.2) from rfl,handleBody_slice,if_pos hq.le]
      have sq := (sq_le_sq₀ (abs_nonneg q.1) (by norm_num : (0:ℝ)≤3)).mpr hq.le
      rw [sq_abs] at sq
      have base : (0:ℝ)≤2-(q.1/3)^2 := by nlinarith
      rw [sub_nonpos]
      exact (sq_le_sq₀ (norm_nonneg q.2) base).symm
    · have posX : 0<‖x‖^2 := by
        have := norm_pos_iff.mpr hx
        positivity
      change 0 < (fderiv ℝ (fun y : Ambient m => ‖y‖^2-(2-(t/3)^2)^2) x) x
      rw [fderiv_sub_const (f:=fun y : Ambient m => ‖y‖^2) ((2-(t/3)^2)^2),fderiv_norm_sq_apply]
      simpa [real_inner_self_eq_norm_sq] using (mul_pos (by norm_num : (0:ℝ)<2) posX)
  · exact rounded t x lo hi front (fun lt loc => wall ⟨lt,loc⟩)

/-- The unmarked two-holed disk presentation from the test on the rounded
part of the free boundary of the tube. -/
theorem puncturedPresentation_of_rim_rounding [NeZero m] [T2Space M] [CompactSpace M]
    (A : StandardHandlePresentation f) {ε : ℝ} (hε : 0<ε) (small : ε≤1/16)
    (tubeFull : ∀ q∈Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1, (|q.1|≤1-ε ∨ ‖q.2‖≤1-ε) →
      q∈A.attachment.coord '' A.attachment.tube)
    (rounded : ∀ t x, 3-8*ε < |t| → |t|≤3 → (t,x)∈frontier A.cappedBody →
      (|t|<3 → ¬ ∀ᶠ q in 𝓝 (t,x), (q∈A.cappedBody ↔ q∈handleBody m)) →
      ∃ φ : ℝ × Ambient m → ℝ, ContDiffAt ℝ ∞ φ (t,x) ∧
        (∀ᶠ q in 𝓝 (t,x), (q∈A.cappedBody ↔ φ q≤0)) ∧ 0<fderiv ℝ (fun y => φ (t,y)) x x) :
    Nonempty (PuncturedPresentation (m+1) M N) :=
  A.puncturedPresentation_of_disk (A.disk_of_rim_rounding hε small tubeFull rounded)

/-- The unmarked two-holed disk presentation of the source of a standard
handle presentation, from the local test on the free boundary of the tube
at the two rim heights. -/
theorem puncturedPresentation_of_rim_transversal [NeZero m] [T2Space M] [CompactSpace M]
    (A : StandardHandlePresentation f) {ε : ℝ} (hε : 0<ε) (small : ε≤1/16)
    (tubeFull : ∀ q∈Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1, (|q.1|≤1-ε ∨ ‖q.2‖≤1-ε) →
      q∈A.attachment.coord '' A.attachment.tube)
    (transverse : ∀ t x, 3-8*ε < |t| → |t|≤3 → (t,x)∈frontier A.cappedBody →
      ∃ φ : ℝ × Ambient m → ℝ, ContDiffAt ℝ ∞ φ (t,x) ∧
        (∀ᶠ q in 𝓝 (t,x), (q∈A.cappedBody ↔ φ q≤0)) ∧ 0<fderiv ℝ (fun y => φ (t,y)) x x) :
    Nonempty (PuncturedPresentation (m+1) M N) :=
  A.puncturedPresentation_of_disk (A.disk_of_rim_transversal hε small tubeFull transverse)

end StandardHandlePresentation
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.disk_of_rim_transversal,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.disk_of_rim_rounding,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_rim_rounding,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_rim_transversal] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_rim_transversal
