import ExtendibilityPaper.SectionNine.BridgeTransverseRoundingChangeUnion

/-! The reference rounding of the capped handle and the comparison of an
arbitrary transverse rounding with it.

The reference body is the smooth union of the nonpositive sets of the wall
function and the cap function of the capped handle near the two rims, and
the capped handle elsewhere. It agrees with the capped handle off a small
zone at the rims. Its derivative is a convex combination of the derivatives
of the two functions, so it is transverse to every direction which is
outward for both extended faces. In particular it is radially transverse
and the existing radial theorem realizes it as a disk.

A body which is transverse to the fibres of a flow box at the rims, with no
radial condition, and agrees with the capped handle off a compact part of
the box, is therefore the image of the reference body under a
diffeomorphism supported in the box, when the fibre direction is outward
for the cap and wall functions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m
local notation "V" => Ambient (m+1)

/-- The wall function. Its nonpositive set at heights between the cap
centers is the handle. -/
def wallFun (q : P) : ℝ := ‖q.2‖^2-(2-(q.1/3)^2)^2

/-- The cap function. Its nonpositive set is the union of the two round
caps. -/
def capFun (q : P) : ℝ := ‖q.2‖^2-(1-(|q.1|-3)^2)

/-- The defining function of the reference rounding in the rim bands. -/
def refFun (σ : ℝ) (q : P) : ℝ := smoothUnion σ wallFun capFun q

/-- The reference rounding at scale `σ`. -/
def referenceBody (m : ℕ) (σ : ℝ) : Set (ℝ × Ambient m) :=
  (handleBody m ∩ {q | σ ≤ abs (|q.1|-3)}) ∪
    ({q | abs (|q.1|-3) ≤ 2*σ} ∩ {q | refFun σ q ≤ 0})

private theorem gap_pos {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1/4) :
    s ≤ (1-s^2)-(2-((3+s)/3)^2)^2 := by
  have b0 : 0 ≤ 2/3+s/9 := by linarith
  have b1 : 2/3+s/9 ≤ 25/36 := by linarith
  have hB : (2/3+s/9)^2 ≤ 1/2 := (pow_le_pow_left₀ b0 b1 2).trans (by norm_num)
  have scaled := mul_le_mul_of_nonneg_left hB h0
  have key : 0 ≤ s*(1/3-7*s/9-s*(2/3+s/9)^2) := mul_nonneg h0 (by linarith)
  have id : (1-s^2)-(2-((3+s)/3)^2)^2-s=s*(1/3-7*s/9-s*(2/3+s/9)^2) := by ring
  linarith

private theorem gap_neg {s : ℝ} (h1 : s ≤ 0) : (1-s^2)-(2-((3+s)/3)^2)^2 ≤ s := by
  have id : (1-s^2)-(2-((3+s)/3)^2)^2-s=s*(1/3)-7*s^2/9-(s*(2/3+s/9))^2 := by ring
  nlinarith [sq_nonneg s,sq_nonneg (s*(2/3+s/9))]

private theorem wall_near {σ s : ℝ} (hσ : 0<σ) (small : σ ≤ 1/8) (hs : |s|<σ) :
    1-3*σ/2 ≤ (2-((3+s)/3)^2)^2 ∧ (2-((3+s)/3)^2)^2 ≤ 1+3*σ/2 := by
  obtain ⟨lo,hi⟩ := abs_lt.mp hs
  have s2 : s^2 ≤ σ/8 := by
    nlinarith [mul_pos (sub_pos.mpr hi) (show 0<σ+s by linarith),
      mul_nonneg hσ.le (sub_nonneg.mpr small)]
  have σ2 : σ^2 ≤ σ/8 := by nlinarith [mul_nonneg hσ.le (sub_nonneg.mpr small)]
  have r : 2-((3+s)/3)^2=1-2*s/3-s^2/9 := by ring
  have rlo : 1-3*σ/4 ≤ 1-2*s/3-s^2/9 := by linarith
  have rhi : 1-2*s/3-s^2/9 ≤ 1+2*σ/3 := by linarith [sq_nonneg s]
  have base : 0 ≤ 1-3*σ/4 := by linarith
  rw [r]
  constructor
  · have := mul_nonneg (sub_nonneg.mpr rlo) (show 0 ≤ (1-2*s/3-s^2/9)+(1-3*σ/4) by linarith)
    nlinarith [sq_nonneg σ]
  · have := mul_nonneg (sub_nonneg.mpr rhi) (show 0 ≤ (1+2*σ/3)+(1-2*s/3-s^2/9) by linarith)
    nlinarith

private theorem wall_abs (t : ℝ) : (2-(t/3)^2)^2=(2-((3+(|t|-3))/3)^2)^2 := by
  rw [show 3+(|t|-3)=|t| by ring,div_pow,div_pow,sq_abs]

private theorem diff_eq (t : ℝ) (x : E) :
    wallFun (t,x)-capFun (t,x)=(1-(|t|-3)^2)-(2-((3+(|t|-3))/3)^2)^2 := by
  simp only [wallFun,capFun]
  rw [wall_abs t]
  ring

private theorem handle_iff_cap {t : ℝ} (x : E) (h : 0 < |t|-3) :
    (t,x)∈handleBody m ↔ capFun (t,x) ≤ 0 := by
  have no : ¬ |t| ≤ 3 := by linarith
  simp only [handleBody_slice,no,↓reduceIte,capFun]
  constructor <;> intro h' <;> linarith

private theorem handle_iff_wall {t : ℝ} (x : E) (h : |t|-3 ≤ 0) :
    (t,x)∈handleBody m ↔ wallFun (t,x) ≤ 0 := by
  have yes : |t| ≤ 3 := by linarith
  obtain ⟨lo,hi⟩ := abs_le.mp yes
  have wall : 0 ≤ 2-(t/3)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ t+3 by linarith)]
  simp only [handleBody_slice,yes,↓reduceIte,wallFun]
  rw [sub_nonpos,sq_le_sq₀ (norm_nonneg x) wall]

/-- Away from the two rim heights the reference function cuts out the
capped handle. -/
theorem handle_iff_refFun {σ : ℝ} (hσ : 0<σ) {t : ℝ} (x : E) (lo : σ ≤ abs (|t|-3))
    (hi : abs (|t|-3) ≤ 1/4) : (t,x)∈handleBody m ↔ refFun σ (t,x) ≤ 0 := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hi
  rcases le_abs.mp lo with up|down
  · have gap := gap_pos (s:=|t|-3) (by linarith) hhi
    rw [←diff_eq t x] at gap
    have ge : σ ≤ wallFun ((t,x) : P)-capFun (t,x) := by linarith
    rw [refFun,smoothUnion_of_ge hσ ge]
    exact handle_iff_cap x (by linarith)
  · have gap := gap_neg (s:=|t|-3) (by linarith)
    rw [←diff_eq t x] at gap
    have le : wallFun ((t,x) : P)-capFun (t,x) ≤ -σ := by linarith
    rw [refFun,smoothUnion_of_le hσ le]
    exact handle_iff_wall x (by linarith)

/-- In the rim bands the reference body is the nonpositive set of the
reference function. -/
theorem mem_reference_band {σ : ℝ} (hσ : 0<σ) (small : σ ≤ 1/8) {t : ℝ} (x : E)
    (band : abs (|t|-3)<2*σ) : (t,x)∈referenceBody m σ ↔ refFun σ (t,x) ≤ 0 := by
  constructor
  · rintro (⟨inH,far⟩|⟨-,neg⟩)
    · exact (handle_iff_refFun hσ x far (by linarith)).mp inH
    · exact neg
  · exact fun neg => Or.inr ⟨band.le,neg⟩

/-- Off the rim heights the reference body is the capped handle. -/
theorem mem_reference_off {σ : ℝ} (hσ : 0<σ) (small : σ ≤ 1/8) {t : ℝ} (x : E)
    (far : σ ≤ abs (|t|-3)) : (t,x)∈referenceBody m σ ↔ (t,x)∈handleBody m := by
  constructor
  · rintro (⟨inH,-⟩|⟨near,neg⟩)
    · exact inH
    · have near' : abs (|t|-3) ≤ 2*σ := near
      exact (handle_iff_refFun hσ x far (by linarith)).mpr neg
  · exact fun inH => Or.inl ⟨inH,far⟩

/-- The reference body agrees with the capped handle off the rim zone. -/
theorem reference_iff_handle {σ : ℝ} (hσ : 0<σ) (small : σ ≤ 1/8) (q : P)
    (off : ¬ (abs (|q.1|-3)<σ ∧ abs (‖q.2‖^2-1) ≤ 3*σ)) :
    q∈referenceBody m σ ↔ q∈handleBody m := by
  obtain ⟨t,x⟩ := q
  by_cases far : σ ≤ abs (|t|-3)
  · exact mem_reference_off hσ small x far
  · have near : abs (|t|-3)<σ := not_le.mp far
    have wide : ¬ abs (‖x‖^2-1) ≤ 3*σ := fun h => off ⟨near,h⟩
    obtain ⟨wlo,whi⟩ := wall_near hσ small near
    rw [←wall_abs t] at wlo whi
    obtain ⟨slo,shi⟩ := abs_lt.mp near
    have s2 : (|t|-3)^2 ≤ σ := by
      nlinarith [mul_pos (sub_pos.mpr shi) (show 0<σ+(|t|-3) by linarith),
        mul_nonneg hσ.le (sub_nonneg.mpr small)]
    have W : wallFun (t,x)=‖x‖^2-(2-(t/3)^2)^2 := rfl
    have C : capFun (t,x)=‖x‖^2-(1-(|t|-3)^2) := rfl
    rw [mem_reference_band hσ small x (by linarith)]
    have handle : (t,x)∈handleBody m ↔
        (if 0 < |t|-3 then capFun (t,x) ≤ 0 else wallFun (t,x) ≤ 0) := by
      split_ifs with sign
      · exact handle_iff_cap x sign
      · exact handle_iff_wall x (not_lt.mp sign)
    rw [handle]
    rcases lt_abs.mp (not_le.mp wide) with big|tiny
    · have Wpos : σ<wallFun (t,x) := by rw [W]; linarith
      have Cpos : σ<capFun (t,x) := by rw [C]; nlinarith [sq_nonneg (|t|-3)]
      have ge := smoothUnion_ge hσ wallFun capFun ((t,x) : P)
      have pos : 0<refFun σ (t,x) := by
        rw [refFun]
        linarith [lt_min Wpos Cpos]
      constructor
      · exact fun h => absurd h (not_le.mpr pos)
      · split_ifs <;> intro h <;> linarith
    · have Wneg : wallFun (t,x)<0 := by rw [W]; linarith
      have Cneg : capFun (t,x)<0 := by rw [C]; linarith
      have le := smoothUnion_le hσ wallFun capFun ((t,x) : P)
      constructor
      · intro _
        split_ifs <;> linarith
      · intro _
        rw [refFun]
        linarith

theorem contDiff_wallFun : ContDiff ℝ ∞ (wallFun : P → ℝ) :=
  ((contDiff_norm_sq ℝ).comp contDiff_snd).sub
    ((contDiff_const.sub ((contDiff_fst.div_const 3).pow 2)).pow 2)

theorem contDiffAt_capFun {q : P} (h : q.1≠0) : ContDiffAt ℝ ∞ (capFun : P → ℝ) q :=
  ((contDiff_norm_sq ℝ).contDiffAt.comp q contDiffAt_snd).sub
    (contDiffAt_const.sub ((((contDiffAt_abs h).comp q contDiffAt_fst).sub contDiffAt_const).pow 2))

theorem contDiffAt_refFun (σ : ℝ) {q : P} (h : q.1≠0) : ContDiffAt ℝ ∞ (refFun σ : P → ℝ) q :=
  contDiff_wallFun.contDiffAt.sub (contDiffAt_const.mul (contDiff_ramp.contDiffAt.comp q
    (contDiffAt_const.mul (contDiff_wallFun.contDiffAt.sub (contDiffAt_capFun h)))))

theorem continuous_refFun (σ : ℝ) : Continuous (refFun σ : P → ℝ) := by
  have cW : Continuous (wallFun : P → ℝ) := contDiff_wallFun.continuous
  have cC : Continuous (capFun : P → ℝ) := (continuous_snd.norm.pow 2).sub
    (continuous_const.sub ((continuous_fst.abs.sub continuous_const).pow 2))
  exact cW.sub (continuous_const.mul (contDiff_ramp.continuous.comp
    (continuous_const.mul (cW.sub cC))))

/-- The derivative of the reference function is a convex combination of
the derivatives of the wall and cap functions. -/
theorem hasFDerivAt_refFun {σ : ℝ} (hσ : 0<σ) {q : P} (h : q.1≠0) :
    HasFDerivAt (refFun σ : P → ℝ)
      ((1-unionWeight σ wallFun capFun q) • fderiv ℝ wallFun q+
        unionWeight σ wallFun capFun q • fderiv ℝ capFun q) q :=
  hasFDerivAt_smoothUnion hσ.ne'
    (contDiff_wallFun.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    ((contDiffAt_capFun h).differentiableAt (by simp)).hasFDerivAt

set_option synthInstance.maxHeartbeats 200000 in
/-- A direction which is outward for the wall and cap functions is outward
for the reference function. -/
theorem refFun_outward {σ : ℝ} (hσ : 0<σ) {q : P} (h : q.1≠0) {v : P}
    (hW : 0<fderiv ℝ wallFun q v) (hC : 0<fderiv ℝ capFun q v) : 0<fderiv ℝ (refFun σ) q v := by
  have d := hasFDerivAt_refFun (m:=m) hσ h
  have pos := smoothUnion_outward (σ:=σ) wallFun capFun q hW hC
  rw [d.fderiv]
  exact pos

private theorem radial_of_section {F : P → ℝ} {t : ℝ} {x : E} (c : ℝ)
    (dF : DifferentiableAt ℝ F (t,x)) (sec : ∀ y, F (t,y)=‖y‖^2-c) :
    fderiv ℝ F (t,x) (0,x)=2*‖x‖^2 := by
  have chain := dF.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜:=ℝ) t x)
  have direct : HasFDerivAt (F ∘ fun y => (t,y)) (2 • innerSL ℝ x) x := by
    have h : HasFDerivAt (fun y : E => ‖y‖^2-c) (2 • innerSL ℝ x) x :=
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sub_const c
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => sec y)
  have eq := congrArg (fun L : E →L[ℝ] ℝ => L x) (chain.unique direct)
  simpa [real_inner_self_eq_norm_sq] using eq

theorem wall_radial (t : ℝ) (x : E) : fderiv ℝ wallFun ((t,x) : P) (0,x)=2*‖x‖^2 :=
  radial_of_section ((2-(t/3)^2)^2) (contDiff_wallFun.contDiffAt.differentiableAt (by simp))
    fun _ => rfl

theorem cap_radial {t : ℝ} (ht : t≠0) (x : E) : fderiv ℝ capFun ((t,x) : P) (0,x)=2*‖x‖^2 :=
  radial_of_section (1-(|t|-3)^2) ((contDiffAt_capFun (q:=(t,x)) ht).differentiableAt (by simp))
    fun _ => rfl

private theorem band_ne {σ : ℝ} (small : σ ≤ 1/8) {t : ℝ} (band : abs (|t|-3)<2*σ) : t≠0 := by
  intro h
  rw [h,abs_zero] at band
  have := (abs_lt.mp band).1
  linarith

private theorem compact_handleBody : IsCompact (handleBody m) := by
  refine ((isCompact_Icc.prod (isCompact_closedBall _ _)).image
    smooth_physicalHandle.continuous).union ?_
  have closed : IsClosed {p : P | (|p.1|-3)^2+‖p.2‖^2 ≤ 1} :=
    isClosed_le (((continuous_fst.abs.sub continuous_const).pow 2).add (continuous_snd.norm.pow 2))
      continuous_const
  refine Metric.isCompact_of_isClosed_isBounded closed
    ((isBounded_closedBall (x:=(0:P)) (r:=4)).subset ?_)
  intro p hp
  have hp' : (|p.1|-3)^2+‖p.2‖^2 ≤ 1 := hp
  rw [mem_closedBall_zero_iff,Prod.norm_def,max_le_iff,Real.norm_eq_abs]
  constructor
  · nlinarith [sq_nonneg ‖p.2‖,sq_nonneg (|p.1|-4)]
  · nlinarith [sq_nonneg (|p.1|-3),norm_nonneg p.2]

/-- The reference body is compact. -/
theorem compact_referenceBody {σ : ℝ} (hσ : 0<σ) (small : σ ≤ 1/8) :
    IsCompact (referenceBody m σ) := by
  have closed : IsClosed (referenceBody m σ) :=
    ((compact_handleBody (m:=m)).isClosed.inter
      (isClosed_le continuous_const (continuous_fst.abs.sub continuous_const).abs)).union
      ((isClosed_le (continuous_fst.abs.sub continuous_const).abs continuous_const).inter
        (isClosed_le (continuous_refFun σ) continuous_const))
  refine Metric.isCompact_of_isClosed_isBounded closed
    (((compact_handleBody (m:=m)).isBounded.union (isBounded_closedBall (x:=(0:P)) (r:=4))).subset ?_)
  intro q hq
  by_cases zone : abs (|q.1|-3)<σ ∧ abs (‖q.2‖^2-1) ≤ 3*σ
  · right
    obtain ⟨z1,z2⟩ := zone
    rw [mem_closedBall_zero_iff,Prod.norm_def,max_le_iff,Real.norm_eq_abs]
    constructor
    · linarith [(abs_lt.mp z1).2]
    · nlinarith [(abs_le.mp z2).2,norm_nonneg q.2]
  · exact Or.inl ((reference_iff_handle hσ small q zone).mp hq)

variable [NeZero m]

/-- The global realization of the reference body as a disk. It comes from
the radial theorem and does not involve any flow box. -/
theorem reference_disk {σ : ℝ} (hσ : 0<σ) (small : σ ≤ 1/8) :
    ∃ Z : V ≃ₘ[ℝ] P, Z '' closedBall 0 1=referenceBody m σ := by
  have compact := compact_referenceBody (m:=m) hσ small
  have negative : ∀ t, abs (|t|-3)<2*σ → refFun σ ((t,0) : P)<0 := by
    intro t band
    have le := smoothUnion_le hσ wallFun capFun ((t,(0:E)) : P)
    have value : wallFun ((t,(0:E)) : P)= -(2-(t/3)^2)^2 := by simp [wallFun]
    obtain ⟨lo,hi⟩ := abs_lt.mp band
    have bound : |t| ≤ 13/4 := by linarith
    have sq := (sq_le_sq₀ (abs_nonneg t) (by norm_num : (0:ℝ) ≤ 13/4)).mpr bound
    rw [sq_abs] at sq
    have pos : 0<2-(t/3)^2 := by nlinarith
    rw [refFun]
    nlinarith [sq_pos_of_pos pos]
  obtain ⟨center,boundary⟩ := boundary_local_of_transverse_seam_rounding (referenceBody m σ)
    compact (δ:=σ) (refFun σ)
    (fun t x band => contDiffAt_refFun σ (q:=(t,x)) (band_ne small band))
    (fun t x band => mem_reference_band hσ small x band) negative
    (by
      intro t x band zero
      have ht := band_ne small band
      have hx : x≠0 := by
        rintro rfl
        exact (negative t band).ne zero
      have xpos : 0<2*‖x‖^2 := by have := norm_pos_iff.mpr hx; positivity
      have full : 0<fderiv ℝ (refFun σ) ((t,x) : P) (0,x) :=
        refFun_outward hσ (q:=(t,x)) ht (by rw [wall_radial]; exact xpos)
          (by rw [cap_radial ht]; exact xpos)
      have chain := (((contDiffAt_refFun σ (q:=(t,x)) ht).differentiableAt (by simp)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_right (𝕜:=ℝ) t x)).fderiv
      change 0<fderiv ℝ (refFun σ ∘ fun y => (t,y)) x x
      rw [chain]
      exact full)
  obtain ⟨D,H,body,-⟩ := disk_of_boundary_local_rounding (referenceBody m σ) compact hσ
    (by linarith) (fun t x far => mem_reference_off hσ small x far) center boundary
  exact ⟨D.trans H,body⟩

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Comparison of a transverse rounding with the reference rounding.

The flow box lies in the rim bands and its fibre direction is outward for
the wall and cap functions. The compact part `C × [lo',hi']` of the box
contains the rim zone. The body is closed, agrees with the capped handle
off the image of the compact part, has a local defining function with
positive fibre derivative at each of its frontier points in the box, and
each fibre starts in the body and ends outside. No radial condition is
imposed on the body.

Then a diffeomorphism `H` which is the identity off a compact subset of
the box, hence off the rim bands, maps the body onto the reference body.
Separately the reference body is the image of the unit ball under a
global diffeomorphism `Z`. Together they realize the body as a disk. -/
theorem disk_of_admissible_flow_box {σ : ℝ} (hσ : 0<σ) (small : σ ≤ 1/8)
    (κ : OpenPartialHomeomorph (Y × ℝ) P) (sκ : ContDiffOn ℝ ∞ κ κ.source)
    (sκ' : ContDiffOn ℝ ∞ κ.symm κ.target) {Γ : Set Y} (openΓ : IsOpen Γ) {lo hi : ℝ}
    (box : Γ ×ˢ Ioo lo hi⊆κ.source)
    (band : ∀ z∈Γ ×ˢ Ioo lo hi, abs (|(κ z).1|-3)<2*σ)
    (admissible : ∀ z∈Γ ×ˢ Ioo lo hi, 0<fderiv ℝ wallFun (κ z) (fderiv ℝ κ z (0,1)) ∧
      0<fderiv ℝ capFun (κ z) (fderiv ℝ κ z (0,1)))
    {C : Set Y} (compactC : IsCompact C) (subC : C⊆Γ) {lo' hi' : ℝ} (hlo : lo<lo')
    (hmid : lo' ≤ hi') (hhi : hi'<hi)
    (rim : ∀ q : P, abs (|q.1|-3)<σ → abs (‖q.2‖^2-1) ≤ 3*σ → q∈κ '' (C ×ˢ Icc lo' hi'))
    {Ω : Set P} (closedΩ : IsClosed Ω)
    (sign : ∀ y∈Γ, ∀ τ∈Ioo lo hi, κ (y,τ)∈frontier Ω → ∃ φ : P → ℝ,
      ContDiffAt ℝ ∞ φ (κ (y,τ)) ∧ (∀ᶠ q in 𝓝 (κ (y,τ)), (q∈Ω ↔ φ q≤0)) ∧
        0<fderiv ℝ φ (κ (y,τ)) (fderiv ℝ κ (y,τ) (0,1)))
    (start : ∀ y∈Γ, ∃ τ∈Ioo lo lo', κ (y,τ)∈Ω) (finish : ∀ y∈Γ, ∃ τ∈Ioo hi' hi, κ (y,τ)∉Ω)
    (agree : ∀ p, p∉κ '' (C ×ˢ Icc lo' hi') → (p∈Ω ↔ p∈handleBody m)) :
    ∃ (H : P ≃ₘ[ℝ] P) (K : Set P) (Z : V ≃ₘ[ℝ] P), IsCompact K ∧ K⊆κ '' (Γ ×ˢ Ioo lo hi) ∧
      (∀ p, p∉K → H p=p) ∧ (∀ p : P, 2*σ ≤ abs (|p.1|-3) → H p=p) ∧
      H '' Ω=referenceBody m σ ∧ Z '' closedBall 0 1=referenceBody m σ ∧
      (Z.trans H.symm) '' closedBall 0 1=Ω := by
  have coreSrc : C ×ˢ Icc lo' hi'⊆κ.source := fun z hz =>
    box ⟨subC hz.1,lt_of_lt_of_le hlo hz.2.1,lt_of_le_of_lt hz.2.2 hhi⟩
  have agree₀ : ∀ p, p∉κ '' (C ×ˢ Icc lo' hi') → (p∈referenceBody m σ ↔ p∈handleBody m) :=
    fun p hp => reference_iff_handle hσ small p fun zone => hp (rim p zone.1 zone.2)
  have low {y : Y} (hy : y∈Γ) {τ : ℝ} (hτ : τ∈Ioo lo lo') :
      τ∈Ioo lo hi ∧ κ (y,τ)∉κ '' (C ×ˢ Icc lo' hi') := by
    have wide : τ∈Ioo lo hi := ⟨hτ.1,hτ.2.trans (lt_of_le_of_lt hmid hhi)⟩
    refine ⟨wide,?_⟩
    rintro ⟨z,hz,eq⟩
    have e := κ.injOn (coreSrc hz) (box ⟨hy,wide⟩) eq
    rw [e] at hz
    exact absurd hz.2.1 (not_le.mpr hτ.2)
  have high {y : Y} (hy : y∈Γ) {τ : ℝ} (hτ : τ∈Ioo hi' hi) :
      τ∈Ioo lo hi ∧ κ (y,τ)∉κ '' (C ×ˢ Icc lo' hi') := by
    have wide : τ∈Ioo lo hi := ⟨(hlo.trans_le hmid).trans hτ.1,hτ.2⟩
    refine ⟨wide,?_⟩
    rintro ⟨z,hz,eq⟩
    have e := κ.injOn (coreSrc hz) (box ⟨hy,wide⟩) eq
    rw [e] at hz
    exact absurd hz.2.2 (not_le.mpr hτ.1)
  have B : TransverseBody κ Γ lo hi Ω :=
    { closed := closedΩ
      sign := sign
      inside := fun y hy => by
        obtain ⟨τ,hτ,mem⟩ := start y hy
        exact ⟨τ,(low hy hτ).1,mem⟩
      outside := fun y hy => by
        obtain ⟨τ,hτ,out⟩ := finish y hy
        exact ⟨τ,(high hy hτ).1,out⟩ }
  have B₀ : TransverseBody κ Γ lo hi (referenceBody m σ) :=
    { closed := (compact_referenceBody hσ small).isClosed
      sign := fun y hy τ hτ _ => by
        have hz : ((y,τ) : Y × ℝ)∈Γ ×ˢ Ioo lo hi := ⟨hy,hτ⟩
        have inBand := band _ hz
        have ne : (κ (y,τ)).1≠0 := band_ne small inBand
        have openBand : IsOpen {q : P | abs (|q.1|-3)<2*σ} :=
          isOpen_lt ((continuous_fst.abs.sub continuous_const).abs) continuous_const
        refine ⟨refFun σ,contDiffAt_refFun σ ne,?_,
          refFun_outward hσ ne (admissible _ hz).1 (admissible _ hz).2⟩
        filter_upwards [openBand.mem_nhds (show κ (y,τ)∈{q : P | abs (|q.1|-3)<2*σ} from inBand)]
          with q hq
        exact mem_reference_band hσ small q.2 hq
      inside := fun y hy => by
        obtain ⟨τ,hτ,mem⟩ := start y hy
        obtain ⟨wide,out⟩ := low hy hτ
        exact ⟨τ,wide,(agree₀ _ out).mpr ((agree _ out).mp mem)⟩
      outside := fun y hy => by
        obtain ⟨τ,hτ,notMem⟩ := finish y hy
        obtain ⟨wide,out⟩ := high hy hτ
        exact ⟨τ,wide,fun h => notMem ((agree _ out).mpr ((agree₀ _ out).mp h))⟩ }
  obtain ⟨H,K,compactK,subK,offK,-,image⟩ := exists_flow_box_change κ sκ sκ' openΓ box B B₀
    compactC subC hlo hhi (fun p hp => (agree p hp).trans (agree₀ p hp).symm)
  obtain ⟨Z,disk⟩ := reference_disk (m:=m) hσ small
  refine ⟨H,K,Z,compactK,subK,offK,?_,image,disk,?_⟩
  · intro p far
    apply offK
    intro hp
    obtain ⟨z,hz,rfl⟩ := subK hp
    exact (not_lt.mpr far) (band z hz)
  · change (H.symm ∘ Z) '' closedBall 0 1=Ω
    rw [image_comp,disk,←image]
    ext p
    constructor
    · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
      rw [H.symm_apply_apply]
      exact hq
    · exact fun hp => ⟨H p,⟨p,hp,rfl⟩,H.symm_apply_apply p⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.reference_iff_handle,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.reference_disk,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.disk_of_admissible_flow_box] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.disk_of_admissible_flow_box
