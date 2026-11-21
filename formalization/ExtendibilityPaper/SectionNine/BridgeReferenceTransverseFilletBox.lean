import ExtendibilityPaper.SectionNine.BridgeReferenceTransverseFillet
import ExtendibilityPaper.SectionNine.BridgeHandleUnmarkedRecognition

/-! The fillet reference body in an outward flow box.

Near the two rims every point has a local defining function of the fillet
body which is positive on each direction outward for both the wall function
and the cap function. In the seam bands it is the smooth union, and off
them it is the unmodified wall or cap function.

A field which is outward for both functions on the two rims is outward for
both on a window around the rims, with one radius for all rim points. For a
flow box in such a window the fillet body is transverse, at every scale.
The scale only has to be small enough for the seam zone to lie in the
compact part of the box.

A body transverse to an admissible flow box, which agrees with the capped
handle off the compact part of the box, is therefore a disk. Neither radial
transversality of that body nor a reference disk is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ReferenceFillet
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m
local notation "V" => Ambient (m+1)

/-- The window of radius `ε` around the two rims. -/
def rimWindow (m : ℕ) (ε : ℝ) : Set (ℝ × Ambient m) :=
  {q | abs (|q.1| - 3) < ε ∧ abs (‖q.2‖ - 1) < ε}

/-- A local defining function of the fillet body at every point near the
center heights. Its derivative is positive on every direction which is
outward for both the wall function and the cap function. In the seam bands
it is the smooth union. Off them the fillet body is the unmodified capped
handle and the function is the wall function or the cap function. -/
theorem fillet_local_cone {σ : ℝ} (hσ : 0 < σ) (small : σ ≤ 1 / 8) {q : P}
    (wide : abs (|q.1| - 3) < 1 / 4) :
    ∃ φ : P → ℝ, ContDiffAt ℝ ∞ φ q ∧ (∀ᶠ p in 𝓝 q, (p ∈ filletBody m σ ↔ φ p ≤ 0)) ∧
      ∀ v : P, 0 < fderiv ℝ wallFun q v → 0 < fderiv ℝ capFun q v → 0 < fderiv ℝ φ q v := by
  have height : q.1 ≠ 0 := by
    intro h
    rw [h,abs_zero] at wide
    have := (abs_lt.mp wide).1
    linarith
  have level : Continuous (fun p : P => |p.1|) := continuous_fst.abs
  by_cases seam : abs (|q.1| - 3) < 2 * σ
  · refine ⟨filletFun σ,contDiffAt_filletFun σ height,?_,
      fun v hW hC => filletFun_outward hσ.ne' height hW hC⟩
    have openBand : IsOpen {p : P | abs (|p.1| - 3) < 2 * σ} :=
      isOpen_lt (level.sub continuous_const).abs continuous_const
    filter_upwards [openBand.mem_nhds seam] with p hp
    exact fillet_band hσ small p.1 p.2 hp
  · have far : 2 * σ ≤ abs (|q.1| - 3) := not_lt.mp seam
    rcases le_abs.mp far with pos|neg
    · refine ⟨capFun,contDiffAt_capFun height,?_,fun v _ hC => hC⟩
      have openSide : IsOpen {p : P | 3 + σ < |p.1|} := isOpen_lt continuous_const level
      filter_upwards [openSide.mem_nhds (show 3 + σ < |q.1| by linarith)] with p hp
      have hp' : 3 + σ < |p.1| := hp
      rw [show p = (p.1,p.2) from rfl,
        fillet_outside hσ small p.1 p.2 (le_abs.mpr (Or.inl (by linarith))),
        handleBody_iff_cap p.2 (by linarith)]
    · refine ⟨wallFun,contDiff_wallFun.contDiffAt,?_,fun v hW _ => hW⟩
      have openSide : IsOpen {p : P | |p.1| < 3 - σ} := isOpen_lt level continuous_const
      filter_upwards [openSide.mem_nhds (show |q.1| < 3 - σ by linarith)] with p hp
      have hp' : |p.1| < 3 - σ := hp
      rw [show p = (p.1,p.2) from rfl,
        fillet_outside hσ small p.1 p.2 (le_abs.mpr (Or.inr (by linarith))),
        handleBody_iff_wall p.2 (by linarith)]

/-- The seam zone at scale `σ` lies in every rim window of radius above
`3 σ`. -/
theorem seamZone_subset_rimWindow {σ ε : ℝ} (hσ : 0 < σ) (fit : 3 * σ < ε) :
    seamZone m σ ⊆ rimWindow m ε := by
  rintro ⟨t,x⟩ ⟨near,radius⟩
  have near' : abs (|t| - 3) < σ := near
  have radius' : abs (‖x‖ ^ 2 - 1) ≤ 3 * σ := radius
  refine ⟨by linarith,?_⟩
  have factor : abs (‖x‖ ^ 2 - 1) = abs (‖x‖ - 1) * (‖x‖ + 1) := by
    rw [show ‖x‖ ^ 2 - 1 = (‖x‖ - 1) * (‖x‖ + 1) by ring,abs_mul,
      abs_of_pos (by linarith [norm_nonneg x] : 0 < ‖x‖ + 1)]
  have step : abs (‖x‖ - 1) ≤ abs (‖x‖ - 1) * (‖x‖ + 1) :=
    le_mul_of_one_le_right (abs_nonneg _) (by linarith [norm_nonneg x])
  change abs (‖x‖ - 1) < ε
  linarith

theorem isCompact_attachingRims : IsCompact (attachingRims m) :=
  (Set.toFinite ({-3,3} : Set ℝ)).isCompact.prod (isCompact_sphere (0:E) 1)

/-- Every point of a rim window of radius at most one half lies within that
radius of a rim point. -/
theorem rimWindow_subset_thickening {δ : ℝ} (half : δ ≤ 1 / 2) :
    rimWindow m δ ⊆ thickening δ (attachingRims m) := by
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  have ht' : abs (|t| - 3) < δ := ht
  have hx' : abs (‖x‖ - 1) < δ := hx
  have pos : 0 < ‖x‖ := by linarith [(abs_lt.mp hx').1]
  rw [mem_thickening_iff]
  have unit : ‖x‖⁻¹ • x ∈ sphere (0:E) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ pos.ne']
  have radial : dist x (‖x‖⁻¹ • x) = abs (‖x‖ - 1) := by
    have split : x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x := by rw [sub_smul,one_smul]
    rw [dist_eq_norm,split,norm_smul,Real.norm_eq_abs,
      ←abs_of_pos pos,←abs_mul,abs_of_pos pos]
    congr 1
    field_simp
  by_cases sign : 0 ≤ t
  · refine ⟨((3:ℝ),‖x‖⁻¹ • x),⟨by simp,unit⟩,?_⟩
    rw [Prod.dist_eq,max_lt_iff]
    refine ⟨?_,by rw [radial]; exact hx'⟩
    change dist t 3 < δ
    rw [Real.dist_eq]
    rwa [abs_of_nonneg sign] at ht'
  · refine ⟨((-3:ℝ),‖x‖⁻¹ • x),⟨by simp,unit⟩,?_⟩
    rw [Prod.dist_eq,max_lt_iff]
    refine ⟨?_,by rw [radial]; exact hx'⟩
    change dist t (-3) < δ
    rw [Real.dist_eq]
    rw [abs_of_neg (not_le.mp sign)] at ht'
    rwa [show t - -3 = -(-t - 3) by ring,abs_neg]

/-- An outward field on the two rims is outward on a window. The field is
continuous on an open set containing the rims, and on the rims it is
outward for the wall function and for the cap function. Then one radius
works at every rim point: on the window of that radius the field is outward
for both functions. -/
theorem exists_admissible_window {O : Set P} (openO : IsOpen O) (rims : attachingRims m ⊆ O)
    {ν : P → P} (cν : ContinuousOn ν O)
    (outward : ∀ q ∈ attachingRims m,
      0 < fderiv ℝ wallFun q (ν q) ∧ 0 < fderiv ℝ capFun q (ν q)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ q ∈ rimWindow m ε,
      q ∈ O ∧ 0 < fderiv ℝ wallFun q (ν q) ∧ 0 < fderiv ℝ capFun q (ν q) := by
  let T : Set P := O ∩ {q | q.1 ≠ 0}
  have openOff : IsOpen {q : P | q.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have openT : IsOpen T := openO.inter openOff
  have cνT : ContinuousOn ν T := cν.mono inter_subset_left
  have cW : ContinuousOn (fun q : P => fderiv ℝ wallFun q (ν q)) T :=
    ((contDiff_wallFun (m:=m)).continuous_fderiv (by simp)).continuousOn.clm_apply cνT
  have smoothCap : ContDiffOn ℝ ∞ (capFun (m:=m)) {q : P | q.1 ≠ 0} :=
    fun q hq => (contDiffAt_capFun hq).contDiffWithinAt
  have cC : ContinuousOn (fun q : P => fderiv ℝ capFun q (ν q)) T :=
    ((smoothCap.continuousOn_fderiv_of_isOpen openOff (by simp)).mono inter_subset_right).clm_apply
      cνT
  let U : Set P := (T ∩ (fun q : P => fderiv ℝ wallFun q (ν q)) ⁻¹' Ioi 0) ∩
    (T ∩ (fun q : P => fderiv ℝ capFun q (ν q)) ⁻¹' Ioi 0)
  have openU : IsOpen U :=
    (cW.isOpen_inter_preimage openT isOpen_Ioi).inter (cC.isOpen_inter_preimage openT isOpen_Ioi)
  have rimsU : attachingRims m ⊆ U := by
    intro q hq
    have height : q.1 ≠ 0 := by
      rcases hq.1 with h|h
      · rw [h]; norm_num
      · rw [mem_singleton_iff.mp h]; norm_num
    exact ⟨⟨⟨rims hq,height⟩,(outward q hq).1⟩,⟨⟨rims hq,height⟩,(outward q hq).2⟩⟩
  obtain ⟨δ,hδ,inside⟩ := isCompact_attachingRims.exists_thickening_subset_open openU rimsU
  refine ⟨min δ (1 / 4),lt_min hδ (by norm_num),min_le_right _ _,?_⟩
  intro q hq
  have window : q ∈ rimWindow m δ :=
    ⟨hq.1.trans_le (min_le_left _ _),hq.2.trans_le (min_le_left _ _)⟩
  have near : q ∈ thickening (min δ (1 / 4)) (attachingRims m) :=
    rimWindow_subset_thickening ((min_le_right _ _).trans (by norm_num)) hq
  have mem := inside (thickening_mono (min_le_left _ _) _ near)
  exact ⟨mem.1.1.1,mem.1.2,mem.2.2⟩

/-- The fillet body near the rims in the direction of an outward field.
With the window of `exists_admissible_window`, at every scale whose seam
zone fits in the window, the whole modification lies in the window and
every point of the window has a local defining function of the fillet body
with positive derivative along the field. This includes the unmodified
wall and cap faces off the seam bands. -/
theorem exists_fillet_window {O : Set P} (openO : IsOpen O) (rims : attachingRims m ⊆ O)
    {ν : P → P} (cν : ContinuousOn ν O)
    (outward : ∀ q ∈ attachingRims m,
      0 < fderiv ℝ wallFun q (ν q) ∧ 0 < fderiv ℝ capFun q (ν q)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 / 8 → 3 * σ < ε →
      seamZone m σ ⊆ rimWindow m ε ∧
      (∀ q, q ∉ rimWindow m ε → (q ∈ filletBody m σ ↔ q ∈ handleBody m)) ∧
      ∀ q ∈ rimWindow m ε, ∃ φ : P → ℝ, ContDiffAt ℝ ∞ φ q ∧
        (∀ᶠ p in 𝓝 q, (p ∈ filletBody m σ ↔ φ p ≤ 0)) ∧ 0 < fderiv ℝ φ q (ν q) := by
  obtain ⟨ε,hε,quarter,window⟩ := exists_admissible_window openO rims cν outward
  refine ⟨ε,hε,quarter,?_⟩
  intro σ hσ small fit
  have zone := seamZone_subset_rimWindow (m:=m) hσ fit
  refine ⟨zone,fun q hq => fillet_agree hσ small q (fun h => hq (zone h)),?_⟩
  intro q hq
  obtain ⟨φ,smooth,loc,cone⟩ := fillet_local_cone (m:=m) hσ small (q:=q) (by linarith [hq.1])
  exact ⟨φ,smooth,loc,cone (ν q) (window q hq).2.1 (window q hq).2.2⟩

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ Y] in
/-- The fillet body is transverse to every admissible flow box near the
rims. The box lies near the center heights, its fibre direction is outward
for the wall function and for the cap function at every point of the box,
and every fibre has a point of the capped handle and a point off it, both
off the seam zone. No relation between the scale and the box is needed. -/
theorem filletBody_transverse (κ : OpenPartialHomeomorph (Y × ℝ) P) {Γ : Set Y} {lo hi σ : ℝ}
    (hσ : 0 < σ) (small : σ ≤ 1 / 8)
    (wide : ∀ y ∈ Γ, ∀ τ ∈ Ioo lo hi, abs (|(κ (y,τ)).1| - 3) < 1 / 4)
    (admissible : ∀ y ∈ Γ, ∀ τ ∈ Ioo lo hi,
      0 < fderiv ℝ wallFun (κ (y,τ)) (fderiv ℝ κ (y,τ) (0,1)) ∧
      0 < fderiv ℝ capFun (κ (y,τ)) (fderiv ℝ κ (y,τ) (0,1)))
    (inside : ∀ y ∈ Γ, ∃ τ ∈ Ioo lo hi, κ (y,τ) ∈ handleBody m ∧ κ (y,τ) ∉ seamZone m σ)
    (outside : ∀ y ∈ Γ, ∃ τ ∈ Ioo lo hi, κ (y,τ) ∉ handleBody m ∧ κ (y,τ) ∉ seamZone m σ) :
    TransverseBody κ Γ lo hi (filletBody m σ) where
  closed := (isCompact_filletBody hσ small).isClosed
  sign := by
    intro y hy τ hτ _
    obtain ⟨φ,smooth,loc,cone⟩ := fillet_local_cone (m:=m) hσ small (wide y hy τ hτ)
    exact ⟨φ,smooth,loc,cone _ (admissible y hy τ hτ).1 (admissible y hy τ hτ).2⟩
  inside := by
    intro y hy
    obtain ⟨τ,hτ,mem,off⟩ := inside y hy
    exact ⟨τ,hτ,(fillet_agree hσ small _ off).mpr mem⟩
  outside := by
    intro y hy
    obtain ⟨τ,hτ,out,off⟩ := outside y hy
    exact ⟨τ,hτ,fun h => out ((fillet_agree hσ small _ off).mp h)⟩

variable [NeZero m]

/-- Disk recognition in an admissible flow box. The body is transverse to
the box and agrees with the capped handle off the image of the compact part
`C × [lo',hi']`, which contains the seam zone at scale `σ`. The box is
admissible as in `filletBody_transverse`. Then a diffeomorphism supported in
a compact subset of the box maps the body onto the fillet body, the fillet
body is the image of the closed unit ball under a global diffeomorphism,
and hence so is the body. The body is not assumed radially transverse, and
no reference disk is assumed. -/
theorem disk_of_admissible_flow_box (κ : OpenPartialHomeomorph (Y × ℝ) P)
    (sκ : ContDiffOn ℝ ∞ κ κ.source) (sκ' : ContDiffOn ℝ ∞ κ.symm κ.target)
    {Γ : Set Y} (openΓ : IsOpen Γ) {lo hi : ℝ} (box : Γ ×ˢ Ioo lo hi ⊆ κ.source)
    {Ω : Set P} (B : TransverseBody κ Γ lo hi Ω)
    {C : Set Y} (compactC : IsCompact C) (subC : C ⊆ Γ) {lo' hi' : ℝ} (hlo : lo < lo')
    (hhi : hi' < hi) {σ : ℝ} (hσ : 0 < σ) (small : σ ≤ 1 / 8)
    (agree : ∀ p, p ∉ κ '' (C ×ˢ Icc lo' hi') → (p ∈ Ω ↔ p ∈ handleBody m))
    (seam : seamZone m σ ⊆ κ '' (C ×ˢ Icc lo' hi'))
    (wide : ∀ y ∈ Γ, ∀ τ ∈ Ioo lo hi, abs (|(κ (y,τ)).1| - 3) < 1 / 4)
    (admissible : ∀ y ∈ Γ, ∀ τ ∈ Ioo lo hi,
      0 < fderiv ℝ wallFun (κ (y,τ)) (fderiv ℝ κ (y,τ) (0,1)) ∧
      0 < fderiv ℝ capFun (κ (y,τ)) (fderiv ℝ κ (y,τ) (0,1)))
    (inside : ∀ y ∈ Γ, ∃ τ ∈ Ioo lo hi, κ (y,τ) ∈ handleBody m ∧ κ (y,τ) ∉ seamZone m σ)
    (outside : ∀ y ∈ Γ, ∃ τ ∈ Ioo lo hi, κ (y,τ) ∉ handleBody m ∧ κ (y,τ) ∉ seamZone m σ) :
    ∃ (H : P ≃ₘ[ℝ] P) (K : Set P) (Z : V ≃ₘ[ℝ] P), IsCompact K ∧
      K ⊆ κ '' (Γ ×ˢ Ioo lo hi) ∧ (∀ p, p ∉ K → H p = p) ∧ H '' Ω = filletBody m σ ∧
      Z '' closedBall 0 1 = filletBody m σ ∧ (Z.trans H.symm) '' closedBall 0 1 = Ω := by
  have B' := filletBody_transverse (m:=m) κ hσ small wide admissible inside outside
  have agree' : ∀ p, p ∉ κ '' (C ×ˢ Icc lo' hi') → (p ∈ Ω ↔ p ∈ filletBody m σ) :=
    fun p hp => (agree p hp).trans (fillet_agree hσ small p (fun h => hp (seam h))).symm
  obtain ⟨H,K,compactK,subK,fixed,-,image⟩ :=
    exists_flow_box_change κ sκ sκ' openΓ box B B' compactC subC hlo hhi agree'
  obtain ⟨Z,disk⟩ := filletBody_diskEmbedding (m:=m) hσ small
  refine ⟨H,K,Z,compactK,subK,fixed,image,disk,?_⟩
  change (H.symm ∘ Z) '' closedBall 0 1 = Ω
  rw [image_comp,disk,←image]
  exact H.toEquiv.symm_image_image Ω

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {f : ImmersedRegion (m+1) M N}

/-- The unmarked two-holed disk presentation of the source of a standard
handle presentation whose capped body is transverse to an admissible flow
box and agrees with the capped handle off the compact part of the box. The
rounding of the source is tested only along the fibres of the box. -/
theorem StandardHandlePresentation.puncturedPresentation_of_flow_box [T2Space M]
    [CompactSpace M] (A : StandardHandlePresentation f)
    (κ : OpenPartialHomeomorph (Y × ℝ) P)
    (sκ : ContDiffOn ℝ ∞ κ κ.source) (sκ' : ContDiffOn ℝ ∞ κ.symm κ.target)
    {Γ : Set Y} (openΓ : IsOpen Γ) {lo hi : ℝ} (box : Γ ×ˢ Ioo lo hi ⊆ κ.source)
    (B : TransverseBody κ Γ lo hi A.cappedBody)
    {C : Set Y} (compactC : IsCompact C) (subC : C ⊆ Γ) {lo' hi' : ℝ} (hlo : lo < lo')
    (hhi : hi' < hi) {σ : ℝ} (hσ : 0 < σ) (small : σ ≤ 1 / 8)
    (agree : ∀ p, p ∉ κ '' (C ×ˢ Icc lo' hi') → (p ∈ A.cappedBody ↔ p ∈ handleBody m))
    (seam : seamZone m σ ⊆ κ '' (C ×ˢ Icc lo' hi'))
    (wide : ∀ y ∈ Γ, ∀ τ ∈ Ioo lo hi, abs (|(κ (y,τ)).1| - 3) < 1 / 4)
    (admissible : ∀ y ∈ Γ, ∀ τ ∈ Ioo lo hi,
      0 < fderiv ℝ wallFun (κ (y,τ)) (fderiv ℝ κ (y,τ) (0,1)) ∧
      0 < fderiv ℝ capFun (κ (y,τ)) (fderiv ℝ κ (y,τ) (0,1)))
    (inside : ∀ y ∈ Γ, ∃ τ ∈ Ioo lo hi, κ (y,τ) ∈ handleBody m ∧ κ (y,τ) ∉ seamZone m σ)
    (outside : ∀ y ∈ Γ, ∃ τ ∈ Ioo lo hi, κ (y,τ) ∉ handleBody m ∧ κ (y,τ) ∉ seamZone m σ) :
    Nonempty (PuncturedPresentation (m+1) M N) := by
  obtain ⟨H,-,Z,-,-,-,-,-,body⟩ := disk_of_admissible_flow_box κ sκ sκ' openΓ box B compactC
    subC hlo hhi hσ small agree seam wide admissible inside outside
  exact A.puncturedPresentation_of_disk ⟨Z.trans H.symm,body⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ReferenceFillet

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ReferenceFillet.fillet_local_cone,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ReferenceFillet.exists_admissible_window,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ReferenceFillet.exists_fillet_window,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ReferenceFillet.filletBody_transverse,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ReferenceFillet.disk_of_admissible_flow_box,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ReferenceFillet.StandardHandlePresentation.puncturedPresentation_of_flow_box] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ReferenceFillet.StandardHandlePresentation.puncturedPresentation_of_flow_box
