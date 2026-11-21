import ExtendibilityPaper.SectionNine.BridgeTwoRimFlowBox

/-! Disk recognition in the explicit tilted flow box.

The box of `BridgeTwoRimFlowBox` is admissible, so every hypothesis of
`disk_of_admissible_flow_box` on the box is discharged. What remains is a
condition on the body alone: it agrees with the capped handle off the core
window around the rims, and at each of its frontier points in the core
window it has a local defining function with positive derivative along the
tilted direction `(c, ‖x‖⁻¹ • x)`. For `c ≠ 0` this direction is not radial.

A rounding whose local defining function is a monotone function of the wall
function and the cap function satisfies the condition for every tilt, since
the tilted direction is outward for both. The same holds for a rounding
which is monotone in the two face functions read through a diffeomorphism
of the ambient space, and the tested direction is then the image of the
tilted direction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry ReferenceFillet
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m
local notation "V" => Ambient (m+1)

theorem isClosed_coreWindow : IsClosed (coreWindow m) :=
  (isClosed_le (continuous_fst.abs.sub continuous_const).abs continuous_const).inter
    (isClosed_le (continuous_snd.norm.sub continuous_const).abs continuous_const)

theorem coreWindow_height {q : P} (hq : q ∈ coreWindow m) : q.1 ≠ 0 := by
  intro h
  have near : abs (|q.1| - 3) ≤ 1 / 64 := hq.1
  rw [h,abs_zero] at near
  have := (abs_le.mp near).1
  linarith

private theorem radius_le_sq (x : E) : abs (‖x‖ - 1) ≤ abs (‖x‖ ^ 2 - 1) := by
  rw [show ‖x‖ ^ 2 - 1 = (‖x‖ - 1) * (‖x‖ + 1) by ring,abs_mul,
    abs_of_pos (by linarith [norm_nonneg x] : 0 < ‖x‖ + 1)]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [norm_nonneg x])

/-- Off the core window the capped handle itself has a local defining
function near the center heights, positive on every direction which is
outward for both the wall function and the cap function. -/
theorem handleBody_local_cone {q : P} (wide : abs (|q.1| - 3) < 1 / 4) (off : q ∉ coreWindow m) :
    ∃ φ : P → ℝ, ContDiffAt ℝ ∞ φ q ∧ (∀ᶠ p in 𝓝 q, (p ∈ handleBody m ↔ φ p ≤ 0)) ∧
      ∀ v : P, 0 < fderiv ℝ wallFun q v → 0 < fderiv ℝ capFun q v → 0 < fderiv ℝ φ q v := by
  have scale : ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 8 ∧
      q ∉ {p : P | abs (|p.1| - 3) ≤ σ ∧ abs (‖p.2‖ ^ 2 - 1) ≤ 3 * σ} := by
    by_cases hs : abs (|q.1| - 3) ≤ 1 / 64
    · refine ⟨1 / 64,by norm_num,by norm_num,fun h => off ⟨hs,?_⟩⟩
      have sq : abs (‖q.2‖ ^ 2 - 1) ≤ 3 * (1 / 64) := h.2
      change abs (‖q.2‖ - 1) ≤ 3 / 64
      linarith [radius_le_sq q.2]
    · refine ⟨1 / 128,by norm_num,by norm_num,fun h => hs ?_⟩
      have near : abs (|q.1| - 3) ≤ 1 / 128 := h.1
      linarith
  obtain ⟨σ,hσ,small,away⟩ := scale
  obtain ⟨φ,smooth,loc,cone⟩ := fillet_local_cone (m:=m) hσ small wide
  have closedS : IsClosed {p : P | abs (|p.1| - 3) ≤ σ ∧ abs (‖p.2‖ ^ 2 - 1) ≤ 3 * σ} :=
    (isClosed_le (continuous_fst.abs.sub continuous_const).abs continuous_const).inter
      (isClosed_le ((continuous_snd.norm.pow 2).sub continuous_const).abs continuous_const)
  refine ⟨φ,smooth,?_,cone⟩
  filter_upwards [loc,closedS.isOpen_compl.mem_nhds away] with p hp out
  have notSeam : p ∉ seamZone m σ := fun h => out ⟨h.1.le,h.2⟩
  exact (fillet_agree hσ small p notSeam).symm.trans hp

/-- The tilted direction is outward for the wall function and for the cap
function at every point of the core window. -/
theorem tiltField_outward {c : ℝ} (hc : |c| ≤ 1 / 4) {q : P} (hq : q ∈ coreWindow m) :
    0 < fderiv ℝ wallFun q (tiltField c q) ∧ 0 < fderiv ℝ capFun q (tiltField c q) := by
  obtain ⟨⟨y,τ⟩,⟨hy,hτ⟩,rfl⟩ := coreWindow_subset_image hc hq
  have hy' : y ∈ twoRimBase m := twoRimCore_subset_base hy
  have hτc : τ ∈ Icc (61 / 64 : ℝ) (67 / 64) := hτ
  have hτ' : τ ∈ Ioo (3 / 4 : ℝ) (5 / 4) := ⟨by linarith [hτc.1],by linarith [hτc.2]⟩
  rw [←fderiv_twoRimChart_fibre c (twoRimBase_ne_zero hy') (by linarith [hτ'.1])]
  exact ⟨twoRimBox_wall_outward hc hy' hτ',twoRimBox_cap_outward hc hy' hτ'⟩

/-- A body which agrees with the capped handle off the core window and is
transverse to the tilted direction at its frontier points in the core
window is transverse to the whole tilted box. -/
theorem tilted_transverseBody {c : ℝ} (hc : |c| ≤ 1 / 4) {Ω : Set P} (closed : IsClosed Ω)
    (agree : ∀ p, p ∉ coreWindow m → (p ∈ Ω ↔ p ∈ handleBody m))
    (sign : ∀ q ∈ coreWindow m, q ∈ frontier Ω → ∃ φ : P → ℝ, ContDiffAt ℝ ∞ φ q ∧
      (∀ᶠ p in 𝓝 q, (p ∈ Ω ↔ φ p ≤ 0)) ∧ 0 < fderiv ℝ φ q (tiltField c q)) :
    TransverseBody (twoRimChart m c) (twoRimBase m) (3 / 4) (5 / 4) Ω where
  closed := closed
  sign := by
    intro y hy τ hτ fr
    by_cases core : twoRimChart m c (y,τ) ∈ coreWindow m
    · obtain ⟨φ,smooth,loc,up⟩ := sign _ core fr
      refine ⟨φ,smooth,loc,?_⟩
      rw [fderiv_twoRimChart_fibre c (twoRimBase_ne_zero hy) (by linarith [hτ.1])]
      exact up
    · obtain ⟨φ,smooth,loc,cone⟩ := handleBody_local_cone (m:=m)
        (lt_of_le_of_lt (twoRimBox_wide hc hy hτ) (by norm_num)) core
      refine ⟨φ,smooth,?_,
        cone _ (twoRimBox_wall_outward hc hy hτ) (twoRimBox_cap_outward hc hy hτ)⟩
      filter_upwards [loc,isClosed_coreWindow.isOpen_compl.mem_nhds core] with p hp out
      exact (agree p out).trans hp
  inside := by
    intro y hy
    obtain ⟨τ,hτ,mem,off⟩ := twoRimBox_inside hc hy
    exact ⟨τ,hτ,(agree _ off).mpr mem⟩
  outside := by
    intro y hy
    obtain ⟨τ,hτ,out,off⟩ := twoRimBox_outside hc hy
    exact ⟨τ,hτ,fun h => out ((agree _ off).mp h)⟩

/-- A monotone function of two functions is outward on every direction
which is outward for both. The profile `ψ` has nonnegative partial
derivatives with positive sum at the point. -/
theorem monotone_profile_outward {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W C φ : X → ℝ} {ψ : ℝ × ℝ → ℝ} {q : X} (dW : DifferentiableAt ℝ W q)
    (dC : DifferentiableAt ℝ C q) (dψ : DifferentiableAt ℝ ψ (W q,C q))
    (agree : φ =ᶠ[𝓝 q] fun p => ψ (W p,C p))
    (h1 : 0 ≤ fderiv ℝ ψ (W q,C q) (1,0)) (h2 : 0 ≤ fderiv ℝ ψ (W q,C q) (0,1))
    (pos : 0 < fderiv ℝ ψ (W q,C q) (1,0) + fderiv ℝ ψ (W q,C q) (0,1))
    {v : X} (hW : 0 < fderiv ℝ W q v) (hC : 0 < fderiv ℝ C q v) : 0 < fderiv ℝ φ q v := by
  have comp := dψ.hasFDerivAt.comp q (dW.hasFDerivAt.prodMk dC.hasFDerivAt)
  have eq := (comp.congr_of_eventuallyEq agree).fderiv
  rw [eq]
  have split : ((fderiv ℝ W q v,fderiv ℝ C q v) : ℝ × ℝ) =
      fderiv ℝ W q v • ((1:ℝ),(0:ℝ)) + fderiv ℝ C q v • ((0:ℝ),(1:ℝ)) := by
    ext <;> simp
  change 0 < fderiv ℝ ψ (W q,C q) (fderiv ℝ W q v,fderiv ℝ C q v)
  rw [split,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rcases h1.lt_or_eq with p1|z1
  · nlinarith [mul_pos hW p1,mul_nonneg hC.le h2]
  · have p2 : 0 < fderiv ℝ ψ (W q,C q) (0,1) := by linarith
    nlinarith [mul_pos hC p2,mul_nonneg hW.le h1]

variable [NeZero m]

/-- Disk recognition by the tilted direction. The body is closed, agrees
with the capped handle off the core window, and at each of its frontier
points in the core window has a local defining function with positive
derivative along `(c, ‖x‖⁻¹ • x)`. Then it is the image of the closed unit
ball under a global diffeomorphism. The identification with the fillet body
is supported in a compact subset of the window of radius one quarter around
the rims. Radial transversality is the case `c = 0` and is not assumed. -/
theorem disk_of_tilted_rounding {c : ℝ} (hc : |c| ≤ 1 / 4) {Ω : Set P} (closed : IsClosed Ω)
    (agree : ∀ p, p ∉ coreWindow m → (p ∈ Ω ↔ p ∈ handleBody m))
    (sign : ∀ q ∈ coreWindow m, q ∈ frontier Ω → ∃ φ : P → ℝ, ContDiffAt ℝ ∞ φ q ∧
      (∀ᶠ p in 𝓝 q, (p ∈ Ω ↔ φ p ≤ 0)) ∧ 0 < fderiv ℝ φ q (tiltField c q)) :
    ∃ (H : P ≃ₘ[ℝ] P) (K : Set P) (Z : V ≃ₘ[ℝ] P), IsCompact K ∧ K ⊆ rimWindow m (1 / 4) ∧
      (∀ p, p ∉ K → H p = p) ∧ H '' Ω = filletBody m (1 / 64) ∧
      Z '' closedBall 0 1 = filletBody m (1 / 64) ∧ (Z.trans H.symm) '' closedBall 0 1 = Ω := by
  have B := tilted_transverseBody (m:=m) hc closed agree sign
  have core := coreWindow_subset_image (m:=m) hc
  obtain ⟨H,K,Z,compactK,subK,fixed,image,disk,body⟩ :=
    disk_of_admissible_flow_box (twoRimChart m c) (contDiffOn_twoRimChart c)
      (contDiffOn_twoRimChart_symm c) isOpen_twoRimBase (twoRimBox_subset_source c) B
      isCompact_twoRimCore twoRimCore_subset_base (lo':=61 / 64) (hi':=67 / 64)
      (by norm_num) (by norm_num) (σ:=1 / 64) (by norm_num) (by norm_num)
      (fun p hp => agree p (fun h => hp (core h)))
      (seamZone_subset_coreWindow.trans core)
      (fun y hy τ hτ => lt_of_le_of_lt (twoRimBox_wide hc hy hτ) (by norm_num))
      (fun y hy τ hτ => ⟨twoRimBox_wall_outward hc hy hτ,twoRimBox_cap_outward hc hy hτ⟩)
      (fun y hy => by
        obtain ⟨τ,hτ,mem,off⟩ := twoRimBox_inside hc hy
        exact ⟨τ,hτ,mem,fun h => off (seamZone_subset_coreWindow h)⟩)
      (fun y hy => by
        obtain ⟨τ,hτ,out,off⟩ := twoRimBox_outside hc hy
        exact ⟨τ,hτ,out,fun h => off (seamZone_subset_coreWindow h)⟩)
  exact ⟨H,K,Z,compactK,subK.trans (twoRimBox_image_subset hc),fixed,image,disk,body⟩

/-- Disk recognition for roundings monotone in the two face functions. At
each frontier point in the core window the local defining function is, as a
germ, a function of the wall function and the cap function with nonnegative
partial derivatives of positive sum. The sign along the tilted direction is
derived, for the tilt `1/4`. -/
theorem disk_of_face_monotone_rounding {Ω : Set P} (closed : IsClosed Ω)
    (agree : ∀ p, p ∉ coreWindow m → (p ∈ Ω ↔ p ∈ handleBody m))
    (profile : ∀ q ∈ coreWindow m, q ∈ frontier Ω → ∃ (φ : P → ℝ) (ψ : ℝ × ℝ → ℝ),
      ContDiffAt ℝ ∞ φ q ∧ (∀ᶠ p in 𝓝 q, (p ∈ Ω ↔ φ p ≤ 0)) ∧
      DifferentiableAt ℝ ψ (wallFun q,capFun q) ∧
      φ =ᶠ[𝓝 q] (fun p => ψ (wallFun p,capFun p)) ∧
      0 ≤ fderiv ℝ ψ (wallFun q,capFun q) (1,0) ∧ 0 ≤ fderiv ℝ ψ (wallFun q,capFun q) (0,1) ∧
      0 < fderiv ℝ ψ (wallFun q,capFun q) (1,0) + fderiv ℝ ψ (wallFun q,capFun q) (0,1)) :
    ∃ Z : V ≃ₘ[ℝ] P, Z '' closedBall 0 1 = Ω := by
  have hc : |(1 / 4 : ℝ)| ≤ 1 / 4 := by rw [abs_of_pos (by norm_num)]
  obtain ⟨H,-,Z,-,-,-,-,-,body⟩ := disk_of_tilted_rounding (m:=m) hc closed agree (by
    intro q hq fr
    obtain ⟨φ,ψ,smooth,loc,dψ,germ,h1,h2,pos⟩ := profile q hq fr
    have dW := (contDiff_wallFun (m:=m)).contDiffAt.differentiableAt (x:=q) (by simp)
    have dC := (contDiffAt_capFun (m:=m) (coreWindow_height hq)).differentiableAt (by simp)
    exact ⟨φ,smooth,loc,monotone_profile_outward dW dC dψ germ h1 h2 pos
      (tiltField_outward hc hq).1 (tiltField_outward hc hq).2⟩)
  exact ⟨Z.trans H.symm,body⟩

/-- Disk recognition for a rounding given in another corner collar. The
collar is a diffeomorphism `Ψ` of the ambient space. The body agrees with
the image of the capped handle off the image of the core window, and at
each of its frontier points in that image its local defining function is a
monotone function of the two face functions read through `Ψ`. The model box
is transported by `Ψ`, and the sign is taken along the image of the tilted
direction. No comparison of `Ψ` with the model chart is needed. -/
theorem disk_of_collar_monotone_rounding (Ψ : P ≃ₘ[ℝ] P) {Ω : Set P} (closed : IsClosed Ω)
    (agree : ∀ p, p ∉ coreWindow m → (Ψ p ∈ Ω ↔ p ∈ handleBody m))
    (profile : ∀ p ∈ coreWindow m, Ψ p ∈ frontier Ω → ∃ (φ : P → ℝ) (ψ : ℝ × ℝ → ℝ),
      ContDiffAt ℝ ∞ φ (Ψ p) ∧ (∀ᶠ q in 𝓝 (Ψ p), (q ∈ Ω ↔ φ q ≤ 0)) ∧
      DifferentiableAt ℝ ψ (wallFun p,capFun p) ∧
      φ =ᶠ[𝓝 (Ψ p)] (fun q => ψ (wallFun (Ψ.symm q),capFun (Ψ.symm q))) ∧
      0 ≤ fderiv ℝ ψ (wallFun p,capFun p) (1,0) ∧ 0 ≤ fderiv ℝ ψ (wallFun p,capFun p) (0,1) ∧
      0 < fderiv ℝ ψ (wallFun p,capFun p) (1,0) + fderiv ℝ ψ (wallFun p,capFun p) (0,1)) :
    ∃ Z : V ≃ₘ[ℝ] P, Z '' closedBall 0 1 = Ω := by
  have cΨ : Continuous Ψ := Ψ.continuous
  obtain ⟨Z,body⟩ := disk_of_face_monotone_rounding (m:=m) (Ω:=Ψ ⁻¹' Ω)
    (closed.preimage cΨ) agree (by
      intro p hp fr
      have frΩ : Ψ p ∈ frontier Ω := by
        have h := Ψ.toHomeomorph.preimage_frontier Ω
        have mem : p ∈ Ψ.toHomeomorph ⁻¹' frontier Ω := by rw [h]; exact fr
        exact mem
      obtain ⟨φ,ψ,smooth,loc,dψ,germ,h1,h2,pos⟩ := profile p hp frΩ
      refine ⟨φ ∘ Ψ,ψ,smooth.comp p Ψ.contMDiff.contDiff.contDiffAt,
        cΨ.continuousAt.eventually loc,dψ,?_,h1,h2,pos⟩
      filter_upwards [cΨ.continuousAt.eventually germ] with r hr
      change φ (Ψ r) = ψ (wallFun r,capFun r)
      rw [hr,Ψ.symm_apply_apply])
  refine ⟨Z.trans Ψ,?_⟩
  change (Ψ ∘ Z) '' closedBall 0 1 = Ω
  rw [image_comp,body]
  exact image_preimage_eq Ω Ψ.surjective

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {f : ImmersedRegion (m+1) M N}

/-- The unmarked two-holed disk presentation of the source of a standard
handle presentation whose capped body agrees with the capped handle off the
core window and is transverse to the tilted direction at its frontier
points in the core window. -/
theorem StandardHandlePresentation.puncturedPresentation_of_tilted_rounding [T2Space M]
    [CompactSpace M] (A : StandardHandlePresentation f) {c : ℝ} (hc : |c| ≤ 1 / 4)
    (agree : ∀ p, p ∉ coreWindow m → (p ∈ A.cappedBody ↔ p ∈ handleBody m))
    (sign : ∀ q ∈ coreWindow m, q ∈ frontier A.cappedBody → ∃ φ : P → ℝ,
      ContDiffAt ℝ ∞ φ q ∧ (∀ᶠ p in 𝓝 q, (p ∈ A.cappedBody ↔ φ p ≤ 0)) ∧
      0 < fderiv ℝ φ q (tiltField c q)) :
    Nonempty (PuncturedPresentation (m+1) M N) := by
  obtain ⟨H,-,Z,-,-,-,-,-,body⟩ :=
    disk_of_tilted_rounding (m:=m) hc A.compact_cappedBody.isClosed agree sign
  exact A.puncturedPresentation_of_disk ⟨Z.trans H.symm,body⟩

/-- The same presentation for a capped body whose rounding is monotone in
the wall function and the cap function. -/
theorem StandardHandlePresentation.puncturedPresentation_of_face_monotone_rounding [T2Space M]
    [CompactSpace M] (A : StandardHandlePresentation f)
    (agree : ∀ p, p ∉ coreWindow m → (p ∈ A.cappedBody ↔ p ∈ handleBody m))
    (profile : ∀ q ∈ coreWindow m, q ∈ frontier A.cappedBody →
      ∃ (φ : P → ℝ) (ψ : ℝ × ℝ → ℝ), ContDiffAt ℝ ∞ φ q ∧
      (∀ᶠ p in 𝓝 q, (p ∈ A.cappedBody ↔ φ p ≤ 0)) ∧
      DifferentiableAt ℝ ψ (wallFun q,capFun q) ∧
      φ =ᶠ[𝓝 q] (fun p => ψ (wallFun p,capFun p)) ∧
      0 ≤ fderiv ℝ ψ (wallFun q,capFun q) (1,0) ∧ 0 ≤ fderiv ℝ ψ (wallFun q,capFun q) (0,1) ∧
      0 < fderiv ℝ ψ (wallFun q,capFun q) (1,0) + fderiv ℝ ψ (wallFun q,capFun q) (0,1)) :
    Nonempty (PuncturedPresentation (m+1) M N) :=
  A.puncturedPresentation_of_disk
    (disk_of_face_monotone_rounding (m:=m) A.compact_cappedBody.isClosed agree profile)

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.tilted_transverseBody,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.monotone_profile_outward,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.disk_of_tilted_rounding,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.disk_of_face_monotone_rounding,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.disk_of_collar_monotone_rounding,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_tilted_rounding,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_face_monotone_rounding] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_face_monotone_rounding
