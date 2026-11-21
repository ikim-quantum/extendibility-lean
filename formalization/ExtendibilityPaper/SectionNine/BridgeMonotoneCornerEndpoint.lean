import ExtendibilityPaper.SectionNine.BridgeTwoRimFlowBoxCriterion
import ExtendibilityPaper.SectionNine.BridgeRimChartTransition
import ExtendibilityPaper.SectionNine.BridgeCompactRimRescaling

/-! Disk recognition for a monotone corner rounding in its own tubular
chart.

The chart `κ` is a smooth tubular chart of the two rims: its base is a
compact manifold, its fibre is the plane of the two corner coordinates, and
its zero section is the rim. In the chart the capped handle is the raw
corner: the union of the two closed half planes. The body is the
nonpositive set of a monotone profile of the two corner coordinates on the
unit disks, and the capped handle off them. The profile cuts out the raw
corner on the outer half of the unit disks.

Nothing is assumed about the free rounded wall of the body beyond this: no
sign of a derivative in any physical direction, no radial transversality,
and no disk. The size of the rounding is not related to the physical handle
chart.

The tilted direction is outward for the wall and cap functions on the rims.
By the change of corner chart it is outward for the two corner coordinates
on a metric neighborhood of the rims, whose radius depends on `κ`. The
rounding is shrunk along the normal disks of `κ` into that neighborhood.
The shrunk body has the profile of the rescaled coordinates near the rims
and is the capped handle elsewhere, so it passes the tilted test and is a
disk. The original body is its image under the inverse rescaling. -/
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

/-- Near the center heights the capped handle is the union of the
nonpositive sets of the wall function and the cap function. -/
theorem handleBody_iff_union {q : P} (near : abs (|q.1| - 3) < 1 / 4) :
    q ∈ handleBody m ↔ wallFun q ≤ 0 ∨ capFun q ≤ 0 := by
  obtain ⟨t,x⟩ := q
  have near' : abs (|t| - 3) < 1 / 4 := near
  by_cases h3 : |t| ≤ 3
  · rw [handleBody_iff_wall x h3]
    refine ⟨Or.inl,?_⟩
    rintro (h|h)
    · exact h
    · have gap := gap_le (m:=m) x h3
      linarith
  · have h3' : 3 < |t| := not_le.mp h3
    rw [handleBody_iff_cap x h3']
    refine ⟨Or.inr,?_⟩
    rintro (h|h)
    · have gap := gap_ge (m:=m) x h3'.le (by linarith [(abs_lt.mp near').2])
      linarith
    · exact h

/-- The wall function and the cap function vanish on the rims. -/
theorem faces_zero_of_rim {p : P} (hp : p ∈ attachingRims m) : wallFun p = 0 ∧ capFun p = 0 := by
  obtain ⟨t,x⟩ := p
  have norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2
  have height : |t| = 3 := by
    rcases hp.1 with h|h
    · have h' : t = -3 := h
      rw [h']; norm_num
    · have h' : t = 3 := h
      rw [h']; norm_num
  have sq : (t / 3) ^ 2 = 1 := by
    rw [div_pow,←sq_abs,height]; norm_num
  constructor
  · change ‖x‖ ^ 2 - (2 - (t / 3) ^ 2) ^ 2 = 0
    rw [norm,sq]; norm_num
  · change (|t| - 3) ^ 2 + ‖x‖ ^ 2 - 1 = 0
    rw [norm,height]; norm_num

/-- Off the rims the capped handle has a local defining function near the
center heights which is positive on every direction outward for both the
wall function and the cap function. -/
theorem handleBody_local_cone_off_rim {q : P} (wide : abs (|q.1| - 3) < 1 / 4)
    (off : q ∉ attachingRims m) :
    ∃ φ : P → ℝ, ContDiffAt ℝ ∞ φ q ∧ (∀ᶠ p in 𝓝 q, (p ∈ handleBody m ↔ φ p ≤ 0)) ∧
      ∀ v : P, 0 < fderiv ℝ wallFun q v → 0 < fderiv ℝ capFun q v → 0 < fderiv ℝ φ q v := by
  have scale : ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 8 ∧
      q ∉ {p : P | abs (|p.1| - 3) ≤ σ ∧ abs (‖p.2‖ ^ 2 - 1) ≤ 3 * σ} := by
    by_cases hs : abs (|q.1| - 3) = 0
    · have height : |q.1| = 3 := by linarith [abs_eq_zero.mp hs]
      have radius : 0 < abs (‖q.2‖ ^ 2 - 1) := by
        rw [abs_pos]
        intro h
        apply off
        have one : ‖q.2‖ = 1 := by nlinarith [norm_nonneg q.2]
        refine ⟨?_,mem_sphere_zero_iff_norm.mpr one⟩
        rcases abs_eq (by norm_num : (0:ℝ) ≤ 3) |>.mp height with h'|h'
        · exact Or.inr h'
        · exact Or.inl h'
      refine ⟨min (abs (‖q.2‖ ^ 2 - 1) / 6) (1 / 8),lt_min (by positivity) (by norm_num),
        min_le_right _ _,fun h => ?_⟩
      have bound : abs (‖q.2‖ ^ 2 - 1) ≤ 3 * min (abs (‖q.2‖ ^ 2 - 1) / 6) (1 / 8) := h.2
      have := min_le_left (abs (‖q.2‖ ^ 2 - 1) / 6) (1 / 8)
      linarith
    · have pos : 0 < abs (|q.1| - 3) := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hs)
      refine ⟨min (abs (|q.1| - 3) / 2) (1 / 8),lt_min (by positivity) (by norm_num),
        min_le_right _ _,fun h => ?_⟩
      have bound : abs (|q.1| - 3) ≤ min (abs (|q.1| - 3) / 2) (1 / 8) := h.1
      have := min_le_left (abs (|q.1| - 3) / 2) (1 / 8)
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

/-- A metric neighborhood of the rims of radius at most `1/64` lies in the
core window. -/
theorem thickening_rims_subset_coreWindow {δ : ℝ} (small : δ ≤ 1 / 64) :
    thickening δ (attachingRims m) ⊆ coreWindow m := by
  intro q hq
  obtain ⟨p,hp,near⟩ := mem_thickening_iff.mp hq
  have norm : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2
  have height : |p.1| = 3 := by
    rcases hp.1 with h|h
    · rw [h]; norm_num
    · rw [mem_singleton_iff.mp h]; norm_num
  rw [Prod.dist_eq,max_lt_iff] at near
  constructor
  · change abs (|q.1| - 3) ≤ 1 / 64
    have h := abs_abs_sub_abs_le_abs_sub q.1 p.1
    rw [height] at h
    have d : |q.1 - p.1| < δ := by rw [←Real.dist_eq]; exact near.1
    linarith
  · change abs (‖q.2‖ - 1) ≤ 3 / 64
    have h := abs_norm_sub_norm_le q.2 p.2
    rw [norm] at h
    have d : ‖q.2 - p.2‖ < δ := by rw [←dist_eq_norm]; exact near.2
    linarith

variable {Y EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {I : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]

/-- The first corner coordinate of a tubular chart. -/
def cornerU (κ : OpenPartialHomeomorph (Y × Ambient 2) (ℝ × Ambient m)) (p : ℝ × Ambient m) : ℝ :=
  (κ.symm p).2 0

/-- The second corner coordinate of a tubular chart. -/
def cornerV (κ : OpenPartialHomeomorph (Y × Ambient 2) (ℝ × Ambient m)) (p : ℝ × Ambient m) : ℝ :=
  (κ.symm p).2 1

/-- The corner coordinates are smooth on the chart image. -/
theorem contDiffOn_corner (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun p : P => (κ.symm p).2 i) κ.target := by
  have h : ContMDiffOn 𝓘(ℝ,P) 𝓘(ℝ,Ambient 2) ∞ (fun p : P => (κ.symm p).2) κ.target :=
    (contMDiffOn_snd (s:=univ)).comp inv (fun _ _ => mem_univ _)
  exact (EuclideanSpace.proj i : Ambient 2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
    (contMDiffOn_iff_contDiffOn.mp h)

/-- The normal disk of a tubular chart through a base point is smooth at
its center. -/
theorem contDiffAt_slice (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (box : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 2 ⊆ κ.source) (y : Y) :
    ContDiffAt ℝ ∞ (fun z : Ambient 2 => κ (y,z)) 0 := by
  have pair : ContMDiff 𝓘(ℝ,Ambient 2) (I.prod 𝓘(ℝ,Ambient 2)) ∞
      (fun z : Ambient 2 => ((y,z) : Y × Ambient 2)) := contMDiff_const.prodMk contMDiff_id
  have slice : ContMDiffOn 𝓘(ℝ,Ambient 2) 𝓘(ℝ,P) ∞ (fun z : Ambient 2 => κ (y,z))
      (ball (0:Ambient 2) 2) :=
    smooth.comp pair.contMDiffOn (fun z hz => box ⟨mem_univ _,ball_subset_closedBall hz⟩)
  exact (contMDiffOn_iff_contDiffOn.mp slice).contDiffAt
    (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))

/-- A coordinate of a differentiable left inverse has nonzero differential
along the image. -/
theorem coordinate_regular_of_left_inverse {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] {S : A → B} {Zf : B → A} {a : A}
    (dS : DifferentiableAt ℝ S a) (dZ : DifferentiableAt ℝ Zf (S a))
    (left : ∀ᶠ z in 𝓝 a, Zf (S z) = z) {ℓ : A →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) :
    fderiv ℝ (fun p => ℓ (Zf p)) (S a) ≠ 0 := by
  have comp := dZ.hasFDerivAt.comp a dS.hasFDerivAt
  have ident : HasFDerivAt (Zf ∘ S) (ContinuousLinearMap.id ℝ A) a :=
    (hasFDerivAt_id a).congr_of_eventuallyEq left
  have eq := comp.unique ident
  have coordinate := ℓ.hasFDerivAt.comp (S a) dZ.hasFDerivAt
  intro zero
  apply hℓ
  ext w
  have h1 : fderiv ℝ (fun p => ℓ (Zf p)) (S a) (fderiv ℝ S a w) = ℓ w := by
    change fderiv ℝ (ℓ ∘ Zf) (S a) (fderiv ℝ S a w) = ℓ w
    rw [coordinate.fderiv]
    change ℓ ((fderiv ℝ Zf (S a)).comp (fderiv ℝ S a) w) = ℓ w
    rw [eq]
    rfl
  rw [zero] at h1
  simpa using h1.symm

/-- The corner coordinates have nonzero differentials on the zero section.
This is the inverse function relation of the chart on a normal disk. -/
theorem corner_regular (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target)
    (box : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 2 ⊆ κ.source) (y : Y) (i : Fin 2) :
    fderiv ℝ (fun p : P => (κ.symm p).2 i) (κ (y,0)) ≠ 0 := by
  have src : ((y,0) : Y × Ambient 2) ∈ κ.source :=
    box ⟨mem_univ _,mem_closedBall_self (by norm_num)⟩
  have tgt : κ (y,0) ∈ κ.target := κ.map_source src
  have sZ : ContMDiffOn 𝓘(ℝ,P) 𝓘(ℝ,Ambient 2) ∞ (fun p : P => (κ.symm p).2) κ.target :=
    (contMDiffOn_snd (s:=univ)).comp inv (fun _ _ => mem_univ _)
  have dZ : DifferentiableAt ℝ (fun p : P => (κ.symm p).2) (κ (y,0)) :=
    ((contMDiffOn_iff_contDiffOn.mp sZ).contDiffAt (κ.open_target.mem_nhds tgt)).differentiableAt
      (by simp)
  have dS : DifferentiableAt ℝ (fun z : Ambient 2 => κ (y,z)) 0 :=
    (contDiffAt_slice κ smooth box y).differentiableAt (by simp)
  have left : ∀ᶠ z in 𝓝 (0:Ambient 2), (κ.symm (κ (y,z))).2 = z := by
    have nb : ball (0:Ambient 2) 2 ∈ 𝓝 (0:Ambient 2) :=
      isOpen_ball.mem_nhds (mem_ball_self (by norm_num))
    filter_upwards [nb] with z hz
    have mem : ((y,z) : Y × Ambient 2) ∈ κ.source := box ⟨mem_univ _,ball_subset_closedBall hz⟩
    exact congrArg Prod.snd (κ.left_inv mem)
  have nonzero : (EuclideanSpace.proj i : Ambient 2 →L[ℝ] ℝ) ≠ 0 := by
    intro h
    have value := congrArg (fun L : Ambient 2 →L[ℝ] ℝ => L (EuclideanSpace.single i (1:ℝ))) h
    simp at value
  have key := coordinate_regular_of_left_inverse (S:=fun z : Ambient 2 => κ (y,z))
    (Zf:=fun p : P => (κ.symm p).2) (a:=(0:Ambient 2)) dS dZ left nonzero
  exact key

variable [CompactSpace Y] [NeZero m]

set_option synthInstance.maxHeartbeats 400000 in
/-- Disk recognition for a monotone corner rounding in its own tubular
chart. In the chart the capped handle is the raw corner on the disks of
radius two, and the body is the nonpositive set of the monotone profile `ψ`
of the two corner coordinates on the unit disks and the capped handle off
them. On the outer half of the unit disks the profile cuts out the raw
corner. Then the body is the image of the closed unit ball under a global
diffeomorphism. No sign, transversality or disk property of the rounded
wall is assumed. -/
theorem disk_of_monotone_corner_rounding (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target)
    (box : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 2 ⊆ κ.source)
    (rimMem : ∀ y, κ (y,0) ∈ attachingRims m)
    (rimSurj : ∀ p ∈ attachingRims m, ∃ y, κ (y,0) = p)
    (raw : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 2 → (κ (y,z) ∈ handleBody m ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    {ψ : ℝ × ℝ → ℝ} (sψ : ContDiff ℝ ∞ ψ)
    (mono : ∀ w, 0 ≤ fderiv ℝ ψ w (1,0) ∧ 0 ≤ fderiv ℝ ψ w (0,1) ∧
      0 < fderiv ℝ ψ w (1,0) + fderiv ℝ ψ w (0,1))
    (buffer : ∀ z : Ambient 2, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 → (ψ (z 0,z 1) ≤ 0 ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    {Ω : Set P} (closed : IsClosed Ω)
    (rounded : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 1 → (κ (y,z) ∈ Ω ↔ ψ (z 0,z 1) ≤ 0))
    (agree : ∀ p, p ∉ κ '' (univ ×ˢ closedBall (0:Ambient 2) 1) → (p ∈ Ω ↔ p ∈ handleBody m)) :
    ∃ Z : V ≃ₘ[ℝ] P, Z '' closedBall 0 1 = Ω := by
  classical
  have hc : |(1 / 4 : ℝ)| ≤ 1 / 4 := by rw [abs_of_pos (by norm_num)]
  have src {y : Y} {z : Ambient 2} (hz : ‖z‖ ≤ 2) : ((y,z) : Y × Ambient 2) ∈ κ.source :=
    box ⟨mem_univ _,mem_closedBall_zero_iff.mpr hz⟩
  have coordU {y : Y} {z : Ambient 2} (hz : ‖z‖ ≤ 2) : cornerU κ (κ (y,z)) = z 0 := by
    change (κ.symm (κ (y,z))).2 0 = z 0
    rw [κ.left_inv (src hz)]
  have coordV {y : Y} {z : Ambient 2} (hz : ‖z‖ ≤ 2) : cornerV κ (κ (y,z)) = z 1 := by
    change (κ.symm (κ (y,z))).2 1 = z 1
    rw [κ.left_inv (src hz)]
  have openTube (r : ℝ) (hr : r ≤ 2) : IsOpen (κ '' (univ ×ˢ ball (0:Ambient 2) r)) :=
    κ.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_ball)
      (fun z hz => box ⟨mem_univ _,ball_subset_closedBall (ball_subset_ball hr hz.2)⟩)
  -- the window of the tilted direction for the corner coordinates
  let O : Set P := κ '' (univ ×ˢ ball (0:Ambient 2) 2) ∩ {q | abs (|q.1| - 3) < 1 / 4 ∧ q.2 ≠ 0}
  have openO : IsOpen O := (openTube 2 le_rfl).inter
    ((isOpen_lt (continuous_fst.abs.sub continuous_const).abs continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const))
  have rimsO : attachingRims m ⊆ O := by
    intro p hp
    obtain ⟨y,rfl⟩ := rimSurj p hp
    have core := attachingRims_subset_coreWindow hp
    refine ⟨⟨(y,0),⟨mem_univ _,mem_ball_self (by norm_num)⟩,rfl⟩,?_,?_⟩
    · exact lt_of_le_of_lt core.1 (by norm_num)
    · intro h
      have one : ‖(κ (y,0)).2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2
      rw [h,norm_zero] at one
      exact zero_ne_one one
  have targetO : O ⊆ κ.target := by
    rintro _ ⟨⟨z,hz,rfl⟩,-⟩
    exact κ.map_source (box ⟨mem_univ _,ball_subset_closedBall hz.2⟩)
  have sU : ContDiffOn ℝ 1 (cornerU κ) O := ((contDiffOn_corner κ inv 0).mono targetO).of_le (by simp)
  have sV : ContDiffOn ℝ 1 (cornerV κ) O := ((contDiffOn_corner κ inv 1).mono targetO).of_le (by simp)
  have sW : ContDiffOn ℝ 1 (wallFun (m:=m)) O := (contDiff_wallFun.contDiffOn).of_le (by simp)
  have sC : ContDiffOn ℝ 1 (capFun (m:=m)) O := by
    intro q hq
    have height : q.1 ≠ 0 := by
      intro h
      have band : abs (|q.1| - 3) < 1 / 4 := hq.2.1
      rw [h,abs_zero] at band
      have := (abs_lt.mp band).1
      linarith
    exact ((contDiffAt_capFun (m:=m) height).of_le (by simp)).contDiffWithinAt
  have cν : ContinuousOn (tiltField (m:=m) (1 / 4)) O := by
    change ContinuousOn (fun q : P => ((1 / 4 : ℝ),‖q.2‖⁻¹ • q.2)) O
    have scalar : ContinuousOn (fun q : P => ‖q.2‖⁻¹) O :=
      (continuous_snd.norm.continuousOn).inv₀ (fun q hq => norm_ne_zero_iff.mpr hq.2.2)
    exact continuousOn_const.prodMk (ContinuousOn.smul (f:=fun q : P => ‖q.2‖⁻¹)
      (g:=fun q : P => q.2) scalar continuous_snd.continuousOn)
  obtain ⟨ρ,hρ,window⟩ := RimChart.exists_chart_window (isCompact_attachingRims (m:=m)) openO
    rimsO sW sC sU sV
    (fun p hp => by
      obtain ⟨y,rfl⟩ := rimSurj p hp
      have zero : ‖(0:Ambient 2)‖ ≤ 2 := by rw [norm_zero]; norm_num
      refine ⟨(faces_zero_of_rim hp).1,(faces_zero_of_rim hp).2,?_,?_⟩
      · rw [coordU zero]; rfl
      · rw [coordV zero]; rfl)
    (fun q hq => by
      obtain ⟨⟨⟨y,z⟩,hz,rfl⟩,band,-⟩ := hq
      have hz' : ‖z‖ ≤ 2 := (mem_ball_zero_iff.mp hz.2).le
      rw [←handleBody_iff_union band,raw y z hz',coordU hz',coordV hz'])
    (fun p hp => by
      obtain ⟨y,rfl⟩ := rimSurj p hp
      exact ⟨corner_regular κ smooth inv box y 0,corner_regular κ smooth inv box y 1⟩)
    cν (fun p hp => tiltField_outward hc (attachingRims_subset_coreWindow hp))
  -- shrink the rounding into the window
  have cone : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 2 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      (κ (y,t • z) ∈ handleBody m ↔ κ (y,z) ∈ handleBody m) := by
    intro y z hz t ht t1
    have small : ‖t • z‖ ≤ 2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      nlinarith [norm_nonneg z]
    rw [raw y _ small,raw y z hz]
    have c0 : (t • z) 0 = t * z 0 := by simp
    have c1 : (t • z) 1 = t * z 1 := by simp
    rw [c0,c1]
    constructor
    · rintro (h|h)
      · exact Or.inl (by nlinarith)
      · exact Or.inr (by nlinarith)
    · rintro (h|h)
      · exact Or.inl (by nlinarith)
      · exact Or.inr (by nlinarith)
  obtain ⟨k,H,hk,k1,fits,-,-,-,test,agreeK⟩ := compact_rim_rescaling κ smooth inv box
    (handleBody m) Ω cone agree (U:=thickening (min ρ (1 / 64)) (attachingRims m))
    isOpen_thickening (fun y => self_subset_thickening (lt_min hρ (by norm_num)) _ (rimMem y))
  have closedK : IsClosed (H '' Ω) := H.toHomeomorph.isClosedMap Ω closed
  have inTube : ∀ (y : Y) (w : Ambient 2), ‖w‖ ≤ k →
      (κ (y,w) ∈ H '' Ω ↔ ψ (k⁻¹ * w 0,k⁻¹ * w 1) ≤ 0) := by
    intro y w hw
    have hz : ‖k⁻¹ • w‖ ≤ 1 := by
      rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hk,inv_mul_le_iff₀ hk]
      linarith
    have back : k • (k⁻¹ • w) = w := by rw [smul_smul,mul_inv_cancel₀ hk.ne',one_smul]
    have h := test y (k⁻¹ • w) hz
    rw [back] at h
    have z0 : (k⁻¹ • w) 0 = k⁻¹ * w 0 := by simp
    have z1 : (k⁻¹ • w) 1 = k⁻¹ * w 1 := by simp
    rw [h,rounded y _ hz,z0,z1]
  have offHalf : ∀ p, p ∉ κ '' (univ ×ˢ closedBall (0:Ambient 2) (k / 2)) →
      (p ∈ H '' Ω ↔ p ∈ handleBody m) := by
    intro p hp
    by_cases tube : p ∈ κ '' (univ ×ˢ closedBall (0:Ambient 2) k)
    · obtain ⟨⟨y,w⟩,hw,rfl⟩ := tube
      have hw' : ‖w‖ ≤ k := mem_closedBall_zero_iff.mp hw.2
      have outer : k / 2 < ‖w‖ := by
        by_contra h
        exact hp ⟨(y,w),⟨mem_univ _,mem_closedBall_zero_iff.mpr (not_lt.mp h)⟩,rfl⟩
      have nrm : ‖k⁻¹ • w‖ = k⁻¹ * ‖w‖ := by
        rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hk]
      have lo : 1 / 2 ≤ ‖k⁻¹ • w‖ := by
        rw [nrm,le_inv_mul_iff₀ hk]
        linarith
      have hi : ‖k⁻¹ • w‖ ≤ 1 := by
        rw [nrm,inv_mul_le_iff₀ hk]
        linarith
      have z0 : (k⁻¹ • w) 0 = k⁻¹ * w 0 := by simp
      have z1 : (k⁻¹ • w) 1 = k⁻¹ * w 1 := by simp
      have kinv : 0 < k⁻¹ := inv_pos.mpr hk
      rw [inTube y w hw',←z0,←z1,buffer _ lo hi,raw y w (by linarith),z0,z1]
      constructor
      · rintro (h|h)
        · exact Or.inl (by nlinarith)
        · exact Or.inr (by nlinarith)
      · rintro (h|h)
        · exact Or.inl (by nlinarith)
        · exact Or.inr (by nlinarith)
    · exact agreeK p tube
  have fitsCore : κ '' (univ ×ˢ closedBall (0:Ambient 2) k) ⊆ coreWindow m :=
    fits.trans ((thickening_mono (min_le_right _ _) _).trans
      (thickening_rims_subset_coreWindow le_rfl))
  have fitsWindow : κ '' (univ ×ˢ closedBall (0:Ambient 2) k) ⊆ thickening ρ (attachingRims m) :=
    fits.trans (thickening_mono (min_le_left _ _) _)
  have compactHalf : IsCompact (κ '' (univ ×ˢ closedBall (0:Ambient 2) (k / 2))) :=
    (isCompact_univ.prod (isCompact_closedBall _ _)).image_of_continuousOn
      (κ.continuousOn.mono (fun z hz => box ⟨mem_univ _,
        closedBall_subset_closedBall (by linarith) hz.2⟩))
  obtain ⟨H',-,Z,-,-,-,-,-,body⟩ := disk_of_tilted_rounding (m:=m) hc closedK
    (fun p hp => agreeK p (fun h => hp (fitsCore h))) (by
    intro q hq fr
    by_cases tube : q ∈ κ '' (univ ×ˢ ball (0:Ambient 2) k)
    · have tgt : q ∈ κ.target := by
        obtain ⟨z,hz,rfl⟩ := tube
        exact κ.map_source (box ⟨mem_univ _,ball_subset_closedBall
          (ball_subset_ball (by linarith) hz.2)⟩)
      have near := κ.open_target.mem_nhds tgt
      have cU : ContDiffAt ℝ ∞ (cornerU κ) q := (contDiffOn_corner κ inv 0).contDiffAt near
      have cV : ContDiffAt ℝ ∞ (cornerV κ) q := (contDiffOn_corner κ inv 1).contDiffAt near
      have sA : ContDiffAt ℝ ∞ (fun p : P => k⁻¹ * cornerU κ p) q := contDiffAt_const.mul cU
      have sB : ContDiffAt ℝ ∞ (fun p : P => k⁻¹ * cornerV κ p) q := contDiffAt_const.mul cV
      have inWindow : q ∈ thickening ρ (attachingRims m) := by
        obtain ⟨z,hz,rfl⟩ := tube
        exact fitsWindow ⟨z,⟨mem_univ _,ball_subset_closedBall hz.2⟩,rfl⟩
      obtain ⟨-,outU,outV⟩ := window q inWindow
      have kinv : 0 < k⁻¹ := inv_pos.mpr hk
      have dA : 0 < fderiv ℝ (fun p : P => k⁻¹ * cornerU κ p) q (tiltField (1 / 4) q) := by
        rw [((cU.differentiableAt (by simp)).hasFDerivAt.const_mul k⁻¹).fderiv]
        exact mul_pos kinv outU
      have dB : 0 < fderiv ℝ (fun p : P => k⁻¹ * cornerV κ p) q (tiltField (1 / 4) q) := by
        rw [((cV.differentiableAt (by simp)).hasFDerivAt.const_mul k⁻¹).fderiv]
        exact mul_pos kinv outV
      refine ⟨fun p : P => ψ (k⁻¹ * cornerU κ p,k⁻¹ * cornerV κ p),
        sψ.contDiffAt.comp q (sA.prodMk sB),?_,?_⟩
      · filter_upwards [(openTube k (by linarith)).mem_nhds tube] with p hp
        obtain ⟨⟨y,w⟩,hw,rfl⟩ := hp
        have hw' : ‖w‖ ≤ k := (mem_ball_zero_iff.mp hw.2).le
        rw [inTube y w hw',coordU (by linarith),coordV (by linarith)]
      · exact monotone_profile_outward (W:=fun p : P => k⁻¹ * cornerU κ p)
          (C:=fun p : P => k⁻¹ * cornerV κ p) (sA.differentiableAt (by simp))
          (sB.differentiableAt (by simp)) (sψ.differentiable (by simp) _)
          (Filter.EventuallyEq.refl _ _) (mono _).1 (mono _).2.1 (mono _).2.2 dA dB
    · have offTube : q ∉ κ '' (univ ×ˢ closedBall (0:Ambient 2) (k / 2)) := by
        rintro ⟨z,hz,rfl⟩
        exact tube ⟨z,⟨mem_univ _,closedBall_subset_ball (by linarith) hz.2⟩,rfl⟩
      have offRim : q ∉ attachingRims m := by
        intro hrim
        obtain ⟨y,rfl⟩ := rimSurj q hrim
        exact tube ⟨(y,0),⟨mem_univ _,mem_ball_self hk⟩,rfl⟩
      have wide : abs (|q.1| - 3) < 1 / 4 := lt_of_le_of_lt hq.1 (by norm_num)
      obtain ⟨φ,smoothφ,loc,coneφ⟩ := handleBody_local_cone_off_rim (m:=m) wide offRim
      refine ⟨φ,smoothφ,?_,coneφ _ (tiltField_outward hc hq).1 (tiltField_outward hc hq).2⟩
      filter_upwards [loc,compactHalf.isClosed.isOpen_compl.mem_nhds offTube] with p hp out
      exact (offHalf p out).trans hp)
  refine ⟨(Z.trans H'.symm).trans H.symm,?_⟩
  change (H.symm ∘ (Z.trans H'.symm)) '' closedBall 0 1 = Ω
  rw [image_comp,body]
  exact H.toEquiv.symm_image_image Ω

omit [NeZero m] in
/-- The standard smooth union of the two coordinates at depth at most `1/8`
cuts out the raw corner on the outer half of the unit disk. -/
theorem unionProfile_buffer {σ : ℝ} (hσ : 0 < σ) (small : σ ≤ 1 / 8) (z : Ambient 2)
    (lo : 1 / 2 ≤ ‖z‖) :
    RimChart.unionProfile σ (z 0,z 1) ≤ 0 ↔ z 0 ≤ 0 ∨ z 1 ≤ 0 := by
  have value : RimChart.unionProfile σ (z 0,z 1) =
      smoothUnion σ (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (z 0,z 1) := rfl
  have below := RimChart.smoothUnion_le_min hσ (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (z 0,z 1)
  have above := smoothUnion_ge hσ (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (z 0,z 1)
  rw [value]
  constructor
  · intro neg
    by_contra pos
    have a : 0 < z 0 := by
      by_contra h
      exact pos (Or.inl (not_lt.mp h))
    have b : 0 < z 1 := by
      by_contra h
      exact pos (Or.inr (not_lt.mp h))
    have near : |z 0 - z 1| < σ := by
      by_contra far
      rcases le_abs.mp (not_lt.mp far) with h|h
      · have eq := smoothUnion_of_ge hσ (W:=(Prod.fst : ℝ × ℝ → ℝ)) (C:=Prod.snd)
          (q:=(z 0,z 1)) h
        rw [eq] at neg
        exact (not_le.mpr b) neg
      · have eq := smoothUnion_of_le hσ (W:=(Prod.fst : ℝ × ℝ → ℝ)) (C:=Prod.snd)
          (q:=(z 0,z 1)) (by change z 0 - z 1 ≤ -σ; linarith)
        rw [eq] at neg
        exact (not_le.mpr a) neg
    obtain ⟨n1,n2⟩ := abs_lt.mp near
    have least : min (z 0) (z 1) ≤ σ := by
      have h : min (z 0) (z 1) - σ ≤ 0 := above.trans neg
      linarith
    have ua : z 0 ≤ 2 * σ := by
      rcases min_le_iff.mp least with h|h <;> linarith
    have ub : z 1 ≤ 2 * σ := by
      rcases min_le_iff.mp least with h|h <;> linarith
    have sq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs,
        sq_abs,sq_abs]
    have big : (1 / 2 : ℝ) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by norm_num) lo 2
    nlinarith
  · intro corner
    refine below.trans ?_
    rcases corner with h|h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans h

/-- Disk recognition for the standard smooth corner in its own tubular
chart: the body is the nonpositive set of the smooth union of the two
corner coordinates at depth `σ ≤ 1/8` on the unit disks, and the capped
handle off them. The chart, and with it the physical size and position of
the rounding, is arbitrary. -/
theorem disk_of_union_corner_rounding (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target)
    (box : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 2 ⊆ κ.source)
    (rimMem : ∀ y, κ (y,0) ∈ attachingRims m)
    (rimSurj : ∀ p ∈ attachingRims m, ∃ y, κ (y,0) = p)
    (raw : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 2 → (κ (y,z) ∈ handleBody m ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    {σ : ℝ} (hσ : 0 < σ) (small : σ ≤ 1 / 8) {Ω : Set P} (closed : IsClosed Ω)
    (rounded : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 1 →
      (κ (y,z) ∈ Ω ↔ smoothUnion σ (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (z 0,z 1) ≤ 0))
    (agree : ∀ p, p ∉ κ '' (univ ×ˢ closedBall (0:Ambient 2) 1) → (p ∈ Ω ↔ p ∈ handleBody m)) :
    ∃ Z : V ≃ₘ[ℝ] P, Z '' closedBall 0 1 = Ω :=
  disk_of_monotone_corner_rounding κ smooth inv box rimMem rimSurj raw
    (RimChart.contDiff_unionProfile σ) (RimChart.unionProfile_monotone hσ.ne')
    (fun z lo _ => unionProfile_buffer hσ small z lo) closed rounded agree

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {f : ImmersedRegion (m+1) M N}

/-- The unmarked two-holed disk presentation of the source of a standard
handle presentation whose capped body is a monotone corner rounding in its
own tubular chart of the rims. -/
theorem StandardHandlePresentation.puncturedPresentation_of_monotone_corner [T2Space M]
    [CompactSpace M] (A : StandardHandlePresentation f)
    (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target)
    (box : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 2 ⊆ κ.source)
    (rimMem : ∀ y, κ (y,0) ∈ attachingRims m)
    (rimSurj : ∀ p ∈ attachingRims m, ∃ y, κ (y,0) = p)
    (raw : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 2 → (κ (y,z) ∈ handleBody m ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    {ψ : ℝ × ℝ → ℝ} (sψ : ContDiff ℝ ∞ ψ)
    (mono : ∀ w, 0 ≤ fderiv ℝ ψ w (1,0) ∧ 0 ≤ fderiv ℝ ψ w (0,1) ∧
      0 < fderiv ℝ ψ w (1,0) + fderiv ℝ ψ w (0,1))
    (buffer : ∀ z : Ambient 2, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 → (ψ (z 0,z 1) ≤ 0 ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    (rounded : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 1 →
      (κ (y,z) ∈ A.cappedBody ↔ ψ (z 0,z 1) ≤ 0))
    (agree : ∀ p, p ∉ κ '' (univ ×ˢ closedBall (0:Ambient 2) 1) →
      (p ∈ A.cappedBody ↔ p ∈ handleBody m)) :
    Nonempty (PuncturedPresentation (m+1) M N) :=
  A.puncturedPresentation_of_disk (disk_of_monotone_corner_rounding κ smooth inv box rimMem
    rimSurj raw sψ mono buffer A.compact_cappedBody.isClosed rounded agree)

/-- The same presentation for the standard smooth corner at depth
`σ ≤ 1/8` in its own tubular chart. -/
theorem StandardHandlePresentation.puncturedPresentation_of_union_corner [T2Space M]
    [CompactSpace M] (A : StandardHandlePresentation f)
    (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target)
    (box : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 2 ⊆ κ.source)
    (rimMem : ∀ y, κ (y,0) ∈ attachingRims m)
    (rimSurj : ∀ p ∈ attachingRims m, ∃ y, κ (y,0) = p)
    (raw : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 2 → (κ (y,z) ∈ handleBody m ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    {σ : ℝ} (hσ : 0 < σ) (small : σ ≤ 1 / 8)
    (rounded : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 1 →
      (κ (y,z) ∈ A.cappedBody ↔ smoothUnion σ (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (z 0,z 1) ≤ 0))
    (agree : ∀ p, p ∉ κ '' (univ ×ˢ closedBall (0:Ambient 2) 1) →
      (p ∈ A.cappedBody ↔ p ∈ handleBody m)) :
    Nonempty (PuncturedPresentation (m+1) M N) :=
  A.puncturedPresentation_of_disk (disk_of_union_corner_rounding κ smooth inv box rimMem
    rimSurj raw hσ small A.compact_cappedBody.isClosed rounded agree)

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.handleBody_local_cone_off_rim,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.corner_regular,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.disk_of_monotone_corner_rounding,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.disk_of_union_corner_rounding,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_union_corner,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_monotone_corner] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_monotone_corner
