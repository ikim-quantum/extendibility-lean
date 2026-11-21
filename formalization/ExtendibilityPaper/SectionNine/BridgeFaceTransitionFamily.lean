import ExtendibilityPaper.SectionNine.BridgeFaceTransition

/-! A rounding at unit scale whose profile varies along the rim, in an
arbitrary tubular chart of the rims.

In the chart the capped handle is the raw corner. On the unit normal disk
over the rim point `y` the body is the nonpositive set of `Ψ (y, ·)`, and
it is the capped handle off the unit disks. The family `Ψ` is jointly
smooth on the product of the rim with the corner plane, increases along
the diagonal of each normal disk, and cuts out the raw corner on the outer
half of each unit disk. Nothing else is assumed: no monotonicity in either
corner coordinate separately, no graph, no bound on the size of the
rounding, and no relation of the chart to a model.

The rim rescaling of the chart shrinks the rounding into the disks of
radius less than `1/16` by a diffeomorphism which preserves the capped
handle. There the shrunk body has the rescaled family as a local defining
function, whose derivative along the diagonal is that of `Ψ` divided by the
factor. On the outer part of the shrunk disks the body is the raw corner,
where a corner coordinate is the defining function. The germ criterion in
the same chart then gives the disk. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry DiagonalCorner
variable {m : ℕ}
local notation "P" => ℝ × Ambient m
local notation "V" => Ambient (m+1)

namespace FaceTransition
variable {Y EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {I : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [CompactSpace Y]
  [NeZero m]

theorem abs_diag_le (w : Ambient 2) : |diagS w| ≤ ‖w‖ ∧ |diagH w| ≤ ‖w‖ := by
  have a0 : |w 0| ≤ ‖w‖ := by simpa using PiLp.norm_apply_le w 0
  have a1 : |w 1| ≤ ‖w‖ := by simpa using PiLp.norm_apply_le w 1
  obtain ⟨l0,u0⟩ := abs_le.mp a0
  obtain ⟨l1,u1⟩ := abs_le.mp a1
  constructor
  · change |(w 0 - w 1) / 2| ≤ ‖w‖
    rw [abs_le]
    constructor <;> linarith
  · change |(w 0 + w 1) / 2| ≤ ‖w‖
    rw [abs_le]
    constructor <;> linarith

set_option maxHeartbeats 1000000 in
/-- Disk recognition for a rounding at unit scale whose profile varies
along the rim, in its own tubular chart. -/
theorem disk_of_diagonal_family (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target)
    (box : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 2 ⊆ κ.source)
    (rimMem : ∀ y, κ (y,0) ∈ attachingRims m)
    (rimSurj : ∀ p ∈ attachingRims m, ∃ y, κ (y,0) = p)
    (raw : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 2 → (κ (y,z) ∈ handleBody m ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    {Ψ : Y × Ambient 2 → ℝ} (sΨ : ContMDiff (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,ℝ) ∞ Ψ)
    (trans : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 1 →
      0 < deriv (fun τ : ℝ => Ψ (y,z + τ • diagUp)) 0)
    (buffer : ∀ (y : Y) (z : Ambient 2), 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 →
      (Ψ (y,z) ≤ 0 ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    {Ω : Set P} (closed : IsClosed Ω)
    (rounded : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 1 → (κ (y,z) ∈ Ω ↔ Ψ (y,z) ≤ 0))
    (agree : ∀ p, p ∉ κ '' (univ ×ˢ closedBall (0:Ambient 2) 1) → (p ∈ Ω ↔ p ∈ handleBody m)) :
    ∃ Z : V ≃ₘ[ℝ] P, Z '' closedBall 0 1 = Ω := by
  classical
  have src {y : Y} {z : Ambient 2} (hz : ‖z‖ ≤ 2) : ((y,z) : Y × Ambient 2) ∈ κ.source :=
    box ⟨mem_univ _,mem_closedBall_zero_iff.mpr hz⟩
  have openTube (r : ℝ) (hr : r ≤ 2) : IsOpen (κ '' (univ ×ˢ ball (0:Ambient 2) r)) :=
    κ.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_ball)
      (fun z hz => box ⟨mem_univ _,ball_subset_closedBall (ball_subset_ball hr hz.2)⟩)
  have scaleRaw (y : Y) (z : Ambient 2) (hz : ‖z‖ ≤ 2) (t : ℝ) (ht : 0 < t) (t1 : t ≤ 1) :
      (κ (y,t • z) ∈ handleBody m ↔ κ (y,z) ∈ handleBody m) := by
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
    (handleBody m) Ω scaleRaw agree (U:=κ '' (univ ×ˢ ball (0:Ambient 2) (1 / 16)))
    (openTube (1 / 16) (by norm_num))
    (fun y => ⟨(y,0),⟨mem_univ _,mem_ball_self (by norm_num)⟩,rfl⟩)
  have kinv : 0 < k⁻¹ := inv_pos.mpr hk
  have closedK : IsClosed (H '' Ω) := H.toHomeomorph.isClosedMap Ω closed
  -- the shrunk disks have radius less than `1/16`
  have tiny (y : Y) (w : Ambient 2) (hw : ‖w‖ ≤ k) : ‖w‖ < 1 / 16 := by
    obtain ⟨⟨y',w'⟩,⟨-,hw'⟩,eq⟩ := fits ⟨(y,w),⟨mem_univ _,mem_closedBall_zero_iff.mpr hw⟩,rfl⟩
    have hw'' : ‖w'‖ < 1 / 16 := mem_ball_zero_iff.mp hw'
    have same := κ.injOn (src (by linarith)) (src (by linarith)) eq
    have e2 : w' = w := congrArg Prod.snd same
    rw [← e2]
    exact hw''
  have inTube : ∀ (y : Y) (w : Ambient 2), ‖w‖ ≤ k → (κ (y,w) ∈ H '' Ω ↔ Ψ (y,k⁻¹ • w) ≤ 0) := by
    intro y w hw
    have hz : ‖k⁻¹ • w‖ ≤ 1 := by
      rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hk,inv_mul_le_iff₀ hk]
      linarith
    have back : k • (k⁻¹ • w) = w := by rw [smul_smul,mul_inv_cancel₀ hk.ne',one_smul]
    have h := test y (k⁻¹ • w) hz
    rw [back] at h
    rw [h,rounded y _ hz]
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
      have back : k • (k⁻¹ • w) = w := by rw [smul_smul,mul_inv_cancel₀ hk.ne',one_smul]
      have sc := scaleRaw y (k⁻¹ • w) (by linarith) k hk k1
      rw [back] at sc
      rw [inTube y w hw',buffer y _ lo hi,sc,raw y _ (by linarith)]
    · exact agreeK p tube
  have compactHalf : IsCompact (κ '' (univ ×ˢ closedBall (0:Ambient 2) (k / 2))) :=
    (isCompact_univ.prod (isCompact_closedBall _ _)).image_of_continuousOn
      (κ.continuousOn.mono (fun z hz => box ⟨mem_univ _,
        closedBall_subset_closedBall (by linarith) hz.2⟩))
  have coreUnit : diagCore (1 / 16) ⊆ closedBall (0:Ambient 2) 1 :=
    diagCore_subset_unit (by norm_num)
  obtain ⟨Z,body⟩ := disk_of_diagonal_germ κ smooth inv box rimMem rimSurj raw (a₀:=1 / 16)
    (by norm_num) (by norm_num) closedK
    (fun p hp => agreeK p (fun h => hp (by
      obtain ⟨⟨y,w⟩,hw,rfl⟩ := h
      have small := tiny y w (mem_closedBall_zero_iff.mp hw.2)
      obtain ⟨ds,dh⟩ := abs_diag_le w
      exact ⟨(y,w),⟨mem_univ _,⟨by linarith,by linarith⟩⟩,rfl⟩)))
    (by
      intro y z hz fr
      have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp (coreUnit hz)
      have hsrc : ((y,z) : Y × Ambient 2) ∈ κ.source := src (by linarith)
      have tgt := κ.map_source hsrc
      by_cases inner : ‖z‖ < k
      · -- the rescaled family is the local defining function
        let g : Y × Ambient 2 → Y × Ambient 2 := fun p => (p.1,k⁻¹ • p.2)
        have sg : ContMDiff (I.prod 𝓘(ℝ,Ambient 2)) (I.prod 𝓘(ℝ,Ambient 2)) ∞ g :=
          contMDiff_fst.prodMk ((contDiff_const_smul k⁻¹).contMDiff.comp contMDiff_snd)
        have total : ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,ℝ) ∞ (fun p : P => Ψ (g (κ.symm p))) (κ (y,z)) :=
          ContMDiffAt.comp (g:=fun p : Y × Ambient 2 => Ψ (g p)) (f:=κ.symm) (κ (y,z))
            (sΨ.comp sg).contMDiffAt (inv.contMDiffAt (κ.open_target.mem_nhds tgt))
        refine ⟨fun p : P => Ψ (g (κ.symm p)),contMDiffAt_iff_contDiffAt.mp total,?_,?_⟩
        · filter_upwards [(openTube k (by linarith)).mem_nhds
            ⟨(y,z),⟨mem_univ _,mem_ball_zero_iff.mpr inner⟩,rfl⟩] with p hp
          obtain ⟨⟨y',w⟩,hw,rfl⟩ := hp
          have hw' : ‖w‖ ≤ k := (mem_ball_zero_iff.mp hw.2).le
          rw [inTube y' w hw',κ.left_inv (src (by linarith))]
        · have cont : ContinuousAt (fun τ : ℝ => ((y,z + τ • diagUp) : Y × Ambient 2)) 0 :=
            (continuous_const.prodMk (continuous_const.add
              (continuous_id.smul continuous_const))).continuousAt
          have start : ((y,z + (0:ℝ) • diagUp) : Y × Ambient 2) ∈ κ.source := by
            rw [zero_smul,add_zero]
            exact hsrc
          have near : ∀ᶠ τ : ℝ in 𝓝 0, ((y,z + τ • diagUp) : Y × Ambient 2) ∈ κ.source :=
            cont.eventually (κ.open_source.mem_nhds start)
          have ev : (fun τ : ℝ => Ψ (g (κ.symm (κ (y,z + τ • diagUp))))) =ᶠ[𝓝 0]
              fun τ : ℝ => Ψ (y,k⁻¹ • z + (k⁻¹ * τ) • diagUp) := by
            filter_upwards [near] with τ hτ
            rw [κ.left_inv hτ]
            change Ψ (y,k⁻¹ • (z + τ • diagUp)) = Ψ (y,k⁻¹ • z + (k⁻¹ * τ) • diagUp)
            rw [smul_add,smul_smul]
          have hzk : ‖k⁻¹ • z‖ ≤ 1 := by
            rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hk,inv_mul_le_iff₀ hk]
            linarith
          have d : deriv (fun τ : ℝ => Ψ (y,k⁻¹ • z + (k⁻¹ * τ) • diagUp)) 0 =
              k⁻¹ * deriv (fun σ : ℝ => Ψ (y,k⁻¹ • z + σ • diagUp)) 0 := by
            have h := deriv_comp_mul_left k⁻¹ (fun σ : ℝ => Ψ (y,k⁻¹ • z + σ • diagUp)) (0:ℝ)
            rw [mul_zero,smul_eq_mul] at h
            exact h
          rw [ev.deriv_eq,d]
          exact mul_pos kinv (trans y (k⁻¹ • z) hzk)
      · -- the body is the raw corner near the point
        have outer : k ≤ ‖z‖ := not_lt.mp inner
        have offTube : κ (y,z) ∉ κ '' (univ ×ˢ closedBall (0:Ambient 2) (k / 2)) := by
          rintro ⟨⟨y',w⟩,hw,eq⟩
          have hw' : ‖w‖ ≤ k / 2 := mem_closedBall_zero_iff.mp hw.2
          have same := κ.injOn (src (by linarith)) hsrc eq
          have e2 : w = z := congrArg Prod.snd same
          rw [e2] at hw'
          linarith
        have locRaw : ∀ᶠ p in 𝓝 (κ (y,z)), (p ∈ H '' Ω ↔ p ∈ handleBody m) := by
          filter_upwards [compactHalf.isClosed.isOpen_compl.mem_nhds offTube] with p hp
          exact offHalf p hp
        have z0 : z ≠ 0 := by
          rintro rfl
          rw [norm_zero] at outer
          linarith
        exact raw_frontier_sign κ smooth inv box raw hz1 z0 locRaw fr)
  refine ⟨Z.trans H.symm,?_⟩
  change (H.symm ∘ Z) '' closedBall 0 1 = Ω
  rw [image_comp,body]
  exact H.toEquiv.symm_image_image Ω

end FaceTransition

variable {Y EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {I : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [CompactSpace Y]
  [NeZero m]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {f : ImmersedRegion (m+1) M N}

/-- The unmarked two-holed disk presentation of the source of a standard
handle presentation whose capped body is a rounding at unit scale, with a
profile varying along the rim, in a tubular chart of the rims. -/
theorem StandardHandlePresentation.puncturedPresentation_of_diagonal_family [T2Space M]
    [CompactSpace M] (A : StandardHandlePresentation f)
    (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target)
    (box : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 2 ⊆ κ.source)
    (rimMem : ∀ y, κ (y,0) ∈ attachingRims m)
    (rimSurj : ∀ p ∈ attachingRims m, ∃ y, κ (y,0) = p)
    (raw : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 2 → (κ (y,z) ∈ handleBody m ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    {Ψ : Y × Ambient 2 → ℝ} (sΨ : ContMDiff (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,ℝ) ∞ Ψ)
    (trans : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 1 →
      0 < deriv (fun τ : ℝ => Ψ (y,z + τ • diagUp)) 0)
    (buffer : ∀ (y : Y) (z : Ambient 2), 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 →
      (Ψ (y,z) ≤ 0 ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    (rounded : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 1 → (κ (y,z) ∈ A.cappedBody ↔ Ψ (y,z) ≤ 0))
    (agree : ∀ p, p ∉ κ '' (univ ×ˢ closedBall (0:Ambient 2) 1) →
      (p ∈ A.cappedBody ↔ p ∈ handleBody m)) :
    Nonempty (PuncturedPresentation (m+1) M N) :=
  A.puncturedPresentation_of_disk (FaceTransition.disk_of_diagonal_family κ smooth inv box rimMem
    rimSurj raw sΨ trans buffer A.compact_cappedBody.isClosed rounded agree)

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open Lean Elab Command in
run_cmd do
  for decl in [``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FaceTransition.disk_of_diagonal_family,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_diagonal_family] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
