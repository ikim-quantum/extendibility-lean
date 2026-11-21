import ExtendibilityPaper.SectionNine.BridgeDiagonalCorner

/-! Disk recognition for a corner rounding whose diagonal profile varies
along the rim.

The profile is a function `B (y,s)` of the rim point and the anti-diagonal
coordinate, jointly smooth on the product of the compact rim manifold with
the line. On every normal disk it is `|s|` off an interval of half width at
most `1/8` and bounded by `1/4` on it. It may add material at some rim
points and remove it at others, and the two rims are independent.

The dependence on the rim point is routed through one universal family of
vertical diffeomorphisms of the line, parametrized by the pair of heights
to be exchanged. That family lives on a normed space, where its inverse is
smooth. The vertical diffeomorphism of the tubular chart domain is the
composition of the universal family with the two heights `B (y,s)` and the
reference height at `s`. Its inverse is the same composition with the
inverse family, so both are smooth on the product manifold without an
inverse function theorem there. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry ReferenceFillet
variable {m : ℕ}
local notation "P" => ℝ × Ambient m
local notation "V" => Ambient (m+1)

namespace DiagonalCorner

/-- The bump which is one on `[-1/4,1/4]` and vanishes off `(-1/2,1/2)`. -/
def clampBump : ContDiffBump (0:ℝ) := ⟨1 / 4,1 / 2,by norm_num,by norm_num⟩

/-- A smooth bounded function which is the identity on `[-1/4,1/4]`. -/
def clamp (p : ℝ) : ℝ := p * clampBump p

theorem contDiff_clamp : ContDiff ℝ ∞ clamp := contDiff_id.mul clampBump.contDiff

theorem clamp_of_le {p : ℝ} (h : |p| ≤ 1 / 4) : clamp p = p := by
  have one : clampBump p = 1 := clampBump.one_of_mem_closedBall (by
    rw [mem_closedBall,Real.dist_eq,sub_zero]
    exact h)
  rw [clamp,one,mul_one]

theorem abs_clamp_le (p : ℝ) : |clamp p| ≤ 1 / 2 := by
  by_cases far : 1 / 2 ≤ |p|
  · have zero : clampBump p = 0 := clampBump.zero_of_le_dist (by
      rw [Real.dist_eq,sub_zero]
      exact far)
    rw [clamp,zero,mul_zero,abs_zero]
    norm_num
  · rw [clamp,abs_mul,abs_of_nonneg clampBump.nonneg]
    exact (mul_le_of_le_one_right (abs_nonneg p) clampBump.le_one).trans (not_le.mp far).le

/-- The universal vertical family. For a pair of heights `x` it is an
increasing diffeomorphism of the line which maps the clamped first height
to the clamped second one and fixes every point at distance `1/8` from the
segment between them. It is jointly smooth with jointly smooth inverse. -/
theorem exists_universal_shift :
    ∃ Θ : ((ℝ × ℝ) × ℝ) ≃ₘ[ℝ] ((ℝ × ℝ) × ℝ), (∀ x t, (Θ (x,t)).1 = x) ∧
      (∀ x t, ((Θ (x,t)).2 ≤ clamp x.2 ↔ t ≤ clamp x.1)) ∧
      ∀ x t, (clamp x.1 = clamp x.2 ∨ t ≤ min (clamp x.1) (clamp x.2) - 1 / 8 ∨
        max (clamp x.1) (clamp x.2) + 1 / 8 ≤ t) → Θ (x,t) = (x,t) := by
  have bounded : ∀ x : ℝ × ℝ, |clamp x.2 - clamp x.1| ≤ 1 := by
    intro x
    have b1 := abs_le.mp (abs_clamp_le x.1)
    have b2 := abs_le.mp (abs_clamp_le x.2)
    exact abs_le.mpr ⟨by linarith [b1.2,b2.1],by linarith [b1.1,b2.2]⟩
  obtain ⟨Θ,dfst,-,dcut,dfix⟩ := compare_seam_graphs (X:=ℝ × ℝ) (fun x => clamp x.1)
    (fun x => clamp x.2) (contDiff_clamp.comp contDiff_fst) (contDiff_clamp.comp contDiff_snd)
    1 bounded (w:=1 / 8) (by norm_num)
  exact ⟨Θ,dfst,fun x t => (dcut x t).1,dfix⟩

theorem contDiff_diagS : ContDiff ℝ ∞ diagS := contDiff_diagCoord.fst

theorem contDiff_diagH : ContDiff ℝ ∞ diagH := contDiff_diagCoord.snd

theorem diagS_diagPoint (w : ℝ × ℝ) : diagS (diagPoint w) = w.1 :=
  congrArg Prod.fst (diagCoord_diagPoint w)

theorem diagH_diagPoint (w : ℝ × ℝ) : diagH (diagPoint w) = w.2 :=
  congrArg Prod.snd (diagCoord_diagPoint w)

variable {Y EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {I : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]

/-- The two heights and the diagonal coordinate of a point of the chart
domain: the profile at its rim point, the reference profile, and its own
height. -/
def shiftArg (B : Y × ℝ → ℝ) (p : Y × Ambient 2) : (ℝ × ℝ) × ℝ :=
  ((B (p.1,diagS p.2),refProfile (1 / 8) (diagS p.2)),diagH p.2)

/-- The vertical map of the chart domain induced by a map of heights. -/
def shiftMap (Θ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) (B : Y × ℝ → ℝ) (p : Y × Ambient 2) :
    Y × Ambient 2 :=
  (p.1,diagPoint (diagS p.2,(Θ (shiftArg B p)).2))

theorem contMDiff_shiftMap {Θ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} (sΘ : ContDiff ℝ ∞ Θ)
    {B : Y × ℝ → ℝ} (sB : ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ B) :
    ContMDiff (I.prod 𝓘(ℝ,Ambient 2)) (I.prod 𝓘(ℝ,Ambient 2)) ∞ (shiftMap Θ B) := by
  have sS : ContMDiff (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,ℝ) ∞ (fun p : Y × Ambient 2 => diagS p.2) :=
    contDiff_diagS.comp_contMDiff contMDiff_snd
  have sH : ContMDiff (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,ℝ) ∞ (fun p : Y × Ambient 2 => diagH p.2) :=
    contDiff_diagH.comp_contMDiff contMDiff_snd
  have sPair : ContMDiff (I.prod 𝓘(ℝ,Ambient 2)) (I.prod 𝓘(ℝ,ℝ)) ∞
      (fun p : Y × Ambient 2 => ((p.1,diagS p.2) : Y × ℝ)) := contMDiff_fst.prodMk sS
  have sProfile : ContMDiff (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,ℝ) ∞
      (fun p : Y × Ambient 2 => B (p.1,diagS p.2)) := sB.comp sPair
  have sRef : ContMDiff (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,ℝ) ∞
      (fun p : Y × Ambient 2 => refProfile (1 / 8) (diagS p.2)) :=
    (contDiff_refProfile (1 / 8)).comp_contMDiff sS
  have sArg : ContMDiff (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,(ℝ × ℝ) × ℝ) ∞ (shiftArg B) :=
    (sProfile.prodMk_space sRef).prodMk_space sH
  have sHeight : ContMDiff (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,ℝ) ∞
      (fun p : Y × Ambient 2 => (Θ (shiftArg B p)).2) :=
    contDiff_snd.comp_contMDiff (sΘ.comp_contMDiff sArg)
  have sPoint : ContMDiff (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,Ambient 2) ∞
      (fun p : Y × Ambient 2 => diagPoint (diagS p.2,(Θ (shiftArg B p)).2)) :=
    contDiff_diagPoint.comp_contMDiff (sS.prodMk_space sHeight)
  exact contMDiff_fst.prodMk sPoint

omit [TopologicalSpace Y] in
/-- A map of heights which keeps the pair of heights acts on the data of a
point of the chart domain. -/
theorem shiftArg_shiftMap {Θ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} (keep : ∀ x t, (Θ (x,t)).1 = x)
    (B : Y × ℝ → ℝ) (p : Y × Ambient 2) : shiftArg B (shiftMap Θ B p) = Θ (shiftArg B p) := by
  have s : diagS (shiftMap Θ B p).2 = diagS p.2 := diagS_diagPoint _
  have h : diagH (shiftMap Θ B p).2 = (Θ (shiftArg B p)).2 := diagH_diagPoint _
  have first : (shiftMap Θ B p).1 = p.1 := rfl
  have pair : (Θ (shiftArg B p)).1 = (shiftArg B p).1 := keep _ _
  refine Prod.ext ?_ ?_
  · change (B ((shiftMap Θ B p).1,diagS (shiftMap Θ B p).2),
      refProfile (1 / 8) (diagS (shiftMap Θ B p).2)) = (Θ (shiftArg B p)).1
    rw [s,first,pair]
    rfl
  · change diagH (shiftMap Θ B p).2 = (Θ (shiftArg B p)).2
    exact h

omit [TopologicalSpace Y] in
theorem shiftMap_shiftMap {Θ Θ' : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} (keep : ∀ x t, (Θ (x,t)).1 = x)
    (cancel : ∀ w, Θ' (Θ w) = w) (B : Y × ℝ → ℝ) (p : Y × Ambient 2) :
    shiftMap Θ' B (shiftMap Θ B p) = p := by
  have s : diagS (shiftMap Θ B p).2 = diagS p.2 := diagS_diagPoint _
  change ((shiftMap Θ B p).1,
    diagPoint (diagS (shiftMap Θ B p).2,(Θ' (shiftArg B (shiftMap Θ B p))).2)) = p
  rw [shiftArg_shiftMap keep,cancel,s]
  change (p.1,diagPoint (diagCoord p.2)) = p
  rw [diagPoint_diagCoord]

/-- The change of graph along the rim. The profile `B` is jointly smooth on
the product of the rim with the line, is `|s|` off an interval of half
width at most `1/8` on every normal disk and bounded by `1/4` on it. A
diffeomorphism of the chart domain which keeps the rim point and the
anti-diagonal coordinate, and is the identity off the disks of radius
`3/4`, maps the subgraph of `B` onto the subgraph of the reference graph at
depth `1/8`. -/
theorem exists_rim_family_change {B : Y × ℝ → ℝ}
    (sB : ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ B) {a : ℝ} (ha : a ≤ 1 / 8)
    (support : ∀ y s, a ≤ |s| → B (y,s) = |s|) (size : ∀ y s, |s| ≤ a → |B (y,s)| ≤ 1 / 4) :
    ∃ D : Diffeomorph (I.prod 𝓘(ℝ,Ambient 2)) (I.prod 𝓘(ℝ,Ambient 2)) (Y × Ambient 2)
        (Y × Ambient 2) ∞,
      (∀ p, (D p).1 = p.1) ∧ (∀ p : Y × Ambient 2, 3 / 4 ≤ ‖p.2‖ → D p = p) ∧
      (∀ p, diagS (D p).2 = diagS p.2) ∧
      ∀ p, (diagH (D p).2 ≤ refProfile (1 / 8) (diagS p.2) ↔ diagH p.2 ≤ B (p.1,diagS p.2)) := by
  have σpos : (0:ℝ) < 1 / 8 := by norm_num
  obtain ⟨Θ,keep,cut,fixed⟩ := exists_universal_shift
  have keep' : ∀ x t, (Θ.symm (x,t)).1 = x := by
    intro x t
    have h := keep (Θ.symm (x,t)).1 (Θ.symm (x,t)).2
    have back : Θ ((Θ.symm (x,t)).1,(Θ.symm (x,t)).2) = (x,t) := Θ.apply_symm_apply (x,t)
    rw [back] at h
    exact h.symm
  have Bfar : ∀ y s, 1 / 8 ≤ |s| → B (y,s) = |s| := fun y s h => support y s (ha.trans h)
  have Bnear : ∀ y s, |s| ≤ 1 / 8 → |B (y,s)| ≤ 1 / 4 := by
    intro y s hs
    by_cases inner : |s| ≤ a
    · exact size y s inner
    · rw [support y s (not_le.mp inner).le,abs_abs]
      linarith
  have gfar : ∀ s, 1 / 8 ≤ |s| → refProfile (1 / 8) s = |s| :=
    fun s h => refProfile_of_far σpos (by linarith)
  have gnear : ∀ s, |s| ≤ 1 / 8 → |refProfile (1 / 8) s| ≤ 1 / 4 := by
    intro s hs
    have lo := abs_le_refProfile σpos s
    have hi := refProfile_le σpos s
    rw [abs_of_nonneg ((abs_nonneg s).trans lo)]
    linarith
  let D : Diffeomorph (I.prod 𝓘(ℝ,Ambient 2)) (I.prod 𝓘(ℝ,Ambient 2)) (Y × Ambient 2)
      (Y × Ambient 2) ∞ :=
    { toFun := shiftMap Θ B
      invFun := shiftMap Θ.symm B
      left_inv := shiftMap_shiftMap keep Θ.symm_apply_apply B
      right_inv := shiftMap_shiftMap keep' Θ.apply_symm_apply B
      contMDiff_toFun := contMDiff_shiftMap Θ.contMDiff.contDiff sB
      contMDiff_invFun := contMDiff_shiftMap Θ.symm.contMDiff.contDiff sB }
  have Dapply (p : Y × Ambient 2) : D p = shiftMap Θ B p := rfl
  have height (p : Y × Ambient 2) : diagH (D p).2 = (Θ (shiftArg B p)).2 := diagH_diagPoint _
  have still (p : Y × Ambient 2) (hs : 1 / 8 ≤ |diagS p.2|) :
      Θ (shiftArg B p) = shiftArg B p := by
    apply fixed
    left
    change clamp (B (p.1,diagS p.2)) = clamp (refProfile (1 / 8) (diagS p.2))
    rw [Bfar _ _ hs,gfar _ hs]
  refine ⟨D,fun p => rfl,?_,fun p => diagS_diagPoint _,?_⟩
  · intro p far
    have fix : Θ (shiftArg B p) = shiftArg B p := by
      by_cases hs : 1 / 8 ≤ |diagS p.2|
      · exact still p hs
      · apply fixed
        right
        have near := (not_le.mp hs).le
        have b1 := Bnear p.1 _ near
        have b2 := gnear _ near
        have e1 : clamp (B (p.1,diagS p.2)) = B (p.1,diagS p.2) := clamp_of_le b1
        have e2 : clamp (refProfile (1 / 8) (diagS p.2)) = refProfile (1 / 8) (diagS p.2) :=
          clamp_of_le b2
        change diagH p.2 ≤ min (clamp (B (p.1,diagS p.2)))
            (clamp (refProfile (1 / 8) (diagS p.2))) - 1 / 8 ∨
          max (clamp (B (p.1,diagS p.2))) (clamp (refProfile (1 / 8) (diagS p.2))) + 1 / 8 ≤
            diagH p.2
        rw [e1,e2]
        have c1 := abs_le.mp b1
        have c2 := abs_le.mp b2
        have ss : diagS p.2 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := sq_le_sq' (abs_le.mp near).1 (abs_le.mp near).2
        have big : (3 / 4 : ℝ) ^ 2 ≤ ‖p.2‖ ^ 2 := pow_le_pow_left₀ (by norm_num) far 2
        rw [norm_sq_diag] at big
        by_cases sign : 0 ≤ diagH p.2
        · right
          have high : 3 / 8 ≤ diagH p.2 := by nlinarith
          have := max_le c1.2 c2.2
          linarith
        · left
          have high : diagH p.2 ≤ -(3 / 8) := by nlinarith
          have := le_min c1.1 c2.1
          linarith
    rw [Dapply]
    change (p.1,diagPoint (diagS p.2,(Θ (shiftArg B p)).2)) = p
    rw [fix]
    change (p.1,diagPoint (diagCoord p.2)) = p
    rw [diagPoint_diagCoord]
  · intro p
    rw [height]
    by_cases hs : 1 / 8 ≤ |diagS p.2|
    · rw [still p hs,Bfar _ _ hs,gfar _ hs]
      rfl
    · have near := (not_le.mp hs).le
      have e1 : clamp (B (p.1,diagS p.2)) = B (p.1,diagS p.2) := clamp_of_le (Bnear p.1 _ near)
      have e2 : clamp (refProfile (1 / 8) (diagS p.2)) = refProfile (1 / 8) (diagS p.2) :=
        clamp_of_le (gnear _ near)
      have h := cut (B (p.1,diagS p.2),refProfile (1 / 8) (diagS p.2)) (diagH p.2)
      change (Θ (shiftArg B p)).2 ≤ clamp (refProfile (1 / 8) (diagS p.2)) ↔
        diagH p.2 ≤ clamp (B (p.1,diagS p.2)) at h
      rw [e1,e2] at h
      exact h

variable [CompactSpace Y] [NeZero m]

/-- Disk recognition for a corner rounding whose diagonal profile varies
along the rim. In the tubular chart the capped handle is the raw corner on
the disks of radius two. On the unit disk over the rim point `y` the body
is `h ≤ B (y,s)`, and it is the capped handle off the unit disks. The
profile is jointly smooth, is `|s|` off an interval of half width at most
`1/8`, and is bounded by `1/4` on it. Its sign relative to the raw corner
is free and may change along the rim and between the two rims. -/
theorem disk_of_diagonal_rim_family (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target)
    (box : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 2 ⊆ κ.source)
    (rimMem : ∀ y, κ (y,0) ∈ attachingRims m)
    (rimSurj : ∀ p ∈ attachingRims m, ∃ y, κ (y,0) = p)
    (raw : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 2 → (κ (y,z) ∈ handleBody m ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    {B : Y × ℝ → ℝ} (sB : ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ B) {a : ℝ} (ha : a ≤ 1 / 8)
    (support : ∀ y s, a ≤ |s| → B (y,s) = |s|) (size : ∀ y s, |s| ≤ a → |B (y,s)| ≤ 1 / 4)
    {Ω : Set P} (closed : IsClosed Ω)
    (rounded : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 1 →
      (κ (y,z) ∈ Ω ↔ diagH z ≤ B (y,diagS z)))
    (agree : ∀ p, p ∉ κ '' (univ ×ˢ closedBall (0:Ambient 2) 1) → (p ∈ Ω ↔ p ∈ handleBody m)) :
    ∃ Z : V ≃ₘ[ℝ] P, Z '' closedBall 0 1 = Ω := by
  classical
  obtain ⟨D,keepY,fixD,sameS,cutD⟩ := exists_rim_family_change sB ha support size
  have unit : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 1 ⊆ κ.source := fun p hp =>
    box ⟨mem_univ _,closedBall_subset_closedBall (by norm_num) hp.2⟩
  have fix : ∀ p : Y × Ambient 2, p ∉ (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 1 → D p = p := by
    intro p hp
    have far : 1 < ‖p.2‖ := by
      by_contra h
      exact hp ⟨mem_univ _,mem_closedBall_zero_iff.mpr (not_lt.mp h)⟩
    exact fixD p (by linarith)
  have ballD : ∀ p : Y × Ambient 2, ‖p.2‖ ≤ 1 → ‖(D.symm p).2‖ ≤ 1 := by
    intro p hp
    by_cases far : 3 / 4 ≤ ‖(D.symm p).2‖
    · have h := fixD _ far
      rw [D.apply_symm_apply] at h
      rw [←h]
      exact hp
    · linarith [not_le.mp far]
  have symY : ∀ p : Y × Ambient 2, (D.symm p).1 = p.1 := by
    intro p
    have h := keepY (D.symm p)
    rw [D.apply_symm_apply] at h
    exact h.symm
  obtain ⟨H,conj,off⟩ := exists_transplant_manifold_diffeomorph κ smooth inv
    (isCompact_univ.prod (isCompact_closedBall (0:Ambient 2) 1)) unit D fix
  have image (p : P) : p ∈ H '' Ω ↔ H.symm p ∈ Ω := by
    change p ∈ H.toEquiv '' Ω ↔ _
    rw [H.toEquiv.image_eq_preimage_symm]
    rfl
  have back (y : Y) (z : Ambient 2) (hz : ‖z‖ ≤ 1) :
      H.symm (κ (y,z)) = κ (y,(D.symm (y,z)).2) := by
    have form : D.symm (y,z) = (y,(D.symm (y,z)).2) := Prod.ext (symY (y,z)) rfl
    have mem : D.symm (y,z) ∈ κ.source :=
      unit ⟨mem_univ _,mem_closedBall_zero_iff.mpr (ballD (y,z) hz)⟩
    have h := conj _ mem
    rw [D.apply_symm_apply] at h
    rw [←form,←h,H.symm_apply_apply]
  have closedH : IsClosed (H '' Ω) := H.toHomeomorph.isClosedMap Ω closed
  obtain ⟨Z,body⟩ := disk_of_union_corner_rounding κ smooth inv box rimMem rimSurj raw
    (σ:=1 / 8) (by norm_num) le_rfl closedH
    (fun y z hz => by
      have cut := cutD (D.symm (y,z))
      have same := sameS (D.symm (y,z))
      rw [D.apply_symm_apply] at cut same
      rw [symY] at cut
      rw [image,back y z hz,rounded y _ (ballD (y,z) hz),smoothUnion_iff_refProfile]
      change diagH (D.symm (y,z)).2 ≤ B (y,diagS (D.symm (y,z)).2) ↔
        diagH z ≤ refProfile (1 / 8) (diagS z)
      change diagS z = diagS (D.symm (y,z)).2 at same
      rw [same]
      exact cut.symm)
    (fun p hp => by
      have fixed : H.symm p = p := by
        have h := congrArg H.symm (off p hp)
        rw [H.symm_apply_apply] at h
        exact h.symm
      rw [image,fixed]
      exact agree p hp)
  refine ⟨Z.trans H.symm,?_⟩
  change (H.symm ∘ Z) '' closedBall 0 1 = Ω
  rw [image_comp,body]
  exact H.toEquiv.symm_image_image Ω

end DiagonalCorner

open DiagonalCorner
variable {Y EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {I : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [CompactSpace Y]
  [NeZero m]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {f : ImmersedRegion (m+1) M N}

/-- The unmarked two-holed disk presentation of the source of a standard
handle presentation whose capped body is a corner rounding with a diagonal
profile varying along the rim. -/
theorem StandardHandlePresentation.puncturedPresentation_of_diagonal_rim_family [T2Space M]
    [CompactSpace M] (A : StandardHandlePresentation f)
    (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target)
    (box : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 2 ⊆ κ.source)
    (rimMem : ∀ y, κ (y,0) ∈ attachingRims m)
    (rimSurj : ∀ p ∈ attachingRims m, ∃ y, κ (y,0) = p)
    (raw : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 2 → (κ (y,z) ∈ handleBody m ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    {B : Y × ℝ → ℝ} (sB : ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ B) {a : ℝ} (ha : a ≤ 1 / 8)
    (support : ∀ y s, a ≤ |s| → B (y,s) = |s|) (size : ∀ y s, |s| ≤ a → |B (y,s)| ≤ 1 / 4)
    (rounded : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 1 →
      (κ (y,z) ∈ A.cappedBody ↔ diagH z ≤ B (y,diagS z)))
    (agree : ∀ p, p ∉ κ '' (univ ×ˢ closedBall (0:Ambient 2) 1) →
      (p ∈ A.cappedBody ↔ p ∈ handleBody m)) :
    Nonempty (PuncturedPresentation (m+1) M N) :=
  A.puncturedPresentation_of_disk (disk_of_diagonal_rim_family κ smooth inv box rimMem
    rimSurj raw sB ha support size A.compact_cappedBody.isClosed rounded agree)

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.DiagonalCorner.exists_universal_shift,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.DiagonalCorner.exists_rim_family_change,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.DiagonalCorner.disk_of_diagonal_rim_family,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_diagonal_rim_family] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_diagonal_rim_family
