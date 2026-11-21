import ExtendibilityPaper.SectionNine.BridgeMonotoneCornerEndpoint

/-! Disk recognition for inward and outward corner roundings by the diagonal
of the corner chart.

A coordinatewise monotone profile which cuts out the raw corner on an outer
buffer contains the raw corner, so `disk_of_monotone_corner_rounding` only
covers roundings which add material. A groove, which removes material, is
not of that form.

Here the rounding is written along the diagonal of its own corner chart.
With `h = (u + v) / 2` and `s = (u - v) / 2` the raw corner is `h ≤ |s|`. The
body is `h ≤ β s` on the unit disks of the tubular chart, where `β` is any
smooth function which is `|s|` off a short interval. It may lie above `|s|`,
below it, or cross it. No monotonicity in `u` and `v` is required and no
sign of a derivative in a physical direction.

The reference is the standard smooth union, which is the graph
`h ≤ refProfile σ s`. Both bodies are subgraphs over the same diagonal
coordinate, so a diffeomorphism of the corner plane which moves each line
`s = const` in itself and is the identity off a disk of radius `3/4` maps
one onto the other. It is transplanted through the tubular chart, whose
base is a compact manifold, and the reference body is a disk by the
additive theorem. The profile is the same on every normal disk. -/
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

/-- The coordinate along the anti-diagonal of the corner plane. -/
def diagS (z : Ambient 2) : ℝ := (z 0 - z 1) / 2

/-- The coordinate along the diagonal of the corner plane. -/
def diagH (z : Ambient 2) : ℝ := (z 0 + z 1) / 2

/-- The diagonal coordinates of a point of the corner plane. -/
def diagCoord (z : Ambient 2) : ℝ × ℝ := (diagS z,diagH z)

/-- The point of the corner plane with given diagonal coordinates. -/
def diagPoint (w : ℝ × ℝ) : Ambient 2 :=
  (w.2 + w.1) • EuclideanSpace.single (0:Fin 2) (1:ℝ) +
    (w.2 - w.1) • EuclideanSpace.single (1:Fin 2) (1:ℝ)

theorem diagPoint_zero (w : ℝ × ℝ) : diagPoint w 0 = w.2 + w.1 := by simp [diagPoint]

theorem diagPoint_one (w : ℝ × ℝ) : diagPoint w 1 = w.2 - w.1 := by simp [diagPoint]

theorem diagCoord_diagPoint (w : ℝ × ℝ) : diagCoord (diagPoint w) = w := by
  refine Prod.ext ?_ ?_
  · change (diagPoint w 0 - diagPoint w 1) / 2 = w.1
    rw [diagPoint_zero,diagPoint_one]
    ring
  · change (diagPoint w 0 + diagPoint w 1) / 2 = w.2
    rw [diagPoint_zero,diagPoint_one]
    ring

theorem diagPoint_diagCoord (z : Ambient 2) : diagPoint (diagCoord z) = z := by
  ext i
  fin_cases i
  · change diagPoint (diagCoord z) 0 = z 0
    rw [diagPoint_zero]
    change (z 0 + z 1) / 2 + (z 0 - z 1) / 2 = z 0
    ring
  · change diagPoint (diagCoord z) 1 = z 1
    rw [diagPoint_one]
    change (z 0 + z 1) / 2 - (z 0 - z 1) / 2 = z 1
    ring

theorem norm_sq_diag (z : Ambient 2) : ‖z‖ ^ 2 = 2 * (diagS z ^ 2 + diagH z ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  unfold diagS diagH
  ring

theorem contDiff_diagCoord : ContDiff ℝ ∞ diagCoord := by
  have c0 : ContDiff ℝ ∞ (fun z : Ambient 2 => z 0) :=
    (EuclideanSpace.proj (0:Fin 2) : Ambient 2 →L[ℝ] ℝ).contDiff
  have c1 : ContDiff ℝ ∞ (fun z : Ambient 2 => z 1) :=
    (EuclideanSpace.proj (1:Fin 2) : Ambient 2 →L[ℝ] ℝ).contDiff
  exact ((c0.sub c1).div_const 2).prodMk ((c0.add c1).div_const 2)

theorem contDiff_diagPoint : ContDiff ℝ ∞ diagPoint :=
  ((contDiff_snd.add contDiff_fst).smul contDiff_const).add
    ((contDiff_snd.sub contDiff_fst).smul contDiff_const)

/-- A diffeomorphism of the plane of diagonal coordinates as a
diffeomorphism of the corner plane. -/
def diagConj (D₀ : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) : Ambient 2 ≃ₘ[ℝ] Ambient 2 where
  toFun z := diagPoint (D₀ (diagCoord z))
  invFun z := diagPoint (D₀.symm (diagCoord z))
  left_inv z := by
    change diagPoint (D₀.symm (diagCoord (diagPoint (D₀ (diagCoord z))))) = z
    rw [diagCoord_diagPoint,D₀.symm_apply_apply,diagPoint_diagCoord]
  right_inv z := by
    change diagPoint (D₀ (diagCoord (diagPoint (D₀.symm (diagCoord z))))) = z
    rw [diagCoord_diagPoint,D₀.apply_symm_apply,diagPoint_diagCoord]
  contMDiff_toFun :=
    (contDiff_diagPoint.comp (D₀.contMDiff.contDiff.comp contDiff_diagCoord)).contMDiff
  contMDiff_invFun :=
    (contDiff_diagPoint.comp (D₀.symm.contMDiff.contDiff.comp contDiff_diagCoord)).contMDiff

theorem diagCoord_diagConj (D₀ : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (z : Ambient 2) :
    diagCoord (diagConj D₀ z) = D₀ (diagCoord z) := diagCoord_diagPoint _

/-- The graph of the standard smooth union over the diagonal coordinate. -/
def refProfile (σ s : ℝ) : ℝ := σ * ramp (σ⁻¹ * (2 * s)) - s

theorem contDiff_refProfile (σ : ℝ) : ContDiff ℝ ∞ (refProfile σ) :=
  (contDiff_const.mul (contDiff_ramp.comp (contDiff_const.mul (contDiff_const.mul contDiff_id)))).sub
    contDiff_id

private theorem scaled {σ : ℝ} (hσ : 0 < σ) (s : ℝ) : σ * (σ⁻¹ * (2 * s)) = 2 * s := by
  rw [←mul_assoc,mul_inv_cancel₀ hσ.ne',one_mul]

/-- The reference graph lies above the raw corner: the smooth union adds
material. -/
theorem abs_le_refProfile {σ : ℝ} (hσ : 0 < σ) (s : ℝ) : |s| ≤ refProfile σ s := by
  have lo := mul_nonneg hσ.le (ramp_nonneg (σ⁻¹ * (2 * s)))
  have up := mul_le_mul_of_nonneg_left (RimChart.ramp_ge_self (σ⁻¹ * (2 * s))) hσ.le
  rw [scaled hσ] at up
  rw [refProfile,abs_le']
  constructor <;> linarith

theorem refProfile_le {σ : ℝ} (hσ : 0 < σ) (s : ℝ) : refProfile σ s ≤ |s| + σ := by
  have bound := mul_le_mul_of_nonneg_left (ramp_le (σ⁻¹ * (2 * s))) hσ.le
  rw [refProfile]
  rcases le_total 0 s with h|h
  · have arg : 0 ≤ σ⁻¹ * (2 * s) := mul_nonneg (inv_nonneg.mpr hσ.le) (by linarith)
    rw [max_eq_left arg,mul_add,scaled hσ,mul_one] at bound
    rw [abs_of_nonneg h]
    linarith
  · have arg : σ⁻¹ * (2 * s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hσ.le) (by linarith)
    rw [max_eq_right arg,zero_add,mul_one] at bound
    rw [abs_of_nonpos h]
    linarith

/-- The reference graph is the raw corner off the interval of half width
`σ / 2`. -/
theorem refProfile_of_far {σ : ℝ} (hσ : 0 < σ) {s : ℝ} (far : σ / 2 ≤ |s|) :
    refProfile σ s = |s| := by
  rcases le_abs.mp far with pos|neg
  · have arg : 1 ≤ σ⁻¹ * (2 * s) := by
      rw [le_inv_mul_iff₀ hσ]
      linarith
    rw [refProfile,ramp_of_one_le arg,scaled hσ,abs_of_nonneg (by linarith)]
    ring
  · have arg : σ⁻¹ * (2 * s) ≤ -1 := by
      rw [inv_mul_le_iff₀ hσ]
      linarith
    rw [refProfile,ramp_of_le_neg_one arg,mul_zero,zero_sub,abs_of_nonpos (by linarith)]

/-- The standard smooth union of the two corner coordinates is the
subgraph of the reference graph over the diagonal coordinate. -/
theorem smoothUnion_iff_refProfile (σ : ℝ) (z : Ambient 2) :
    smoothUnion σ (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (z 0,z 1) ≤ 0 ↔
      diagH z ≤ refProfile σ (diagS z) := by
  have arg : 2 * ((z 0 - z 1) / 2) = z 0 - z 1 := by ring
  change z 0 - σ * ramp (σ⁻¹ * (z 0 - z 1)) ≤ 0 ↔
    (z 0 + z 1) / 2 ≤ σ * ramp (σ⁻¹ * (2 * ((z 0 - z 1) / 2))) - (z 0 - z 1) / 2
  rw [arg]
  constructor <;> intro h <;> linarith

/-- The change of graph in the corner plane. The profile `β` is smooth,
is `|s|` off an interval of half width at most `1/8` and is bounded by
`1/4` on it. A diffeomorphism of the corner plane which is the identity off
the disk of radius `3/4` and moves each line `s = const` in itself maps the
subgraph of `β` onto the subgraph of the reference graph at depth `1/8`.
The profile may lie on either side of the raw corner. -/
theorem exists_diagonal_change {β : ℝ → ℝ} (sβ : ContDiff ℝ ∞ β) {a : ℝ} (ha : a ≤ 1 / 8)
    (support : ∀ s, a ≤ |s| → β s = |s|) (size : ∀ s, |s| ≤ a → |β s| ≤ 1 / 4) :
    ∃ D : Ambient 2 ≃ₘ[ℝ] Ambient 2, (∀ z, 3 / 4 ≤ ‖z‖ → D z = z) ∧
      (∀ z, diagS (D z) = diagS z) ∧
      ∀ z, (diagH (D z) ≤ refProfile (1 / 8) (diagS z) ↔ diagH z ≤ β (diagS z)) := by
  have σpos : (0:ℝ) < 1 / 8 := by norm_num
  have βfar : ∀ s, 1 / 8 ≤ |s| → β s = |s| := fun s h => support s (ha.trans h)
  have βnear : ∀ s, |s| ≤ 1 / 8 → |β s| ≤ 1 / 4 := by
    intro s hs
    by_cases inner : |s| ≤ a
    · exact size s inner
    · rw [support s (not_le.mp inner).le,abs_abs]
      linarith
  have gfar : ∀ s, 1 / 8 ≤ |s| → refProfile (1 / 8) s = |s| :=
    fun s h => refProfile_of_far σpos (by linarith)
  have gnear : ∀ s, |s| ≤ 1 / 8 → |refProfile (1 / 8) s| ≤ 1 / 4 := by
    intro s hs
    have lo := abs_le_refProfile σpos s
    have hi := refProfile_le σpos s
    rw [abs_of_nonneg ((abs_nonneg s).trans lo)]
    linarith
  have bounded : ∀ s, |refProfile (1 / 8) s - β s| ≤ 1 := by
    intro s
    by_cases far : 1 / 8 ≤ |s|
    · rw [gfar s far,βfar s far,sub_self,abs_zero]
      norm_num
    · have near := (not_le.mp far).le
      have b1 := abs_le.mp (βnear s near)
      have b2 := abs_le.mp (gnear s near)
      exact abs_le.mpr ⟨by linarith [b1.2,b2.1],by linarith [b1.1,b2.2]⟩
  obtain ⟨D₀,dfst,-,dcut,dfix⟩ := compare_seam_graphs (X:=ℝ) β (refProfile (1 / 8)) sβ
    (contDiff_refProfile _) 1 bounded (w:=1 / 8) (by norm_num)
  refine ⟨diagConj D₀,?_,?_,?_⟩
  · intro z far
    have still : D₀ (diagS z,diagH z) = (diagS z,diagH z) := by
      apply dfix
      by_cases hs : 1 / 8 ≤ |diagS z|
      · left
        rw [βfar _ hs,gfar _ hs]
      · right
        have near := (not_le.mp hs).le
        have b1 := abs_le.mp (βnear _ near)
        have b2 := abs_le.mp (gnear _ near)
        have ss : diagS z ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := sq_le_sq' (abs_le.mp near).1 (abs_le.mp near).2
        have big : (3 / 4 : ℝ) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by norm_num) far 2
        rw [norm_sq_diag] at big
        by_cases sign : 0 ≤ diagH z
        · right
          have high : 3 / 8 ≤ diagH z := by nlinarith
          have := max_le b1.2 b2.2
          linarith
        · left
          have high : diagH z ≤ -(3 / 8) := by nlinarith
          have := le_min b1.1 b2.1
          linarith
    change diagPoint (D₀ (diagCoord z)) = z
    change diagPoint (D₀ (diagS z,diagH z)) = z
    rw [still]
    exact diagPoint_diagCoord z
  · intro z
    have h := congrArg Prod.fst (diagCoord_diagConj D₀ z)
    change diagS (diagConj D₀ z) = (D₀ (diagS z,diagH z)).1 at h
    rw [h,dfst]
  · intro z
    have h := congrArg Prod.snd (diagCoord_diagConj D₀ z)
    change diagH (diagConj D₀ z) = (D₀ (diagS z,diagH z)).2 at h
    rw [h]
    exact (dcut (diagS z) (diagH z)).1

/-- The explicit groove profile at scale `σ`: the reference graph lowered by
`2 σ` over the interval of half width `σ / 2` and left unchanged off the
interval of half width `σ`. -/
def grooveProfile (σ s : ℝ) : ℝ :=
  refProfile σ s - 2 * σ * Real.smoothTransition ((σ ^ 2 - s ^ 2) / (3 * σ ^ 2 / 4))

theorem contDiff_grooveProfile (σ : ℝ) : ContDiff ℝ ∞ (grooveProfile σ) :=
  (contDiff_refProfile σ).sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)))

private theorem groove_cut_far {σ : ℝ} (hσ : 0 < σ) {s : ℝ} (far : σ ≤ |s|) :
    Real.smoothTransition ((σ ^ 2 - s ^ 2) / (3 * σ ^ 2 / 4)) = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have sq : σ ^ 2 ≤ s ^ 2 := by
    rw [←sq_abs s]
    exact pow_le_pow_left₀ hσ.le far 2
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

private theorem groove_cut_near {σ : ℝ} (hσ : 0 < σ) {s : ℝ} (near : |s| ≤ σ / 2) :
    Real.smoothTransition ((σ ^ 2 - s ^ 2) / (3 * σ ^ 2 / 4)) = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have sq : s ^ 2 ≤ (σ / 2) ^ 2 := sq_le_sq' (abs_le.mp near).1 (abs_le.mp near).2
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- The groove profile is the raw corner off the interval of half width
`σ`. -/
theorem grooveProfile_of_far {σ : ℝ} (hσ : 0 < σ) {s : ℝ} (far : σ ≤ |s|) :
    grooveProfile σ s = |s| := by
  rw [grooveProfile,groove_cut_far hσ far,mul_zero,sub_zero,refProfile_of_far hσ (by linarith)]

/-- The groove profile lies below the raw corner: it removes material. -/
theorem grooveProfile_le_abs {σ : ℝ} (hσ : 0 < σ) (s : ℝ) : grooveProfile σ s ≤ |s| := by
  by_cases near : |s| ≤ σ / 2
  · rw [grooveProfile,groove_cut_near hσ near,mul_one]
    linarith [refProfile_le hσ s]
  · have cut := Real.smoothTransition.nonneg ((σ ^ 2 - s ^ 2) / (3 * σ ^ 2 / 4))
    have term := mul_nonneg (by linarith : 0 ≤ 2 * σ) cut
    rw [grooveProfile,refProfile_of_far hσ (not_le.mp near).le]
    linarith

/-- The groove removes the rim itself. -/
theorem grooveProfile_zero_neg {σ : ℝ} (hσ : 0 < σ) : grooveProfile σ 0 < 0 := by
  have near : |(0:ℝ)| ≤ σ / 2 := by rw [abs_zero]; linarith
  have top := refProfile_le hσ 0
  rw [abs_zero] at top
  rw [grooveProfile,groove_cut_near hσ near,mul_one]
  linarith

theorem grooveProfile_abs_le {σ : ℝ} (hσ : 0 < σ) (small : σ ≤ 1 / 8) {s : ℝ} (near : |s| ≤ σ) :
    |grooveProfile σ s| ≤ 1 / 4 := by
  have cut0 := Real.smoothTransition.nonneg ((σ ^ 2 - s ^ 2) / (3 * σ ^ 2 / 4))
  have cut1 := Real.smoothTransition.le_one ((σ ^ 2 - s ^ 2) / (3 * σ ^ 2 / 4))
  have term0 := mul_nonneg (by linarith : 0 ≤ 2 * σ) cut0
  have term1 := mul_le_mul_of_nonneg_left cut1 (by linarith : 0 ≤ 2 * σ)
  have lo := abs_le_refProfile hσ s
  have hi := refProfile_le hσ s
  rw [grooveProfile,abs_le]
  constructor <;> linarith [abs_nonneg s]

variable {Y EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {I : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]

/-- A body which is the subgraph of a profile below the raw corner on the
unit disks, and the capped handle off them, lies in the capped handle. -/
theorem subset_handleBody_of_inward (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (raw : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 2 → (κ (y,z) ∈ handleBody m ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    {β : ℝ → ℝ} (inward : ∀ s, β s ≤ |s|) {Ω : Set P}
    (rounded : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 1 → (κ (y,z) ∈ Ω ↔ diagH z ≤ β (diagS z)))
    (agree : ∀ p, p ∉ κ '' (univ ×ˢ closedBall (0:Ambient 2) 1) → (p ∈ Ω ↔ p ∈ handleBody m)) :
    Ω ⊆ handleBody m := by
  intro p hp
  by_cases tube : p ∈ κ '' (univ ×ˢ closedBall (0:Ambient 2) 1)
  · obtain ⟨⟨y,z⟩,hz,rfl⟩ := tube
    have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.2
    have test := ((rounded y z hz').mp hp).trans (inward _)
    have test' : (z 0 + z 1) / 2 ≤ |(z 0 - z 1) / 2| := test
    rw [raw y z (by linarith)]
    by_contra both
    have a : 0 < z 0 := by
      by_contra h
      exact both (Or.inl (not_lt.mp h))
    have b : 0 < z 1 := by
      by_contra h
      exact both (Or.inr (not_lt.mp h))
    rcases le_abs.mp test' with h|h <;> linarith
  · exact (agree p tube).mp hp

variable [CompactSpace Y] [NeZero m]

/-- Disk recognition for a corner rounding written along the diagonal of
its own tubular chart. In the chart the capped handle is the raw corner on
the disks of radius two. On the unit disks the body is `h ≤ β s` in the
diagonal coordinates, and it is the capped handle off them. The profile `β`
is smooth, is `|s|` off an interval of half width at most `1/8`, and is
bounded by `1/4` on it. It may add material, remove material, or both. Then
the body is the image of the closed unit ball under a global
diffeomorphism. -/
theorem disk_of_diagonal_corner_rounding (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target)
    (box : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 2 ⊆ κ.source)
    (rimMem : ∀ y, κ (y,0) ∈ attachingRims m)
    (rimSurj : ∀ p ∈ attachingRims m, ∃ y, κ (y,0) = p)
    (raw : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 2 → (κ (y,z) ∈ handleBody m ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    {β : ℝ → ℝ} (sβ : ContDiff ℝ ∞ β) {a : ℝ} (ha : a ≤ 1 / 8)
    (support : ∀ s, a ≤ |s| → β s = |s|) (size : ∀ s, |s| ≤ a → |β s| ≤ 1 / 4)
    {Ω : Set P} (closed : IsClosed Ω)
    (rounded : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 1 → (κ (y,z) ∈ Ω ↔ diagH z ≤ β (diagS z)))
    (agree : ∀ p, p ∉ κ '' (univ ×ˢ closedBall (0:Ambient 2) 1) → (p ∈ Ω ↔ p ∈ handleBody m)) :
    ∃ Z : V ≃ₘ[ℝ] P, Z '' closedBall 0 1 = Ω := by
  classical
  obtain ⟨DE,fixE,sameS,cutE⟩ := exists_diagonal_change sβ ha support size
  have ballE : ∀ z : Ambient 2, ‖z‖ ≤ 1 → ‖DE.symm z‖ ≤ 1 := by
    intro z hz
    by_cases far : 3 / 4 ≤ ‖DE.symm z‖
    · have h := fixE _ far
      rw [DE.apply_symm_apply] at h
      rw [←h]
      exact hz
    · linarith [not_le.mp far]
  let D := (Diffeomorph.refl I Y ∞).prodCongr DE
  have Dapply (p : Y × Ambient 2) : D p = (p.1,DE p.2) := rfl
  have unit : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 1 ⊆ κ.source := fun p hp =>
    box ⟨mem_univ _,closedBall_subset_closedBall (by norm_num) hp.2⟩
  have fix : ∀ p : Y × Ambient 2, p ∉ (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 1 → D p = p := by
    intro p hp
    have far : 1 < ‖p.2‖ := by
      by_contra h
      exact hp ⟨mem_univ _,mem_closedBall_zero_iff.mpr (not_lt.mp h)⟩
    rw [Dapply,fixE p.2 (by linarith)]
  obtain ⟨H,conj,off⟩ := exists_transplant_manifold_diffeomorph κ smooth inv
    (isCompact_univ.prod (isCompact_closedBall (0:Ambient 2) 1)) unit D fix
  have image (p : P) : p ∈ H '' Ω ↔ H.symm p ∈ Ω := by
    change p ∈ H.toEquiv '' Ω ↔ _
    rw [H.toEquiv.image_eq_preimage_symm]
    rfl
  have back (y : Y) (z : Ambient 2) (hz : ‖z‖ ≤ 1) : H.symm (κ (y,z)) = κ (y,DE.symm z) := by
    have mem : ((y,DE.symm z) : Y × Ambient 2) ∈ κ.source :=
      unit ⟨mem_univ _,mem_closedBall_zero_iff.mpr (ballE z hz)⟩
    have h := conj _ mem
    rw [Dapply] at h
    change H (κ (y,DE.symm z)) = κ (y,DE (DE.symm z)) at h
    rw [DE.apply_symm_apply] at h
    rw [←h,H.symm_apply_apply]
  have closedH : IsClosed (H '' Ω) := H.toHomeomorph.isClosedMap Ω closed
  obtain ⟨Z,body⟩ := disk_of_union_corner_rounding κ smooth inv box rimMem rimSurj raw
    (σ:=1 / 8) (by norm_num) le_rfl closedH
    (fun y z hz => by
      have cut := cutE (DE.symm z)
      have same := sameS (DE.symm z)
      rw [DE.apply_symm_apply] at cut same
      rw [image,back y z hz,rounded y _ (ballE z hz),smoothUnion_iff_refProfile,same]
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

/-- Disk recognition for the explicit groove at scale `σ ≤ 1/8` in its own
tubular chart. The body is contained in the capped handle and does not
contain the rims. -/
theorem disk_of_groove_corner_rounding (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target)
    (box : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 2 ⊆ κ.source)
    (rimMem : ∀ y, κ (y,0) ∈ attachingRims m)
    (rimSurj : ∀ p ∈ attachingRims m, ∃ y, κ (y,0) = p)
    (raw : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 2 → (κ (y,z) ∈ handleBody m ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    {σ : ℝ} (hσ : 0 < σ) (small : σ ≤ 1 / 8) {Ω : Set P} (closed : IsClosed Ω)
    (rounded : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 1 →
      (κ (y,z) ∈ Ω ↔ diagH z ≤ grooveProfile σ (diagS z)))
    (agree : ∀ p, p ∉ κ '' (univ ×ˢ closedBall (0:Ambient 2) 1) → (p ∈ Ω ↔ p ∈ handleBody m)) :
    (∃ Z : V ≃ₘ[ℝ] P, Z '' closedBall 0 1 = Ω) ∧ Ω ⊆ handleBody m ∧
      ∀ p ∈ attachingRims m, p ∉ Ω := by
  refine ⟨disk_of_diagonal_corner_rounding κ smooth inv box rimMem rimSurj raw
    (contDiff_grooveProfile σ) small (fun s far => grooveProfile_of_far hσ far)
    (fun s near => grooveProfile_abs_le hσ small near) closed rounded agree,
    subset_handleBody_of_inward κ raw (grooveProfile_le_abs hσ) rounded agree,?_⟩
  intro p hp mem
  obtain ⟨y,rfl⟩ := rimSurj p hp
  have zero : ‖(0:Ambient 2)‖ ≤ 1 := by rw [norm_zero]; norm_num
  have test := (rounded y 0 zero).mp mem
  have h0 : diagH (0:Ambient 2) = 0 := by simp [diagH]
  have s0 : diagS (0:Ambient 2) = 0 := by simp [diagS]
  rw [h0,s0] at test
  exact (not_le.mpr (grooveProfile_zero_neg hσ)) test

end DiagonalCorner

open DiagonalCorner
variable {Y EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {I : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [CompactSpace Y]
  [NeZero m]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {f : ImmersedRegion (m+1) M N}

/-- The unmarked two-holed disk presentation of the source of a standard
handle presentation whose capped body is a corner rounding written along
the diagonal of its own tubular chart. Inward grooves, for which the capped
body lies in the capped handle, are included. -/
theorem StandardHandlePresentation.puncturedPresentation_of_diagonal_corner [T2Space M]
    [CompactSpace M] (A : StandardHandlePresentation f)
    (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target)
    (box : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 2 ⊆ κ.source)
    (rimMem : ∀ y, κ (y,0) ∈ attachingRims m)
    (rimSurj : ∀ p ∈ attachingRims m, ∃ y, κ (y,0) = p)
    (raw : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 2 → (κ (y,z) ∈ handleBody m ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    {β : ℝ → ℝ} (sβ : ContDiff ℝ ∞ β) {a : ℝ} (ha : a ≤ 1 / 8)
    (support : ∀ s, a ≤ |s| → β s = |s|) (size : ∀ s, |s| ≤ a → |β s| ≤ 1 / 4)
    (rounded : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 1 →
      (κ (y,z) ∈ A.cappedBody ↔ diagH z ≤ β (diagS z)))
    (agree : ∀ p, p ∉ κ '' (univ ×ˢ closedBall (0:Ambient 2) 1) →
      (p ∈ A.cappedBody ↔ p ∈ handleBody m)) :
    Nonempty (PuncturedPresentation (m+1) M N) :=
  A.puncturedPresentation_of_disk (disk_of_diagonal_corner_rounding κ smooth inv box rimMem
    rimSurj raw sβ ha support size A.compact_cappedBody.isClosed rounded agree)

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.DiagonalCorner.exists_diagonal_change,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.DiagonalCorner.grooveProfile_le_abs,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.DiagonalCorner.subset_handleBody_of_inward,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.DiagonalCorner.disk_of_diagonal_corner_rounding,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.DiagonalCorner.disk_of_groove_corner_rounding,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_diagonal_corner] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_diagonal_corner
