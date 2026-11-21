import ExtendibilityPaper.SectionNine.BridgeReferenceTransverseFilletBox

/-! An explicit tilted flow box around both rims.

The chart is `κ (y,τ) = (9 - 6 ‖y‖ + c (τ - 1), τ • (‖y‖⁻¹ • y))` on the
product of the transverse space with the line. The fibre coordinate `τ` is
the physical transverse radius, the direction of `y` is the angular
coordinate, and the norm of `y` encodes the height: the band `‖y‖ ≈ 1` is
mapped to heights near `3` and the band `‖y‖ ≈ 2` to heights near `-3`. One
chart on one finite dimensional base therefore covers both rim spheres. Its
inverse is explicit.

The fibre direction is `(c, ‖x‖⁻¹ • x)` at the point `(t,x)`. For `c ≠ 0` it
is not radial. For `|c| ≤ 1/4` it is outward for the wall function and for
the cap function on the whole box over the two bands and the fibre interval
`(3/4,5/4)`. The box stays near the center heights, each of its fibres
starts in the capped handle and ends off it, and the image of its compact
core contains an explicit closed window around the rims. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry ReferenceFillet
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m

/-- The tilted two-rim chart map. -/
def twoRimMap (m : ℕ) (c : ℝ) (z : Ambient m × ℝ) : ℝ × Ambient m :=
  (9 - 6 * ‖z.1‖ + c * (z.2 - 1), z.2 • (‖z.1‖⁻¹ • z.1))

/-- The explicit inverse of the tilted two-rim chart map. -/
def twoRimInv (m : ℕ) (c : ℝ) (q : ℝ × Ambient m) : Ambient m × ℝ :=
  (((9 - q.1 + c * (‖q.2‖ - 1)) / 6) • (‖q.2‖⁻¹ • q.2), ‖q.2‖)

/-- The fibre direction of the chart at a physical point. -/
def tiltField (c : ℝ) (q : ℝ × Ambient m) : ℝ × Ambient m := (c, ‖q.2‖⁻¹ • q.2)

private theorem unit_norm {y : E} (hy : y ≠ 0) : ‖‖y‖⁻¹ • y‖ = 1 := by
  rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

private theorem radius_norm {y : E} (hy : y ≠ 0) (τ : ℝ) : ‖τ • (‖y‖⁻¹ • y)‖ = |τ| := by
  rw [norm_smul,unit_norm hy,mul_one,Real.norm_eq_abs]

theorem twoRimMap_fst (c : ℝ) (y : E) (τ : ℝ) :
    (twoRimMap m c (y,τ)).1 = 9 - 6 * ‖y‖ + c * (τ - 1) := rfl

theorem twoRimMap_snd_norm (c : ℝ) {y : E} (hy : y ≠ 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖(twoRimMap m c (y,τ)).2‖ = τ := by
  change ‖τ • (‖y‖⁻¹ • y)‖ = τ
  rw [radius_norm hy,abs_of_nonneg hτ]

theorem twoRimInv_twoRimMap (c : ℝ) {z : E × ℝ} (hy : z.1 ≠ 0) (hτ : 0 < z.2) :
    twoRimInv m c (twoRimMap m c z) = z := by
  obtain ⟨y,τ⟩ := z
  have ρ0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have nrm : ‖τ • (‖y‖⁻¹ • y)‖ = τ := by rw [radius_norm hy,abs_of_pos hτ]
  have scalar : (9 - (9 - 6 * ‖y‖ + c * (τ - 1)) + c * (τ - 1)) / 6 * τ⁻¹ * τ * ‖y‖⁻¹ = 1 := by
    have τ0 : τ ≠ 0 := hτ.ne'
    field_simp
    ring
  change (((9 - (9 - 6 * ‖y‖ + c * (τ - 1)) + c * (‖τ • (‖y‖⁻¹ • y)‖ - 1)) / 6) •
    (‖τ • (‖y‖⁻¹ • y)‖⁻¹ • (τ • (‖y‖⁻¹ • y))), ‖τ • (‖y‖⁻¹ • y)‖) = (y,τ)
  rw [nrm,smul_smul,smul_smul,smul_smul,scalar,one_smul]

theorem twoRimMap_twoRimInv (c : ℝ) {q : P} (hx : q.2 ≠ 0)
    (hq : 0 < 9 - q.1 + c * (‖q.2‖ - 1)) : twoRimMap m c (twoRimInv m c q) = q := by
  obtain ⟨t,x⟩ := q
  have n0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hq' : 0 < 9 - t + c * (‖x‖ - 1) := hq
  have lam : 0 < (9 - t + c * (‖x‖ - 1)) / 6 := by positivity
  have nrm : ‖((9 - t + c * (‖x‖ - 1)) / 6) • (‖x‖⁻¹ • x)‖ = (9 - t + c * (‖x‖ - 1)) / 6 := by
    rw [norm_smul,unit_norm hx,mul_one,Real.norm_eq_abs,abs_of_pos lam]
  have scalar : ‖x‖ * ((9 - t + c * (‖x‖ - 1)) / 6)⁻¹ *
      ((9 - t + c * (‖x‖ - 1)) / 6) * ‖x‖⁻¹ = 1 := by
    have l0 := lam.ne'
    field_simp
  change (9 - 6 * ‖((9 - t + c * (‖x‖ - 1)) / 6) • (‖x‖⁻¹ • x)‖ + c * (‖x‖ - 1),
    ‖x‖ • (‖((9 - t + c * (‖x‖ - 1)) / 6) • (‖x‖⁻¹ • x)‖⁻¹ •
      (((9 - t + c * (‖x‖ - 1)) / 6) • (‖x‖⁻¹ • x)))) = (t,x)
  rw [nrm,smul_smul,smul_smul,smul_smul,scalar,one_smul]
  refine Prod.ext ?_ rfl
  change 9 - 6 * ((9 - t + c * (‖x‖ - 1)) / 6) + c * (‖x‖ - 1) = t
  ring

/-- The chart map is smooth where the base point is nonzero. -/
theorem contDiffOn_twoRimMap (c : ℝ) :
    ContDiffOn ℝ ∞ (twoRimMap m c) {z : E × ℝ | z.1 ≠ 0 ∧ 0 < z.2} := by
  intro z hz
  have n : ContDiffAt ℝ ∞ (fun w : E × ℝ => ‖w.1‖) z := (contDiffAt_norm ℝ hz.1).comp z contDiffAt_fst
  have first : ContDiffAt ℝ ∞ (fun w : E × ℝ => 9 - 6 * ‖w.1‖ + c * (w.2 - 1)) z :=
    (contDiffAt_const.sub (contDiffAt_const.mul n)).add
      (contDiffAt_const.mul (contDiffAt_snd.sub contDiffAt_const))
  have second : ContDiffAt ℝ ∞ (fun w : E × ℝ => w.2 • (‖w.1‖⁻¹ • w.1)) z :=
    contDiffAt_snd.smul ((n.inv (norm_ne_zero_iff.mpr hz.1)).smul contDiffAt_fst)
  exact (first.prodMk second).contDiffWithinAt

/-- The inverse is smooth where the transverse part is nonzero. -/
theorem contDiffOn_twoRimInv (c : ℝ) :
    ContDiffOn ℝ ∞ (twoRimInv m c) {q : P | q.2 ≠ 0 ∧ 0 < 9 - q.1 + c * (‖q.2‖ - 1)} := by
  intro q hq
  have n : ContDiffAt ℝ ∞ (fun w : P => ‖w.2‖) q := (contDiffAt_norm ℝ hq.1).comp q contDiffAt_snd
  have scale : ContDiffAt ℝ ∞ (fun w : P => (9 - w.1 + c * (‖w.2‖ - 1)) / 6) q :=
    ((contDiffAt_const.sub contDiffAt_fst).add
      (contDiffAt_const.mul (n.sub contDiffAt_const))).div_const 6
  have first : ContDiffAt ℝ ∞
      (fun w : P => ((9 - w.1 + c * (‖w.2‖ - 1)) / 6) • (‖w.2‖⁻¹ • w.2)) q :=
    scale.smul ((n.inv (norm_ne_zero_iff.mpr hq.1)).smul contDiffAt_snd)
  exact (first.prodMk n).contDiffWithinAt

/-- The tilted two-rim chart. -/
def twoRimChart (m : ℕ) (c : ℝ) : OpenPartialHomeomorph (Ambient m × ℝ) (ℝ × Ambient m) where
  toFun := twoRimMap m c
  invFun := twoRimInv m c
  source := {z | z.1 ≠ 0 ∧ 0 < z.2}
  target := {q | q.2 ≠ 0 ∧ 0 < 9 - q.1 + c * (‖q.2‖ - 1)}
  map_source' := by
    rintro ⟨y,τ⟩ ⟨hy,hτ⟩
    have hy' : y ≠ 0 := hy
    have hτ' : 0 < τ := hτ
    have nrm := twoRimMap_snd_norm (m:=m) c hy' hτ'.le
    refine ⟨fun h => ?_,?_⟩
    · rw [h,norm_zero] at nrm
      exact hτ'.ne nrm
    · change 0 < 9 - (9 - 6 * ‖y‖ + c * (τ - 1)) + c * (‖(twoRimMap m c (y,τ)).2‖ - 1)
      rw [nrm]
      have := norm_pos_iff.mpr hy'
      linarith
  map_target' := by
    rintro ⟨t,x⟩ ⟨hx,hq⟩
    have hx' : x ≠ 0 := hx
    have hq' : 0 < 9 - t + c * (‖x‖ - 1) := hq
    have lam : 0 < (9 - t + c * (‖x‖ - 1)) / 6 := by positivity
    refine ⟨fun h => ?_,norm_pos_iff.mpr hx'⟩
    have nrm : ‖((9 - t + c * (‖x‖ - 1)) / 6) • (‖x‖⁻¹ • x)‖ = (9 - t + c * (‖x‖ - 1)) / 6 := by
      rw [norm_smul,unit_norm hx',mul_one,Real.norm_eq_abs,abs_of_pos lam]
    have zero : ((9 - t + c * (‖x‖ - 1)) / 6) • (‖x‖⁻¹ • x) = 0 := h
    rw [zero,norm_zero] at nrm
    exact lam.ne nrm
  left_inv' := fun z hz => twoRimInv_twoRimMap c hz.1 hz.2
  right_inv' := fun q hq => twoRimMap_twoRimInv c hq.1 hq.2
  open_source := (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_lt continuous_const continuous_snd)
  open_target := (isOpen_ne_fun continuous_snd continuous_const).inter
    (isOpen_lt continuous_const ((continuous_const.sub continuous_fst).add
      (continuous_const.mul (continuous_snd.norm.sub continuous_const))))
  continuousOn_toFun := (contDiffOn_twoRimMap c).continuousOn
  continuousOn_invFun := (contDiffOn_twoRimInv c).continuousOn

theorem twoRimChart_apply (c : ℝ) (z : E × ℝ) : twoRimChart m c z = twoRimMap m c z := rfl

theorem twoRimChart_source (c : ℝ) :
    (twoRimChart m c).source = {z : E × ℝ | z.1 ≠ 0 ∧ 0 < z.2} := rfl

theorem contDiffOn_twoRimChart (c : ℝ) :
    ContDiffOn ℝ ∞ (twoRimChart m c) (twoRimChart m c).source := contDiffOn_twoRimMap c

theorem contDiffOn_twoRimChart_symm (c : ℝ) :
    ContDiffOn ℝ ∞ (twoRimChart m c).symm (twoRimChart m c).target := contDiffOn_twoRimInv c

/-- The fibre of the chart through a base point is a straight line with
velocity `(c, ‖y‖⁻¹ • y)`. -/
theorem hasDerivAt_twoRim_fibre (c : ℝ) (y : E) (τ : ℝ) :
    HasDerivAt (fun s : ℝ => twoRimMap m c (y,s)) (c, ‖y‖⁻¹ • y) τ := by
  have first : HasDerivAt (fun s : ℝ => 9 - 6 * ‖y‖ + c * (s - 1)) c τ := by
    have h := (((hasDerivAt_id τ).sub_const 1).const_mul c).const_add (9 - 6 * ‖y‖)
    simpa using h
  have second : HasDerivAt (fun s : ℝ => s • (‖y‖⁻¹ • y)) (‖y‖⁻¹ • y) τ := by
    have h := (hasDerivAt_id τ).smul_const (‖y‖⁻¹ • y)
    simpa using h
  exact first.prodMk second

/-- The fibre direction of the chart is the tilted field. -/
theorem fderiv_twoRimChart_fibre (c : ℝ) {y : E} (hy : y ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    fderiv ℝ (twoRimChart m c) (y,τ) (0,1) = tiltField c (twoRimChart m c (y,τ)) := by
  have src : ((y,τ) : E × ℝ) ∈ (twoRimChart m c).source := ⟨hy,hτ⟩
  have d : DifferentiableAt ℝ (twoRimChart m c) (y,τ) :=
    ((contDiffOn_twoRimChart c).contDiffAt ((twoRimChart m c).open_source.mem_nhds src)).differentiableAt
      (by simp)
  have chain := (d.hasFDerivAt.comp τ (hasFDerivAt_prodMk_right (𝕜:=ℝ) y τ)).hasDerivAt
  have eq := chain.unique (hasDerivAt_twoRim_fibre (m:=m) c y τ)
  have left : (fderiv ℝ (twoRimChart m c) (y,τ) ∘L ContinuousLinearMap.inr ℝ E ℝ) 1 =
      fderiv ℝ (twoRimChart m c) (y,τ) (0,1) := by simp
  rw [←left,eq]
  have nrm := twoRimMap_snd_norm (m:=m) c hy hτ.le
  change (c, ‖y‖⁻¹ • y) = (c, ‖(twoRimMap m c (y,τ)).2‖⁻¹ • (twoRimMap m c (y,τ)).2)
  rw [nrm]
  change (c, ‖y‖⁻¹ • y) = (c, τ⁻¹ • (τ • (‖y‖⁻¹ • y)))
  rw [smul_smul,inv_mul_cancel₀ hτ.ne',one_smul]

/-- The derivative of a function along a fibre of the chart. -/
theorem hasDerivAt_along_fibre (c : ℝ) {y : E} (hy : y ≠ 0) {τ : ℝ} (hτ : 0 < τ) {φ : P → ℝ}
    (dφ : DifferentiableAt ℝ φ (twoRimChart m c (y,τ))) :
    HasDerivAt (fun s : ℝ => φ (twoRimMap m c (y,s)))
      (fderiv ℝ φ (twoRimChart m c (y,τ)) (fderiv ℝ (twoRimChart m c) (y,τ) (0,1))) τ := by
  have h := dφ.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_twoRim_fibre (m:=m) c y τ)
  rw [fderiv_twoRimChart_fibre c hy hτ]
  have nrm := twoRimMap_snd_norm (m:=m) c hy hτ.le
  have dir : tiltField c (twoRimChart m c (y,τ)) = (c, ‖y‖⁻¹ • y) := by
    change (c, ‖(twoRimMap m c (y,τ)).2‖⁻¹ • (twoRimMap m c (y,τ)).2) = (c, ‖y‖⁻¹ • y)
    rw [nrm]
    change (c, τ⁻¹ • (τ • (‖y‖⁻¹ • y))) = (c, ‖y‖⁻¹ • y)
    rw [smul_smul,inv_mul_cancel₀ hτ.ne',one_smul]
  rw [dir]
  exact h

/-- The base of the box: the two bands of the transverse space. -/
def twoRimBase (m : ℕ) : Set (Ambient m) :=
  {y | abs (‖y‖ - 1) < 1 / 96} ∪ {y | abs (‖y‖ - 2) < 1 / 96}

/-- The compact core of the base. -/
def twoRimCore (m : ℕ) : Set (Ambient m) :=
  {y | abs (‖y‖ - 1) ≤ 1 / 192} ∪ {y | abs (‖y‖ - 2) ≤ 1 / 192}

/-- The closed window around the rims covered by the core of the box. -/
def coreWindow (m : ℕ) : Set (ℝ × Ambient m) :=
  {q | abs (|q.1| - 3) ≤ 1 / 64 ∧ abs (‖q.2‖ - 1) ≤ 3 / 64}

theorem isOpen_twoRimBase : IsOpen (twoRimBase m) :=
  (isOpen_lt (continuous_norm.sub continuous_const).abs continuous_const).union
    (isOpen_lt (continuous_norm.sub continuous_const).abs continuous_const)

theorem isCompact_twoRimCore : IsCompact (twoRimCore m) := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0:E) 3) ?_ ?_
  · exact (isClosed_le (continuous_norm.sub continuous_const).abs continuous_const).union
      (isClosed_le (continuous_norm.sub continuous_const).abs continuous_const)
  · rintro y (h|h)
    · have h' : abs (‖y‖ - 1) ≤ 1 / 192 := h
      exact mem_closedBall_zero_iff.mpr (by linarith [(abs_le.mp h').2])
    · have h' : abs (‖y‖ - 2) ≤ 1 / 192 := h
      exact mem_closedBall_zero_iff.mpr (by linarith [(abs_le.mp h').2])

theorem twoRimCore_subset_base : twoRimCore m ⊆ twoRimBase m := by
  rintro y (h|h)
  · exact Or.inl (lt_of_le_of_lt (show abs (‖y‖ - 1) ≤ 1 / 192 from h) (by norm_num))
  · exact Or.inr (lt_of_le_of_lt (show abs (‖y‖ - 2) ≤ 1 / 192 from h) (by norm_num))

theorem twoRimBase_ne_zero {y : E} (hy : y ∈ twoRimBase m) : y ≠ 0 := by
  rintro rfl
  rcases hy with h|h
  · have h' : abs (‖(0:E)‖ - 1) < 1 / 96 := h
    rw [norm_zero] at h'
    have := (abs_lt.mp h').1
    linarith
  · have h' : abs (‖(0:E)‖ - 2) < 1 / 96 := h
    rw [norm_zero] at h'
    have := (abs_lt.mp h').1
    linarith

/-- The box lies in the chart domain. -/
theorem twoRimBox_subset_source (c : ℝ) :
    twoRimBase m ×ˢ Ioo (3 / 4 : ℝ) (5 / 4) ⊆ (twoRimChart m c).source := by
  rintro ⟨y,τ⟩ ⟨hy,hτ⟩
  exact ⟨twoRimBase_ne_zero hy,by linarith [hτ.1]⟩

/-- Over each band the height has a fixed sign and stays near the center
height. -/
theorem twoRim_height (c : ℝ) {y : E} (hy : y ∈ twoRimBase m) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ τ : ℝ,
      abs (e * (twoRimMap m c (y,τ)).1 - 3) ≤ 1 / 16 + |c| * |τ - 1| := by
  rcases hy with h|h
  · have h' : abs (‖y‖ - 1) < 1 / 96 := h
    refine ⟨1,Or.inl rfl,fun τ => ?_⟩
    rw [twoRimMap_fst]
    have form : 1 * (9 - 6 * ‖y‖ + c * (τ - 1)) - 3 = -6 * (‖y‖ - 1) + c * (τ - 1) := by ring
    rw [form]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 6)]
    linarith
  · have h' : abs (‖y‖ - 2) < 1 / 96 := h
    refine ⟨-1,Or.inr rfl,fun τ => ?_⟩
    rw [twoRimMap_fst]
    have form : -1 * (9 - 6 * ‖y‖ + c * (τ - 1)) - 3 = 6 * (‖y‖ - 2) + -(c * (τ - 1)) := by ring
    rw [form]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 6)]
    linarith

private theorem unsigned {e t : ℝ} (he : e = 1 ∨ e = -1) : abs (|t| - 3) ≤ abs (e * t - 3) := by
  have same : |t| = |e * t| := by
    rcases he with rfl|rfl
    · rw [one_mul]
    · rw [neg_one_mul,abs_neg]
  have three : (3:ℝ) = |(3:ℝ)| := (abs_of_pos (by norm_num)).symm
  rw [same]
  nth_rewrite 1 [three]
  exact abs_abs_sub_abs_le_abs_sub _ _

/-- The height of a box point is within `1/16 + |c| |τ - 1|` of a center
height. -/
theorem twoRim_height_abs (c : ℝ) {y : E} (hy : y ∈ twoRimBase m) (τ : ℝ) :
    abs (|(twoRimMap m c (y,τ)).1| - 3) ≤ 1 / 16 + |c| * |τ - 1| := by
  obtain ⟨e,he,bound⟩ := twoRim_height c hy
  exact (unsigned he).trans (bound τ)

/-- The box stays near the center heights. -/
theorem twoRimBox_wide {c : ℝ} (hc : |c| ≤ 1 / 4) {y : E} (hy : y ∈ twoRimBase m) {τ : ℝ}
    (hτ : τ ∈ Ioo (3 / 4 : ℝ) (5 / 4)) : abs (|(twoRimChart m c (y,τ)).1| - 3) ≤ 1 / 8 := by
  have radial : |τ - 1| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hτ.1],by linarith [hτ.2]⟩
  have prod : |c| * |τ - 1| ≤ 1 / 4 * (1 / 4) := mul_le_mul hc radial (abs_nonneg _) (by norm_num)
  have h := twoRim_height_abs (m:=m) c hy τ
  change abs (|(twoRimMap m c (y,τ)).1| - 3) ≤ 1 / 8
  linarith

/-- The image of the box lies in the open window of radius one quarter
around the rims. -/
theorem twoRimBox_image_subset {c : ℝ} (hc : |c| ≤ 1 / 4) :
    twoRimChart m c '' (twoRimBase m ×ˢ Ioo (3 / 4 : ℝ) (5 / 4)) ⊆ rimWindow m (1 / 4) := by
  rintro _ ⟨⟨y,τ⟩,⟨hy,hτ⟩,rfl⟩
  have hy' : y ∈ twoRimBase m := hy
  have hτ' : τ ∈ Ioo (3 / 4 : ℝ) (5 / 4) := hτ
  refine ⟨lt_of_le_of_lt (twoRimBox_wide hc hy' hτ') (by norm_num),?_⟩
  change abs (‖(twoRimMap m c (y,τ)).2‖ - 1) < 1 / 4
  rw [twoRimMap_snd_norm c (twoRimBase_ne_zero hy') (by linarith [hτ'.1])]
  exact abs_lt.mpr ⟨by linarith [hτ'.1],by linarith [hτ'.2]⟩

/-- The fibre direction is outward for the wall function on the box. -/
theorem twoRimBox_wall_outward {c : ℝ} (hc : |c| ≤ 1 / 4) {y : E} (hy : y ∈ twoRimBase m)
    {τ : ℝ} (hτ : τ ∈ Ioo (3 / 4 : ℝ) (5 / 4)) :
    0 < fderiv ℝ wallFun (twoRimChart m c (y,τ)) (fderiv ℝ (twoRimChart m c) (y,τ) (0,1)) := by
  have y0 := twoRimBase_ne_zero hy
  have τ0 : 0 < τ := by linarith [hτ.1]
  have along := hasDerivAt_along_fibre (m:=m) c y0 τ0
    ((contDiff_wallFun (m:=m)).contDiffAt.differentiableAt (by simp))
  set T : ℝ := 9 - 6 * ‖y‖ + c * (τ - 1) with hT
  have dT : HasDerivAt (fun s : ℝ => 9 - 6 * ‖y‖ + c * (s - 1)) c τ := by
    have h := (((hasDerivAt_id τ).sub_const 1).const_mul c).const_add (9 - 6 * ‖y‖)
    simpa using h
  have d2 := ((dT.div_const 3).pow 2).const_sub 2
  have d3 := ((hasDerivAt_id τ).pow 2).sub (d2.pow 2)
  have explicit : HasDerivAt (fun s : ℝ => wallFun (twoRimMap m c (y,s)))
      (2 * τ + 4 / 9 * (c * T * (2 - (T / 3) ^ 2))) τ := by
    have fn : (fun s : ℝ => wallFun (twoRimMap m c (y,s))) =
        fun s : ℝ => s ^ 2 - (2 - ((9 - 6 * ‖y‖ + c * (s - 1)) / 3) ^ 2) ^ 2 := by
      funext s
      change ‖s • (‖y‖⁻¹ • y)‖ ^ 2 - (2 - ((9 - 6 * ‖y‖ + c * (s - 1)) / 3) ^ 2) ^ 2 = _
      rw [radius_norm y0,sq_abs]
    rw [fn]
    convert d3 using 1
    · funext s
      simp only [Pi.sub_apply,Pi.pow_apply,id_eq]
    · rw [hT]
      simp only [Pi.pow_apply,id_eq,Nat.reduceSub,pow_one,Nat.cast_ofNat]
      ring
  rw [along.unique explicit]
  have wide := twoRimBox_wide (m:=m) hc hy hτ
  have tw : (twoRimChart m c (y,τ)).1 = T := rfl
  rw [tw] at wide
  obtain ⟨alo,ahi⟩ := abs_le.mp wide
  have a0 : 0 ≤ |T| := abs_nonneg T
  have sq : T ^ 2 = |T| ^ 2 := (sq_abs T).symm
  have ct : |c * T| ≤ 1 / 4 * (25 / 8) := by
    rw [abs_mul]
    exact mul_le_mul hc (by linarith) a0 (by norm_num)
  have w : |2 - (T / 3) ^ 2| ≤ 11 / 10 := by
    rw [div_pow,sq]
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have prod : |c * T * (2 - (T / 3) ^ 2)| ≤ 1 / 4 * (25 / 8) * (11 / 10) := by
    rw [abs_mul]
    exact mul_le_mul ct w (abs_nonneg _) (by norm_num)
  have := (abs_le.mp prod).1
  linarith [hτ.1]

/-- The fibre direction is outward for the cap function on the box. -/
theorem twoRimBox_cap_outward {c : ℝ} (hc : |c| ≤ 1 / 4) {y : E} (hy : y ∈ twoRimBase m)
    {τ : ℝ} (hτ : τ ∈ Ioo (3 / 4 : ℝ) (5 / 4)) :
    0 < fderiv ℝ capFun (twoRimChart m c (y,τ)) (fderiv ℝ (twoRimChart m c) (y,τ) (0,1)) := by
  have y0 := twoRimBase_ne_zero hy
  have τ0 : 0 < τ := by linarith [hτ.1]
  obtain ⟨e,he,bound⟩ := twoRim_height (m:=m) c hy
  have radial : |τ - 1| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hτ.1],by linarith [hτ.2]⟩
  have small : |c| * |τ - 1| ≤ 1 / 4 * (1 / 4) := mul_le_mul hc radial (abs_nonneg _) (by norm_num)
  set T : ℝ := 9 - 6 * ‖y‖ + c * (τ - 1) with hT
  have near : abs (e * T - 3) ≤ 1 / 8 := (bound τ).trans (by linarith)
  have pos : 0 < e * T := by linarith [(abs_le.mp near).1]
  have height : (twoRimChart m c (y,τ)).1 ≠ 0 := by
    intro h
    have zero : T = 0 := h
    rw [zero,mul_zero] at pos
    exact lt_irrefl _ pos
  have along := hasDerivAt_along_fibre (m:=m) c y0 τ0
    ((contDiffAt_capFun (m:=m) height).differentiableAt (by simp))
  have dT : HasDerivAt (fun s : ℝ => 9 - 6 * ‖y‖ + c * (s - 1)) c τ := by
    have h := (((hasDerivAt_id τ).sub_const 1).const_mul c).const_add (9 - 6 * ‖y‖)
    simpa using h
  have d2 := ((((dT.const_mul e).sub_const 3).pow 2).add ((hasDerivAt_id τ).pow 2)).sub_const 1
  have model : HasDerivAt
      (fun s : ℝ => (e * (9 - 6 * ‖y‖ + c * (s - 1)) - 3) ^ 2 + s ^ 2 - 1)
      (2 * τ + 2 * ((e * T - 3) * (e * c))) τ := by
    convert d2 using 1
    · funext s
      simp only [Pi.add_apply,Pi.pow_apply,id_eq]
    · rw [hT]
      simp only [id_eq,Nat.reduceSub,pow_one,Nat.cast_ofNat]
      ring
  have positive : ∀ᶠ s in 𝓝 τ, 0 < e * (9 - 6 * ‖y‖ + c * (s - 1)) :=
    (dT.continuousAt.const_mul e).eventually (lt_mem_nhds pos)
  have explicit : HasDerivAt (fun s : ℝ => capFun (twoRimMap m c (y,s)))
      (2 * τ + 2 * ((e * T - 3) * (e * c))) τ := by
    refine model.congr_of_eventuallyEq ?_
    filter_upwards [positive] with s hs
    change (|9 - 6 * ‖y‖ + c * (s - 1)| - 3) ^ 2 + ‖s • (‖y‖⁻¹ • y)‖ ^ 2 - 1 = _
    have same : |9 - 6 * ‖y‖ + c * (s - 1)| = e * (9 - 6 * ‖y‖ + c * (s - 1)) := by
      rcases he with rfl|rfl
      · rw [one_mul] at hs ⊢
        exact abs_of_pos hs
      · rw [neg_one_mul] at hs ⊢
        exact abs_of_neg (by linarith)
    rw [same,radius_norm y0,sq_abs]
  rw [along.unique explicit]
  have ec : |e * c| ≤ 1 / 4 := by
    rcases he with rfl|rfl
    · rwa [one_mul]
    · rwa [neg_one_mul,abs_neg]
  have prod : |(e * T - 3) * (e * c)| ≤ 1 / 8 * (1 / 4) := by
    rw [abs_mul]
    exact mul_le_mul near ec (abs_nonneg _) (by norm_num)
  have := (abs_le.mp prod).1
  linarith [hτ.1]

/-- A point at transverse radius `7/8` near a center height lies in the
capped handle. -/
theorem handleBody_of_inner {t : ℝ} {x : E} (near : abs (|t| - 3) ≤ 3 / 32) (hx : ‖x‖ = 7 / 8) :
    (t,x) ∈ handleBody m := by
  obtain ⟨lo,hi⟩ := abs_le.mp near
  by_cases h3 : |t| ≤ 3
  · rw [handleBody_iff_wall x h3]
    change ‖x‖ ^ 2 - (2 - (t / 3) ^ 2) ^ 2 ≤ 0
    have sq : (t / 3) ^ 2 = |t| ^ 2 / 9 := by rw [div_pow,sq_abs]; norm_num
    rw [hx,sq]
    have one : 1 ≤ 2 - |t| ^ 2 / 9 := by nlinarith [abs_nonneg t]
    nlinarith
  · rw [handleBody_iff_cap x (not_le.mp h3)]
    change (|t| - 3) ^ 2 + ‖x‖ ^ 2 - 1 ≤ 0
    rw [hx]
    nlinarith

/-- A point at transverse radius `9/8` near a center height lies off the
capped handle. -/
theorem not_handleBody_of_outer {t : ℝ} {x : E} (near : abs (|t| - 3) ≤ 3 / 32)
    (hx : ‖x‖ = 9 / 8) : (t,x) ∉ handleBody m := by
  obtain ⟨lo,hi⟩ := abs_le.mp near
  by_cases h3 : |t| ≤ 3
  · rw [handleBody_iff_wall x h3]
    change ¬ ‖x‖ ^ 2 - (2 - (t / 3) ^ 2) ^ 2 ≤ 0
    have sq : (t / 3) ^ 2 = |t| ^ 2 / 9 := by rw [div_pow,sq_abs]; norm_num
    rw [hx,sq]
    have one : 1 ≤ 2 - |t| ^ 2 / 9 := by nlinarith [abs_nonneg t]
    have top : 2 - |t| ^ 2 / 9 ≤ 17 / 16 := by nlinarith
    nlinarith
  · rw [handleBody_iff_cap x (not_le.mp h3)]
    change ¬ (|t| - 3) ^ 2 + ‖x‖ ^ 2 - 1 ≤ 0
    rw [hx]
    nlinarith [sq_nonneg (|t| - 3)]

/-- Every fibre of the box has a point of the capped handle off the core
window. -/
theorem twoRimBox_inside {c : ℝ} (hc : |c| ≤ 1 / 4) {y : E} (hy : y ∈ twoRimBase m) :
    ∃ τ ∈ Ioo (3 / 4 : ℝ) (5 / 4), twoRimChart m c (y,τ) ∈ handleBody m ∧
      twoRimChart m c (y,τ) ∉ coreWindow m := by
  have nrm := twoRimMap_snd_norm (m:=m) c (twoRimBase_ne_zero hy) (by norm_num : (0:ℝ) ≤ 7 / 8)
  have prod : |c| * |(7 / 8 : ℝ) - 1| ≤ 1 / 4 * (1 / 8) :=
    mul_le_mul hc (by rw [abs_le]; constructor <;> norm_num) (abs_nonneg _) (by norm_num)
  have near := (twoRim_height_abs (m:=m) c hy (7 / 8)).trans
    (by linarith : 1 / 16 + |c| * |(7 / 8 : ℝ) - 1| ≤ 3 / 32)
  refine ⟨7 / 8,⟨by norm_num,by norm_num⟩,handleBody_of_inner near nrm,fun h => ?_⟩
  have radius : abs (‖(twoRimMap m c (y,7 / 8)).2‖ - 1) ≤ 3 / 64 := h.2
  rw [nrm] at radius
  have := (abs_le.mp radius).1
  norm_num at this

/-- Every fibre of the box has a point off the capped handle and off the
core window. -/
theorem twoRimBox_outside {c : ℝ} (hc : |c| ≤ 1 / 4) {y : E} (hy : y ∈ twoRimBase m) :
    ∃ τ ∈ Ioo (3 / 4 : ℝ) (5 / 4), twoRimChart m c (y,τ) ∉ handleBody m ∧
      twoRimChart m c (y,τ) ∉ coreWindow m := by
  have nrm := twoRimMap_snd_norm (m:=m) c (twoRimBase_ne_zero hy) (by norm_num : (0:ℝ) ≤ 9 / 8)
  have prod : |c| * |(9 / 8 : ℝ) - 1| ≤ 1 / 4 * (1 / 8) :=
    mul_le_mul hc (by rw [abs_le]; constructor <;> norm_num) (abs_nonneg _) (by norm_num)
  have near := (twoRim_height_abs (m:=m) c hy (9 / 8)).trans
    (by linarith : 1 / 16 + |c| * |(9 / 8 : ℝ) - 1| ≤ 3 / 32)
  refine ⟨9 / 8,⟨by norm_num,by norm_num⟩,not_handleBody_of_outer near nrm,fun h => ?_⟩
  have radius : abs (‖(twoRimMap m c (y,9 / 8)).2‖ - 1) ≤ 3 / 64 := h.2
  rw [nrm] at radius
  have := (abs_le.mp radius).2
  norm_num at this

/-- The image of the compact core of the box contains the core window. -/
theorem coreWindow_subset_image {c : ℝ} (hc : |c| ≤ 1 / 4) :
    coreWindow m ⊆ twoRimChart m c '' (twoRimCore m ×ˢ Icc (61 / 64 : ℝ) (67 / 64)) := by
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  have ht' : abs (|t| - 3) ≤ 1 / 64 := ht
  have hx' : abs (‖x‖ - 1) ≤ 3 / 64 := hx
  obtain ⟨xlo,xhi⟩ := abs_le.mp hx'
  obtain ⟨tlo,thi⟩ := abs_le.mp ht'
  have x0 : x ≠ 0 := by
    rintro rfl
    rw [norm_zero] at xlo
    norm_num at xlo
  have cr : |c * (‖x‖ - 1)| ≤ 1 / 4 * (3 / 64) := by
    rw [abs_mul]
    exact mul_le_mul hc hx' (abs_nonneg _) (by norm_num)
  obtain ⟨clo,chi⟩ := abs_le.mp cr
  have tle : t ≤ |t| := le_abs_self t
  have tge : -|t| ≤ t := neg_abs_le t
  have target : 0 < 9 - t + c * (‖x‖ - 1) := by linarith
  have lam : 0 < (9 - t + c * (‖x‖ - 1)) / 6 := by positivity
  have nrm : ‖((9 - t + c * (‖x‖ - 1)) / 6) • (‖x‖⁻¹ • x)‖ = (9 - t + c * (‖x‖ - 1)) / 6 := by
    rw [norm_smul,unit_norm x0,mul_one,Real.norm_eq_abs,abs_of_pos lam]
  refine ⟨twoRimInv m c (t,x),⟨?_,?_⟩,twoRimMap_twoRimInv c x0 target⟩
  · change ((9 - t + c * (‖x‖ - 1)) / 6) • (‖x‖⁻¹ • x) ∈ twoRimCore m
    by_cases sign : 0 ≤ t
    · left
      rw [abs_of_nonneg sign] at tlo thi
      change abs (‖((9 - t + c * (‖x‖ - 1)) / 6) • (‖x‖⁻¹ • x)‖ - 1) ≤ 1 / 192
      rw [nrm]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · right
      rw [abs_of_neg (not_le.mp sign)] at tlo thi
      change abs (‖((9 - t + c * (‖x‖ - 1)) / 6) • (‖x‖⁻¹ • x)‖ - 2) ≤ 1 / 192
      rw [nrm]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  · change ‖x‖ ∈ Icc (61 / 64 : ℝ) (67 / 64)
    exact ⟨by linarith,by linarith⟩

/-- Both rim spheres lie in the core window, hence in the image of the
core of the one box. -/
theorem attachingRims_subset_coreWindow : attachingRims m ⊆ coreWindow m := by
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  have norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have height : |t| = 3 := by
    rcases ht with h|h
    · have h' : t = -3 := h
      rw [h']; norm_num
    · have h' : t = 3 := h
      rw [h']; norm_num
  refine ⟨?_,?_⟩
  · change abs (|t| - 3) ≤ 1 / 64
    rw [height]; norm_num
  · change abs (‖x‖ - 1) ≤ 3 / 64
    rw [norm]; norm_num

theorem attachingRims_subset_twoRimBox {c : ℝ} (hc : |c| ≤ 1 / 4) :
    attachingRims m ⊆ twoRimChart m c '' (twoRimCore m ×ˢ Icc (61 / 64 : ℝ) (67 / 64)) :=
  attachingRims_subset_coreWindow.trans (coreWindow_subset_image hc)

/-- The seam zone at scale `1/64` lies in the core window. -/
theorem seamZone_subset_coreWindow : seamZone m (1 / 64) ⊆ coreWindow m := by
  rintro ⟨t,x⟩ ⟨near,radius⟩
  have near' : abs (|t| - 3) < 1 / 64 := near
  have radius' : abs (‖x‖ ^ 2 - 1) ≤ 3 * (1 / 64) := radius
  refine ⟨near'.le,?_⟩
  have factor : abs (‖x‖ ^ 2 - 1) = abs (‖x‖ - 1) * (‖x‖ + 1) := by
    rw [show ‖x‖ ^ 2 - 1 = (‖x‖ - 1) * (‖x‖ + 1) by ring,abs_mul,
      abs_of_pos (by linarith [norm_nonneg x] : 0 < ‖x‖ + 1)]
  have step : abs (‖x‖ - 1) ≤ abs (‖x‖ - 1) * (‖x‖ + 1) :=
    le_mul_of_one_le_right (abs_nonneg _) (by linarith [norm_nonneg x])
  change abs (‖x‖ - 1) ≤ 3 / 64
  linarith

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.twoRimChart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.fderiv_twoRimChart_fibre,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.twoRimBox_wall_outward,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.twoRimBox_cap_outward,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.twoRimBox_inside,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.twoRimBox_outside,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.coreWindow_subset_image,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.attachingRims_subset_twoRimBox] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.twoRimBox_cap_outward
