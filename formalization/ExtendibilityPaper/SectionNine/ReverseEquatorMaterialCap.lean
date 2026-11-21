import ExtendibilityPaper.SectionNine.ReverseArmSourceCutHole
import ExtendibilityPaper.Geometry.TameGrowthHorizontalCoordinates

/-! # The collar of a cap of the unit sphere along the rays from the opposite pole

For a unit vector `n` of the ambient space and a radius `r > 0` the cap
collar is the chart

`(t,x) ↦ κ (r x, 1 - t)`

of the product of the line with the horizontal Euclidean space, where `κ`
is the chart of the rays from the pole `-n` in the orthogonal frame of `n`
and the horizontal space is identified with the hyperplane normal to `n`.
The slice `t = 0` over the closed unit disk is the cap of the unit sphere
of stereographic radius at most `r`, positive `t` below one enters the
open unit ball and negative `t` leaves the closed ball. The height of the
rim of the cap is `2 / (1 + r²) - 1`.

Every point of the closed unit ball of height greater than `-ε` is a point
`κ (y,τ)` with `‖y‖² < (1+ε)/(1-ε)` and `τ ≤ 1`. So for
`r² = (1+ε)/(1-ε)` the part of the closed unit ball of height greater than
`-ε` and of fibre parameter greater than `1 - δ` lies in the image of
`[0,δ) × closedBall 0 1` under the cap collar.

For a hole which is the exterior of a round core near the cap of depth
`ε`, the image of the cap under the round coordinates of the core lies on
the frontier of the hole. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseEquatorMaterial
open ExtendibilityPaper.Geometry
open ExtendibilityPaper.SectionNine.ReverseArmSourceCut

section Collar
variable {m : ℕ} (n : Ambient (m+1)) (hn : ‖n‖ = 1) (r : ℝ) (hr : 0 < r)

/-- The horizontal Euclidean space as the hyperplane normal to `n`. -/
def horizontal : Ambient m ≃ₗᵢ[ℝ] normalHyperplane n := (normalHyperplaneCoordinates n hn).symm

/-- The affine change from the collar parameters to the parameters of the
rays: the horizontal coordinate is scaled by `r` and the collar depth `t`
is the fibre parameter `1 - t`. -/
def capShear : (ℝ × Ambient m) ≃ₜ (normalHyperplane n × ℝ) where
  toFun p := (r • horizontal n hn p.2,1 - p.1)
  invFun q := (1 - q.2,r⁻¹ • (horizontal n hn).symm q.1)
  left_inv p := by
    apply Prod.ext
    · change 1 - (1 - p.1) = p.1
      ring
    · change r⁻¹ • (horizontal n hn).symm (r • horizontal n hn p.2) = p.2
      rw [map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ hr.ne',
        one_smul]
  right_inv q := by
    apply Prod.ext
    · change r • horizontal n hn (r⁻¹ • (horizontal n hn).symm q.1) = q.1
      rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hr.ne',
        one_smul]
    · change 1 - (1 - q.2) = q.2
      ring
  continuous_toFun :=
    (((horizontal n hn).continuous.comp continuous_snd).const_smul r).prodMk
      (continuous_const.sub continuous_fst)
  continuous_invFun :=
    (continuous_const.sub continuous_snd).prodMk
      (((horizontal n hn).symm.continuous.comp continuous_fst).const_smul r⁻¹)

theorem contDiff_capShear : ContDiff ℝ ∞ (capShear n hn r hr) :=
  (((horizontal n hn).contDiff.comp contDiff_snd).const_smul r).prodMk
    (contDiff_const.sub contDiff_fst)

theorem contDiff_capShear_symm : ContDiff ℝ ∞ (capShear n hn r hr).symm :=
  (contDiff_const.sub contDiff_snd).prodMk
    (((horizontal n hn).symm.contDiff.comp contDiff_fst).const_smul r⁻¹)

/-- The collar of the cap of the unit sphere about `n` of stereographic
radius `r`, along the rays from the pole `-n`. -/
def capCollar : OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)) :=
  (capShear n hn r hr).toOpenPartialHomeomorph.trans
    (polarChart.trans (normalFrame n hn).toHomeomorph.toOpenPartialHomeomorph)

theorem capCollar_apply (p : ℝ × Ambient m) :
    capCollar n hn r hr p = normalFrame n hn (polarMap (r • horizontal n hn p.2,1 - p.1)) := rfl

theorem capCollar_symm_apply (z : Ambient (m+1)) :
    (capCollar n hn r hr).symm z =
      (capShear n hn r hr).symm (polarInverse ((normalFrame n hn).symm z)) := rfl

theorem mem_capCollar_source (p : ℝ × Ambient m) : p ∈ (capCollar n hn r hr).source ↔ p.1 < 1 := by
  change p ∈ (capShear n hn r hr).toOpenPartialHomeomorph.source ∩
    (capShear n hn r hr).toOpenPartialHomeomorph ⁻¹'
      (polarChart.trans (normalFrame n hn).toHomeomorph.toOpenPartialHomeomorph).source ↔ _
  rw [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ, polarChart_source]
  constructor
  · rintro ⟨_,_,hp⟩
    have : (0 : ℝ) < 1 - p.1 := hp
    linarith
  · intro hp
    exact ⟨mem_univ _,mem_univ _,show (0 : ℝ) < 1 - p.1 by linarith⟩

theorem capCollar_cover : {0} ×ˢ closedBall (0 : Ambient m) 1 ⊆ (capCollar n hn r hr).source := by
  rintro ⟨t,x⟩ ⟨ht,_⟩
  have h0 : t = 0 := ht
  rw [mem_capCollar_source, h0]
  exact zero_lt_one

theorem mem_capCollar_target (z : Ambient (m+1)) :
    z ∈ (capCollar n hn r hr).target → -1 < ⟪n,z⟫_ℝ := by
  intro hz
  have h1 : z ∈ (polarChart.trans (normalFrame n hn).toHomeomorph.toOpenPartialHomeomorph).target :=
    hz.1
  have h2 : (normalFrame n hn).symm z ∈ (polarChart (Y := normalHyperplane n)).target := h1.2
  rw [polarChart_target] at h2
  have h3 : (-1 : ℝ) < ((normalFrame n hn).symm z).2 := h2.2
  rwa [normalFrame_symm_snd] at h3

set_option synthInstance.maxHeartbeats 400000 in
theorem contDiffOn_capCollar :
    ContDiffOn ℝ ∞ (capCollar n hn r hr) (capCollar n hn r hr).source := by
  have smooth : ContDiff ℝ ∞ fun p : ℝ × Ambient m =>
      normalFrame n hn (polarMap (capShear n hn r hr p)) :=
    (normalFrame n hn).contDiff.comp (contDiff_polarMap.comp (contDiff_capShear n hn r hr))
  exact smooth.contDiffOn

set_option synthInstance.maxHeartbeats 400000 in
theorem contDiffOn_capCollar_symm :
    ContDiffOn ℝ ∞ (capCollar n hn r hr).symm (capCollar n hn r hr).target := by
  have inner : ContDiffOn ℝ ∞ (fun z : Ambient (m+1) => polarInverse ((normalFrame n hn).symm z))
      (capCollar n hn r hr).target := by
    apply contDiffOn_polarInverse.comp (normalFrame n hn).symm.contDiff.contDiffOn
    intro z hz
    refine ⟨mem_univ _,?_⟩
    change (-1 : ℝ) < ((normalFrame n hn).symm z).2
    rw [normalFrame_symm_snd]
    exact mem_capCollar_target n hn r hr z hz
  exact (contDiff_capShear_symm n hn r hr).comp_contDiffOn inner

/-- The squared norm of a point of the collar. -/
theorem capCollar_norm_sq (p : ℝ × Ambient m) :
    ‖capCollar n hn r hr p‖ ^ 2 =
      1 + 2 * polarScale ((r • horizontal n hn p.2,1 - p.1) : normalHyperplane n × ℝ) * (-p.1) := by
  rw [capCollar_apply, normalFrame_norm_sq, polarMap_norm_sq]
  ring

/-- The slice `t = 0` lies on the unit sphere. -/
theorem capCollar_face (x : Ambient m) : ‖capCollar n hn r hr (0,x)‖ = 1 := by
  have h := capCollar_norm_sq n hn r hr (0,x)
  rw [neg_zero, mul_zero, add_zero] at h
  have nn := norm_nonneg (capCollar n hn r hr (0,x))
  nlinarith

/-- Positive collar depths below one lie in the open unit ball. -/
theorem capCollar_inside {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (x : Ambient m) :
    ‖capCollar n hn r hr (t,x)‖ < 1 := by
  have h := capCollar_norm_sq n hn r hr (t,x)
  have σpos : 0 < polarScale ((r • horizontal n hn x,1 - t) : normalHyperplane n × ℝ) :=
    polarScale_pos (show (0 : ℝ) < 1 - t by linarith)
  have nn := norm_nonneg (capCollar n hn r hr (t,x))
  have lt : ‖capCollar n hn r hr (t,x)‖ ^ 2 < 1 := by
    rw [h]
    change 1 + 2 * polarScale ((r • horizontal n hn x,1 - t) : normalHyperplane n × ℝ) * (-t) < 1
    nlinarith
  nlinarith

/-- The height of a point of the collar. -/
theorem capCollar_height (p : ℝ × Ambient m) :
    ⟪n,capCollar n hn r hr p⟫_ℝ =
      polarScale ((r • horizontal n hn p.2,1 - p.1) : normalHyperplane n × ℝ) - 1 := by
  rw [← normalFrame_symm_snd n hn, capCollar_apply, ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- The cap is the part of the unit sphere of height at least
`2 / (1 + r²) - 1`. -/
theorem capCollar_face_height {x : Ambient m} (hx : x ∈ closedBall (0 : Ambient m) 1) :
    2 / (1 + r ^ 2) - 1 ≤ ⟪n,capCollar n hn r hr (0,x)⟫_ℝ := by
  rw [capCollar_height]
  change 2 / (1 + r ^ 2) - 1 ≤ 2 * (1 - 0) / (1 + ‖r • horizontal n hn x‖ ^ 2) - 1
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have norm : ‖r • horizontal n hn x‖ ^ 2 ≤ r ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, LinearIsometryEquiv.norm_map, mul_pow]
    have : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    nlinarith [sq_nonneg r]
  have d1 : 0 < 1 + ‖r • horizontal n hn x‖ ^ 2 := by positivity
  have le : 2 / (1 + r ^ 2) ≤ 2 * (1 - 0) / (1 + ‖r • horizontal n hn x‖ ^ 2) := by
    rw [sub_zero, mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) d1 (by linarith)
  linarith

/-- The part of the closed unit ball of height greater than `-ε` and of
fibre parameter greater than `1 - δ` lies in the image of
`[0,δ) × closedBall 0 1` under the cap collar of squared stereographic
radius `(1+ε)/(1-ε)`. -/
theorem exists_capCollar_eq {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hr2 : r ^ 2 = (1 + ε) / (1 - ε))
    {z : Ambient (m+1)} (hz : ‖z‖ ≤ 1) (high : -ε < ⟪n,z⟫_ℝ)
    (thin : 1 - δ < (polarInverse ((normalFrame n hn).symm z)).2) :
    ∃ p : ℝ × Ambient m, 0 ≤ p.1 ∧ p.1 < δ ∧ p.2 ∈ closedBall (0 : Ambient m) 1 ∧
      capCollar n hn r hr p = z := by
  set q : normalHyperplane n × ℝ := (normalFrame n hn).symm z with hq
  have q2 : q.2 = ⟪n,z⟫_ℝ := normalFrame_symm_snd n hn z
  have hs : -1 < q.2 := by
    rw [q2]
    linarith
  have hs0 : 0 < 1 + q.2 := by linarith
  have body : ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 1 := by
    rw [hq, normalFrame_symm_norm_sq]
    nlinarith [norm_nonneg z]
  have τle : (polarInverse q).2 ≤ 1 := by
    have := (mem_unitBody_iff hs).mp body
    linarith
  refine ⟨(capShear n hn r hr).symm (polarInverse q),?_,?_,?_,?_⟩
  · change 0 ≤ 1 - (polarInverse q).2
    linarith
  · change 1 - (polarInverse q).2 < δ
    linarith
  · rw [mem_closedBall_zero_iff]
    change ‖r⁻¹ • (horizontal n hn).symm ((1 + q.2)⁻¹ • q.1)‖ ≤ 1
    rw [norm_smul, LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), abs_of_pos (inv_pos.mpr hs0)]
    have d0 : 0 < 1 - ε := by linarith
    have ratio : ‖q.1‖ ^ 2 ≤ r ^ 2 * (1 + q.2) ^ 2 := by
      rw [hr2, div_mul_eq_mul_div, le_div_iff₀ d0]
      have hq2 : -ε < q.2 := by rw [q2]; exact high
      nlinarith [sq_nonneg ‖q.1‖]
    have le : ‖q.1‖ ≤ r * (1 + q.2) := by
      have rpos : 0 ≤ r * (1 + q.2) := by positivity
      nlinarith [norm_nonneg q.1]
    rw [inv_mul_le_iff₀ hr, mul_one, inv_mul_le_iff₀ hs0]
    linarith
  · rw [capCollar_apply]
    have back : ((r • horizontal n hn ((capShear n hn r hr).symm (polarInverse q)).2,
        1 - ((capShear n hn r hr).symm (polarInverse q)).1) : normalHyperplane n × ℝ) =
        polarInverse q := (capShear n hn r hr).apply_symm_apply (polarInverse q)
    rw [back, polarMap_polarInverse hs, hq, ContinuousLinearEquiv.apply_symm_apply]

end Collar

section Frontier
variable {d : ℕ} [NeZero d] {G : SmoothDiskEmbedding d}
  {Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞} {n : Ambient d} {ε : ℝ}

set_option synthInstance.maxHeartbeats 400000 in
/-- The cap of the core lies on the frontier of a hole which near the cap
is the exterior of the core. -/
theorem CapExterior.mem_frontier (X : CapExterior G Θ n ε) {u : Ambient d} (hu : ‖u‖ = 1)
    (high : -ε ≤ ⟪n,u⟫_ℝ) : Θ u ∈ frontier G.image := by
  obtain ⟨U,openU,cap,ext⟩ := X.exterior
  have hU : Θ u ∈ U := cap u hu high
  have inG : Θ u ∈ G.image := by
    have lim : Tendsto (fun t : ℝ => Θ (t • u)) (𝓝[>] (1 : ℝ)) (𝓝 (Θ u)) := by
      have h : Tendsto (fun t : ℝ => Θ (t • u)) (𝓝 (1 : ℝ)) (𝓝 (Θ ((1 : ℝ) • u))) :=
        (Θ.continuous.comp (continuous_id.smul continuous_const)).tendsto 1
      rw [one_smul] at h
      exact h.mono_left nhdsWithin_le_nhds
    have ev : ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ), Θ (t • u) ∈ G.image := by
      filter_upwards [lim.eventually (openU.mem_nhds hU), self_mem_nhdsWithin] with t ht t1
      have t1' : (1 : ℝ) < t := t1
      apply ext
      refine ⟨ht,?_⟩
      rintro ⟨b,hb,eq⟩
      rw [Θ.injective eq] at hb
      have : ‖t • u‖ ≤ 1 := mem_closedBall_zero_iff.mp hb
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hu, mul_one] at this
      linarith
    exact G.isClosed_image.mem_of_tendsto lim ev
  refine ⟨subset_closure inG,fun hint => ?_⟩
  have inClosure : Θ u ∈ closure (Θ '' ball (0 : Ambient d) 1) := by
    apply image_closure_subset_closure_image Θ.continuous
    refine ⟨u,?_,rfl⟩
    rw [closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.mpr hu.le
  obtain ⟨z,hz,zb⟩ := mem_closure_iff.mp inClosure _ isOpen_interior hint
  exact disjoint_left.mp X.disjoint (interior_subset hz) zb

end Frontier

end ExtendibilityPaper.SectionNine.ReverseEquatorMaterial

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.capCollar,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.contDiffOn_capCollar,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.contDiffOn_capCollar_symm,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.capCollar_face,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.capCollar_inside,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.capCollar_face_height,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.exists_capCollar_eq,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.CapExterior.mem_frontier] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.exists_capCollar_eq
