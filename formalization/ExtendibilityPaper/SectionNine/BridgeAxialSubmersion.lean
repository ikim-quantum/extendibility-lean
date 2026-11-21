import ExtendibilityPaper.SectionNine.MergingCompactLevelFamily

/-! # Disk recognition from an axial submersion

The ambient space is `ℝ × E`, with axial coordinate `t` and transverse
coordinate `y`. A compact body is the sublevel of a smooth function `Φ`
with no critical point on its zero level. On an axial slab `[m - w, b]`
the axial projection has no critical point on the boundary: the transverse
derivative of `Φ` is nonzero on the zero level. Nothing is assumed about
its direction, so the cross-sections may overhang and need not be
star-shaped. Beyond the slab, for `t ≥ b - w`, the function increases
along the axis, so that part of the body is a cap over its cross-section.

Such a body is diffeomorphic, by a diffeomorphism of the ambient space, to
its truncation at the level `m`, closed by a cap built from the
cross-section at `m`. The truncation level is moved across the slab. Each
truncated body is the sublevel of `Φ (σ t, y) + λ t`, where `σ` is the
axial coordinate frozen at the truncation level and `λ` vanishes below
that level and increases above it. Where `λ` vanishes the zero level is
regular by the transverse derivative, and where `λ` is positive the level
is frozen and the axial derivative is that of `λ`. The family of
truncated bodies is therefore regular, and the continuation of compact
regular bodies gives the diffeomorphism. No transport of cross-sections
along the slab and no extension of a diffeomorphism of a cross-section
over the cap is used.

The truncation depends only on the values of `Φ` for `t ≤ m`. Hence two
such bodies whose functions agree for `t ≤ m` are images of each other
under a diffeomorphism of the ambient space. If one is a disk, so is the
other. -/
noncomputable section
set_option linter.unusedSectionVars false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeAxialSubmersion
open ExtendibilityPaper.Geometry

section Path
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A smooth family of regular sublevels inside one compact set, in a
finite-dimensional normed space, gives a diffeomorphism of the space that
maps the first sublevel onto the last. -/
theorem sublevel_path_diffeomorph {f : ℝ → P → ℝ} (smooth : ContDiff ℝ ∞ (uncurry f))
    {K : Set P} (hK : IsCompact K) (inside : ∀ τ ∈ Icc (0:ℝ) 1, {x | f τ x ≤ 0} ⊆ K)
    (reg : ∀ τ ∈ Icc (0:ℝ) 1, ∀ x, f τ x = 0 → fderiv ℝ (f τ) x ≠ 0) :
    ∃ D : P ≃ₘ[ℝ] P, D '' {x | f 0 x ≤ 0} = {x | f 1 x ≤ 0} := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ P))
  let L : P ≃L[ℝ] F := toEuclidean
  let g : ℝ → F → ℝ := fun τ z => f τ (L.symm z)
  have sg : ContDiff ℝ ∞ (uncurry g) :=
    smooth.comp (contDiff_fst.prodMk (L.symm.contDiff.comp contDiff_snd))
  let T := fun τ : ℝ => {z : F | g τ z ≤ 0}
  let I := Icc (0:ℝ) 1
  have cont (τ : ℝ) : Continuous (g τ) :=
    sg.continuous.comp (continuous_const.prodMk continuous_id)
  have sf (τ : ℝ) : ContDiff ℝ ∞ (f τ) := smooth.comp (contDiff_const.prodMk contDiff_id)
  have regG (τ : ℝ) (hτ : τ ∈ I) (z : F) (hz : g τ z = 0) : fderiv ℝ (g τ) z ≠ 0 := by
    have hd : HasFDerivAt (g τ)
        ((fderiv ℝ (f τ) (L.symm z)).comp (L.symm : F →L[ℝ] P)) z :=
      (((sf τ).differentiable (by simp)) (L.symm z)).hasFDerivAt.comp z L.symm.hasFDerivAt
    rw [hd.fderiv]
    intro h
    apply reg τ hτ (L.symm z) hz
    ext v
    have hv := congrArg (fun A : F →L[ℝ] ℝ => A (L v)) h
    simpa using hv
  have KL : IsCompact (L '' K) := hK.image L.continuous
  have sub (τ : ℝ) (hτ : τ ∈ I) : T τ ⊆ L '' K := fun z hz =>
    ⟨L.symm z,inside τ hτ hz,L.apply_symm_apply z⟩
  have compact (τ : ℝ) (hτ : τ ∈ I) : IsCompact (T τ) :=
    KL.of_isClosed_subset (isClosed_le (cont τ) continuous_const) (sub τ hτ)
  have edge (τ : ℝ) (hτ : τ ∈ I) : frontier (T τ) = {z | z ∈ (univ : Set F) ∧ g τ z = 0} := by
    simpa [T] using SmoothLevel.frontier_closedSublevel (cont τ) (regG τ hτ)
  obtain ⟨D,map,-⟩ := StandardMerging.exists_diffeomorph_of_local_steps (𝒯 := T) ∅
    (by norm_num : (0:ℝ) ≤ 1) (by
    intro τ hτ
    obtain ⟨δ,hd,step⟩ := StandardMerging.compact_level_family_step (φ := g)
      (J := (univ : Set ℝ)) (Ω := (univ : Set F)) isOpen_univ isOpen_univ sg.contDiffOn
      (subset_univ I) compact (fun _ _ _ _ => Iff.rfl) edge (fun t ht x _ => regG t ht x) KL
      (subset_univ _) (fun t ht u hu x hx =>
        iff_of_false (fun hit => hx (sub u hu hit)) (fun hit => hx (sub t ht hit))) τ hτ
    refine ⟨δ,hd,fun u hu diff => ?_⟩
    obtain ⟨D,map⟩ := step u hu diff
    exact ⟨D,map,fun _ h => h.elim⟩)
  refine ⟨(L.toDiffeomorph.trans D).trans L.symm.toDiffeomorph,?_⟩
  ext x
  constructor
  · rintro ⟨x₀,hx₀,rfl⟩
    have mem : D (L x₀) ∈ T 1 := map ▸ ⟨L x₀,by
      change f 0 (L.symm (L x₀)) ≤ 0
      rwa [L.symm_apply_apply],rfl⟩
    exact mem
  · intro hx
    have mem : L x ∈ T 1 := by
      change f 1 (L.symm (L x)) ≤ 0
      rwa [L.symm_apply_apply]
    rw [← map] at mem
    obtain ⟨z,hz,eq⟩ := mem
    refine ⟨L.symm z,hz,?_⟩
    change L.symm (D (L (L.symm z))) = x
    rw [L.apply_symm_apply,eq,L.symm_apply_apply]

end Path

section Profile

/-- The axial offset frozen at zero: the identity up to `-w` and zero from
`-w/2` on. -/
def cut (w u : ℝ) : ℝ := (1 - Real.smoothTransition (2 * (u + w) / w)) * u

/-- The closing term: zero up to `-w/2` and increasing after it. -/
def lift (w u : ℝ) : ℝ := (u + w / 2) * expNegInvGlue (u + w / 2)

variable {w : ℝ}

theorem contDiff_cut : ContDiff ℝ ∞ (cut w) :=
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.add contDiff_const)).div_const w))).mul contDiff_id

theorem cut_of_le (hw : 0 < w) {u : ℝ} (hu : u ≤ -w) : cut w u = u := by
  have h : 2 * (u + w) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
  simp [cut,Real.smoothTransition.zero_of_nonpos h]

theorem cut_of_ge (hw : 0 < w) {u : ℝ} (hu : -(w / 2) ≤ u) : cut w u = 0 := by
  have h : 1 ≤ 2 * (u + w) / w := (one_le_div hw).mpr (by linarith)
  simp [cut,Real.smoothTransition.one_of_one_le h]

theorem cut_mem (hw : 0 < w) {u : ℝ} (hu : -w ≤ u) : -w ≤ cut w u ∧ cut w u ≤ 0 := by
  by_cases pos : 0 ≤ u
  · rw [cut_of_ge hw (by linarith)]
    exact ⟨by linarith,le_rfl⟩
  · have h0 := Real.smoothTransition.nonneg (2 * (u + w) / w)
    have h1 := Real.smoothTransition.le_one (2 * (u + w) / w)
    have neg : u < 0 := not_le.mp pos
    unfold cut
    constructor <;> nlinarith

theorem cut_nonpos (hw : 0 < w) (u : ℝ) : cut w u ≤ 0 := by
  by_cases hu : u ≤ -w
  · rw [cut_of_le hw hu]
    linarith
  · exact (cut_mem hw (le_of_not_ge hu)).2

theorem cut_monotone (hw : 0 < w) : Monotone (cut w) := by
  intro u v huv
  by_cases hv : v ≤ 0
  · have mono : Real.smoothTransition (2 * (u + w) / w) ≤ Real.smoothTransition (2 * (v + w) / w) :=
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hw.le)
    have h1 := Real.smoothTransition.le_one (2 * (v + w) / w)
    change (1 - Real.smoothTransition (2 * (u + w) / w)) * u ≤
      (1 - Real.smoothTransition (2 * (v + w) / w)) * v
    nlinarith [mul_nonneg (sub_nonneg.mpr mono) (by linarith : (0:ℝ) ≤ -u),
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr huv)]
  · rw [cut_of_ge hw (by linarith : -(w / 2) ≤ v)]
    exact cut_nonpos hw u

theorem contDiff_lift : ContDiff ℝ ∞ (lift w) :=
  (contDiff_id.add contDiff_const).mul
    (expNegInvGlue.contDiff.comp (contDiff_id.add contDiff_const))

theorem lift_of_le {u : ℝ} (hu : u ≤ -(w / 2)) : lift w u = 0 := by
  simp [lift,expNegInvGlue.zero_of_nonpos (by linarith : u + w / 2 ≤ 0)]

theorem lift_pos {u : ℝ} (hu : -(w / 2) < u) : 0 < lift w u :=
  mul_pos (by linarith) (expNegInvGlue.pos_of_pos (by linarith))

theorem lift_nonneg (u : ℝ) : 0 ≤ lift w u := by
  by_cases hu : u ≤ -(w / 2)
  · rw [lift_of_le hu]
  · exact (lift_pos (not_le.mp hu)).le

theorem lift_monotone : Monotone (lift w) := by
  intro u v huv
  by_cases hu : u ≤ -(w / 2)
  · rw [lift_of_le hu]
    exact lift_nonneg v
  · have pu : 0 < u + w / 2 := by linarith [not_le.mp hu]
    exact mul_le_mul (by linarith) (expNegInvGlue.monotone (by linarith))
      (expNegInvGlue.nonneg _) (by linarith)

theorem deriv_lift_pos {u : ℝ} (hu : -(w / 2) < u) : 0 < deriv (lift w) u := by
  have inner : HasDerivAt (fun x : ℝ => x + w / 2) 1 u := (hasDerivAt_id u).add_const (w / 2)
  have glue : HasDerivAt expNegInvGlue (deriv expNegInvGlue (u + w / 2)) (u + w / 2) :=
    (expNegInvGlue.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _).hasDerivAt
  have outer : HasDerivAt (expNegInvGlue ∘ fun x : ℝ => x + w / 2)
      (deriv expNegInvGlue (u + w / 2) * 1) u := glue.comp u inner
  have total := inner.mul outer
  have eq : deriv (lift w) u = 1 * expNegInvGlue (u + w / 2) +
      (u + w / 2) * (deriv expNegInvGlue (u + w / 2) * 1) := total.deriv
  rw [eq]
  have slope : 0 ≤ deriv expNegInvGlue (u + w / 2) := expNegInvGlue.monotone.deriv_nonneg
  have value := expNegInvGlue.pos_of_pos (by linarith : 0 < u + w / 2)
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ u + w / 2) slope]

theorem lift_bound (hw : 0 < w) {u M : ℝ} (hM : 0 ≤ M) (h : lift w u ≤ M) :
    u ≤ 1 + M / expNegInvGlue 1 := by
  have g1 : 0 < expNegInvGlue 1 := expNegInvGlue.pos_of_pos one_pos
  have q : 0 ≤ M / expNegInvGlue 1 := div_nonneg hM g1.le
  by_cases hs : u + w / 2 ≤ 1
  · linarith
  · have big : 1 < u + w / 2 := not_le.mp hs
    have mono : expNegInvGlue 1 ≤ expNegInvGlue (u + w / 2) := expNegInvGlue.monotone big.le
    have low : (u + w / 2) * expNegInvGlue 1 ≤ M :=
      (mul_le_mul_of_nonneg_left mono (by linarith)).trans h
    have := (le_div_iff₀ g1).mpr low
    linarith

end Profile

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Slices

/-- The transverse derivative of a function on `ℝ × E`. -/
theorem hasFDerivAt_slice_snd {F : ℝ × E → ℝ} {t : ℝ} {y : E}
    (h : DifferentiableAt ℝ F (t,y)) :
    HasFDerivAt (fun z : E => F (t,z))
      ((fderiv ℝ F (t,y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
  h.hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)

/-- The axial derivative of a function on `ℝ × E`. -/
theorem hasDerivAt_slice_fst {F : ℝ × E → ℝ} {t : ℝ} {y : E}
    (h : DifferentiableAt ℝ F (t,y)) :
    HasDerivAt (fun s : ℝ => F (s,y)) (fderiv ℝ F (t,y) (1,0)) t := by
  have hd := (h.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t y)).hasDerivAt
  simpa [Function.comp_def] using hd

/-- A nonzero transverse derivative is a nonzero derivative. -/
theorem fderiv_ne_zero_of_slice {F : ℝ × E → ℝ} {t : ℝ} {y : E}
    (h : DifferentiableAt ℝ F (t,y)) (slice : fderiv ℝ (fun z : E => F (t,z)) y ≠ 0) :
    fderiv ℝ F (t,y) ≠ 0 := by
  intro zero
  have hd := hasFDerivAt_slice_snd h
  rw [zero,ContinuousLinearMap.zero_comp] at hd
  exact slice hd.fderiv

end Slices

/-- The function whose sublevel is the body of `Φ` truncated at the axial
level `c` and closed by a cap over the cross-section at `c`. -/
def capFn (Φ : ℝ × E → ℝ) (w c : ℝ) (p : ℝ × E) : ℝ :=
  Φ (c + cut w (p.1 - c),p.2) + lift w (p.1 - c)

section Cap
variable {Φ : ℝ × E → ℝ} {w c : ℝ}

theorem contDiff_capFn_family (hΦ : ContDiff ℝ ∞ Φ) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) :
    ContDiff ℝ ∞ (fun z : ℝ × (ℝ × E) => capFn Φ w (κ z.1) z.2) := by
  have level : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × E) => κ z.1) := hκ.comp contDiff_fst
  have offset : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × E) => z.2.1 - κ z.1) :=
    (contDiff_fst.comp contDiff_snd).sub level
  exact (hΦ.comp ((level.add (contDiff_cut.comp offset)).prodMk
    (contDiff_snd.comp contDiff_snd))).add (contDiff_lift.comp offset)

theorem contDiff_capFn (hΦ : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (capFn Φ w c) := by
  have offset : ContDiff ℝ ∞ (fun p : ℝ × E => p.1 - c) := contDiff_fst.sub contDiff_const
  exact (hΦ.comp ((contDiff_const.add (contDiff_cut.comp offset)).prodMk contDiff_snd)).add
    (contDiff_lift.comp offset)

/-- Below the truncation zone the capped function is `Φ`. -/
theorem capFn_of_lt (hw : 0 < w) {p : ℝ × E} (hp : p.1 - c ≤ -w) : capFn Φ w c p = Φ p := by
  simp [capFn,cut_of_le hw hp,lift_of_le (by linarith : p.1 - c ≤ -(w / 2))]

/-- The truncated body has no critical point on its zero level. On the
zone where the level is being frozen the closing term vanishes, and the
transverse derivative of `Φ` is nonzero. Above it the axial derivative is
that of the closing term. -/
theorem capFn_regular (hΦ : ContDiff ℝ ∞ Φ) (hw : 0 < w)
    (reg : ∀ p, Φ p = 0 → fderiv ℝ Φ p ≠ 0)
    (sub : ∀ t ∈ Icc (c - w) c, ∀ y, Φ (t,y) = 0 → fderiv ℝ (fun z : E => Φ (t,z)) y ≠ 0)
    (p : ℝ × E) (hp : capFn Φ w c p = 0) : fderiv ℝ (capFn Φ w c) p ≠ 0 := by
  obtain ⟨t,y⟩ := p
  have diff : DifferentiableAt ℝ (capFn Φ w c) (t,y) :=
    (contDiff_capFn hΦ).differentiable (by simp) _
  by_cases low : t - c < -w
  · have near : capFn Φ w c =ᶠ[𝓝 (t,y)] Φ := by
      have op : IsOpen {q : ℝ × E | q.1 - c < -w} :=
        isOpen_lt (continuous_fst.sub continuous_const) continuous_const
      filter_upwards [op.mem_nhds low] with q hq
      exact capFn_of_lt hw (le_of_lt hq)
    rw [near.fderiv_eq]
    exact reg _ (near.self_of_nhds ▸ hp)
  have ge : -w ≤ t - c := not_lt.mp low
  by_cases mid : t - c ≤ -(w / 2)
  · intro zero
    set s := c + cut w (t - c) with hs
    have range := cut_mem hw ge
    have hlift : lift w (t - c) = 0 := lift_of_le mid
    have value : Φ (s,y) = 0 := by
      have h := hp
      simp only [capFn,hlift,add_zero] at h
      exact h
    have slice := hasFDerivAt_slice_snd diff
    rw [zero,ContinuousLinearMap.zero_comp] at slice
    have same : (fun z : E => capFn Φ w c (t,z)) = fun z : E => Φ (s,z) := by
      funext z
      simp only [capFn,hlift,add_zero,hs]
    rw [same] at slice
    exact sub s ⟨by linarith [range.1],by linarith [range.2]⟩ y value slice.fderiv
  · have high : -(w / 2) < t - c := not_le.mp mid
    intro zero
    have axial := hasDerivAt_slice_fst diff
    rw [zero] at axial
    have near : (fun s : ℝ => capFn Φ w c (s,y)) =ᶠ[𝓝 t]
        fun s : ℝ => Φ (c,y) + lift w (s - c) := by
      have op : IsOpen {s : ℝ | -(w / 2) < s - c} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const)
      filter_upwards [op.mem_nhds high] with s hs
      simp [capFn,cut_of_ge hw (le_of_lt hs)]
    have closing : HasDerivAt (fun s : ℝ => Φ (c,y) + lift w (s - c))
        (deriv (lift w) (t - c)) t := by
      have inner : HasDerivAt (fun s : ℝ => s - c) 1 t := (hasDerivAt_id t).sub_const c
      have outer := ((contDiff_lift (w := w)).differentiable (by simp) (t - c)).hasDerivAt
      have h := (outer.comp t inner).const_add (Φ (c,y))
      simpa using h
    have eq := (axial.congr_of_eventuallyEq near.symm).unique closing
    have pos := deriv_lift_pos high
    change (0 : ℝ × E →L[ℝ] ℝ) (1,0) = deriv (lift w) (t - c) at eq
    rw [zero_apply] at eq
    linarith

/-- A box containing every truncated body with truncation level in a
given interval. -/
theorem capFn_sublevel_subset (hw : 0 < w) {R M lo hi : ℝ}
    (hR : ∀ p, Φ p ≤ 0 → |p.1| ≤ R ∧ ‖p.2‖ ≤ R) (hM : ∀ p, Φ p ≤ 0 → -M ≤ Φ p)
    (hM0 : 0 ≤ M) (hc : c ∈ Icc lo hi) :
    {p | capFn Φ w c p ≤ 0} ⊆
      Icc (min (-R) (lo - w)) (hi + 1 + M / expNegInvGlue 1) ×ˢ closedBall (0:E) R := by
  rintro ⟨t,y⟩ hp
  change Φ (c + cut w (t - c),y) + lift w (t - c) ≤ 0 at hp
  have inside : Φ (c + cut w (t - c),y) ≤ 0 := by linarith [lift_nonneg (w := w) (t - c)]
  obtain ⟨axial,trans⟩ := hR _ inside
  have closing : lift w (t - c) ≤ M := by linarith [hM _ inside]
  have top := lift_bound hw hM0 closing
  refine ⟨⟨?_,by linarith [hc.2]⟩,mem_closedBall_zero_iff.mpr trans⟩
  by_cases low : t - c ≤ -w
  · have eq : c + cut w (t - c) = t := by rw [cut_of_le hw low]; ring
    change |c + cut w (t - c)| ≤ R at axial
    rw [eq] at axial
    exact (min_le_left _ _).trans (neg_le_of_abs_le axial)
  · exact (min_le_right _ _).trans (by linarith [hc.1,not_le.mp low])

end Cap

section Bounds
variable [FiniteDimensional ℝ E] {Φ : ℝ × E → ℝ}

/-- A compact sublevel lies in a box, and the function is bounded below on it. -/
theorem exists_box (hΦ : Continuous Φ) (compact : IsCompact {p | Φ p ≤ 0}) :
    ∃ R M : ℝ, 0 ≤ M ∧ (∀ p, Φ p ≤ 0 → |p.1| ≤ R ∧ ‖p.2‖ ≤ R) ∧ ∀ p, Φ p ≤ 0 → -M ≤ Φ p := by
  obtain ⟨R,hR⟩ := compact.isBounded.subset_closedBall (0 : ℝ × E)
  obtain ⟨a,ha⟩ := compact.bddBelow_image hΦ.continuousOn
  refine ⟨R,|a|,abs_nonneg a,fun p hp => ?_,fun p hp => ?_⟩
  · have h := mem_closedBall_zero_iff.mp (hR hp)
    exact ⟨(Real.norm_eq_abs p.1 ▸ norm_fst_le p).trans h,(norm_snd_le p).trans h⟩
  · exact (neg_abs_le a).trans (ha ⟨p,hp,rfl⟩)

end Bounds

/-- A smooth function on `ℝ × E` with compact regular sublevel whose axial
projection is a submersion on the zero level over the slab `[m - w, b]`
and which increases along the axis for `t ≥ b - w`. -/
structure AxialCap (Φ : ℝ × E → ℝ) (w m b : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ Φ
  compact : IsCompact {p | Φ p ≤ 0}
  regular : ∀ p, Φ p = 0 → fderiv ℝ Φ p ≠ 0
  submersion : ∀ t ∈ Icc (m - w) b, ∀ y, Φ (t,y) = 0 →
    fderiv ℝ (fun z : E => Φ (t,z)) y ≠ 0
  monotone : ∀ t y, b - w ≤ t → 0 < fderiv ℝ Φ (t,y) (1,0)

namespace AxialCap
variable [FiniteDimensional ℝ E] {Φ : ℝ × E → ℝ} {w m b : ℝ}

/-- Moving the truncation level across the slab. -/
theorem slide (h : AxialCap Φ w m b) (hw : 0 < w) (hmb : m ≤ b) :
    ∃ D : (ℝ × E) ≃ₘ[ℝ] (ℝ × E),
      D '' {p | capFn Φ w m p ≤ 0} = {p | capFn Φ w b p ≤ 0} := by
  obtain ⟨R,M,hM0,hR,hM⟩ := exists_box h.smooth.continuous h.compact
  let κ : ℝ → ℝ := fun τ => m + τ * (b - m)
  have sκ : ContDiff ℝ ∞ κ := contDiff_const.add (contDiff_id.mul contDiff_const)
  let f : ℝ → ℝ × E → ℝ := fun τ p => capFn Φ w (κ τ) p
  have level (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) : κ τ ∈ Icc m b := by
    constructor
    · change m ≤ m + τ * (b - m)
      nlinarith [mul_nonneg hτ.1 (sub_nonneg.mpr hmb)]
    · change m + τ * (b - m) ≤ b
      nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) (sub_nonneg.mpr hmb)]
  obtain ⟨D,hD⟩ := sublevel_path_diffeomorph (f := f)
    (contDiff_capFn_family h.smooth sκ)
    ((isCompact_Icc.prod (isCompact_closedBall (0:E) R)))
    (fun τ hτ => capFn_sublevel_subset hw hR hM hM0 (level τ hτ))
    (fun τ hτ p hp => capFn_regular h.smooth hw h.regular (fun t ht y =>
      h.submersion t ⟨by linarith [ht.1,(level τ hτ).1],by linarith [ht.2,(level τ hτ).2]⟩ y)
      p hp)
  have e0 : f 0 = capFn Φ w m := by funext p; simp [f,κ]
  have e1 : f 1 = capFn Φ w b := by funext p; simp [f,κ]
  rw [e0,e1] at hD
  exact ⟨D,hD⟩

/-- Replacing the part of the body beyond the slab by the cap over the
cross-section at `b`. -/
theorem close (h : AxialCap Φ w m b) (hw : 0 < w) (hmb : m ≤ b) :
    ∃ D : (ℝ × E) ≃ₘ[ℝ] (ℝ × E), D '' {p | Φ p ≤ 0} = {p | capFn Φ w b p ≤ 0} := by
  obtain ⟨R,M,hM0,hR,hM⟩ := exists_box h.smooth.continuous h.compact
  let f : ℝ → ℝ × E → ℝ := fun β p => (1 - β) * Φ p + β * capFn Φ w b p
  have sf : ContDiff ℝ ∞ (uncurry f) :=
    ((contDiff_const.sub contDiff_fst).mul (h.smooth.comp contDiff_snd)).add
      (contDiff_fst.mul ((contDiff_capFn h.smooth).comp contDiff_snd))
  let K₁ : Set (ℝ × E) := Icc (-R) R ×ˢ closedBall (0:E) R
  let K₂ : Set (ℝ × E) :=
    Icc (min (-R) (b - w)) (b + 1 + M / expNegInvGlue 1) ×ˢ closedBall (0:E) R
  have cK : IsCompact (K₁ ∪ K₂) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).union
      (isCompact_Icc.prod (isCompact_closedBall _ _))
  have inside (β : ℝ) (hβ : β ∈ Icc (0:ℝ) 1) : {p | f β p ≤ 0} ⊆ K₁ ∪ K₂ := by
    intro p hp
    change (1 - β) * Φ p + β * capFn Φ w b p ≤ 0 at hp
    by_cases body : Φ p ≤ 0
    · obtain ⟨ax,tr⟩ := hR p body
      exact Or.inl ⟨abs_le.mp ax,mem_closedBall_zero_iff.mpr tr⟩
    · right
      apply capFn_sublevel_subset hw hR hM hM0 (c := b) ⟨le_rfl,le_rfl⟩
      by_contra out
      have pos₁ : 0 < Φ p := not_le.mp body
      have pos₂ : 0 < capFn Φ w b p := not_le.mp out
      rcases eq_or_lt_of_le hβ.1 with zero|pos
      · rw [← zero] at hp
        linarith
      · nlinarith [mul_nonneg (sub_nonneg.mpr hβ.2) pos₁.le,mul_pos pos pos₂]
  have capSub (t : ℝ) (ht : t ∈ Icc (b - w) b) (y : E) :=
    h.submersion t ⟨by linarith [ht.1],ht.2⟩ y
  obtain ⟨D,hD⟩ := sublevel_path_diffeomorph (f := f) sf cK inside (by
    rintro β hβ ⟨t,y⟩ hp
    by_cases low : t - b < -w
    · have near : f β =ᶠ[𝓝 (t,y)] Φ := by
        have op : IsOpen {q : ℝ × E | q.1 - b < -w} :=
          isOpen_lt (continuous_fst.sub continuous_const) continuous_const
        filter_upwards [op.mem_nhds low] with q hq
        change (1 - β) * Φ q + β * capFn Φ w b q = Φ q
        rw [capFn_of_lt hw (le_of_lt hq)]
        ring
      rw [near.fderiv_eq]
      exact h.regular _ (near.self_of_nhds ▸ hp)
    have ge : -w ≤ t - b := not_lt.mp low
    rcases eq_or_lt_of_le hβ.2 with one|lt
    · have e : f β = capFn Φ w b := by funext q; simp [f,one]
      rw [e] at hp ⊢
      exact capFn_regular h.smooth hw h.regular capSub _ hp
    · intro zero
      have diff : DifferentiableAt ℝ (f β) (t,y) :=
        (sf.comp ((contDiff_const (c := β)).prodMk contDiff_id)).differentiable (by simp) _
      have axial := hasDerivAt_slice_fst diff
      rw [zero] at axial
      have dΦ (q : ℝ × E) : DifferentiableAt ℝ Φ q := h.smooth.differentiable (by simp) q
      have first := hasDerivAt_slice_fst (dΦ (t,y))
      set s := b + cut w (t - b) with hs
      have range := cut_mem hw ge
      have dcut : HasDerivAt (fun x : ℝ => b + cut w (x - b)) (deriv (cut w) (t - b)) t := by
        have inner : HasDerivAt (fun x : ℝ => x - b) 1 t := (hasDerivAt_id t).sub_const b
        have outer := ((contDiff_cut (w := w)).differentiable (by simp) (t - b)).hasDerivAt
        have hh := (outer.comp t inner).const_add b
        simpa using hh
      have curve : HasDerivAt (fun x : ℝ => (b + cut w (x - b),y))
          (deriv (cut w) (t - b),(0:E)) t := dcut.prodMk (hasDerivAt_const t y)
      have second : HasDerivAt (fun x : ℝ => Φ (b + cut w (x - b),y))
          (deriv (cut w) (t - b) * fderiv ℝ Φ (s,y) (1,0)) t := by
        have hh := (dΦ (s,y)).hasFDerivAt.comp_hasDerivAt t curve
        have vec : (deriv (cut w) (t - b),(0:E)) = deriv (cut w) (t - b) • ((1:ℝ),(0:E)) := by
          simp
        rw [vec,map_smul,smul_eq_mul] at hh
        exact hh
      have third : HasDerivAt (fun x : ℝ => lift w (x - b)) (deriv (lift w) (t - b)) t := by
        have inner : HasDerivAt (fun x : ℝ => x - b) 1 t := (hasDerivAt_id t).sub_const b
        have outer := ((contDiff_lift (w := w)).differentiable (by simp) (t - b)).hasDerivAt
        have hh := outer.comp t inner
        simpa [Function.comp_def] using hh
      have total := (first.const_mul (1 - β)).add ((second.add third).const_mul β)
      have eq := axial.unique total
      change (0 : ℝ × E →L[ℝ] ℝ) (1,0) = _ at eq
      rw [zero_apply] at eq
      have a₁ := h.monotone t y (by linarith)
      have a₂ := h.monotone s y (by linarith [range.1])
      have c₁ : 0 ≤ deriv (cut w) (t - b) := (cut_monotone hw).deriv_nonneg
      have c₂ : 0 ≤ deriv (lift w) (t - b) := (lift_monotone (w := w)).deriv_nonneg
      nlinarith [mul_pos (sub_pos.mpr lt) a₁,mul_nonneg c₁ a₂.le,
        mul_nonneg hβ.1 (add_nonneg (mul_nonneg c₁ a₂.le) c₂)])
  have e0 : f 0 = Φ := by funext p; simp [f]
  have e1 : f 1 = capFn Φ w b := by funext p; simp [f]
  rw [e0,e1] at hD
  exact ⟨D,hD⟩

/-- **Truncation.** The body is the image, under a diffeomorphism of the
ambient space, of its truncation at the level `m` closed by the cap over
the cross-section at `m`. -/
theorem exists_truncation (h : AxialCap Φ w m b) (hw : 0 < w) (hmb : m ≤ b) :
    ∃ D : (ℝ × E) ≃ₘ[ℝ] (ℝ × E), D '' {p | capFn Φ w m p ≤ 0} = {p | Φ p ≤ 0} := by
  obtain ⟨A,hA⟩ := h.slide hw hmb
  obtain ⟨B,hB⟩ := h.close hw hmb
  refine ⟨A.trans B.symm,?_⟩
  rw [Diffeomorph.coe_trans,image_comp,hA,← hB,B.symm_image_image]

/-- **Disk recognition from an axial submersion.** Two bodies whose
functions agree for `t ≤ m` are images of each other under a
diffeomorphism of the ambient space. -/
theorem exists_diffeomorph {Φ₀ Φ₁ : ℝ × E → ℝ} (h₀ : AxialCap Φ₀ w m b)
    (h₁ : AxialCap Φ₁ w m b) (hw : 0 < w) (hmb : m ≤ b)
    (agree : ∀ t y, t ≤ m → Φ₀ (t,y) = Φ₁ (t,y)) :
    ∃ D : (ℝ × E) ≃ₘ[ℝ] (ℝ × E), D '' {p | Φ₀ p ≤ 0} = {p | Φ₁ p ≤ 0} := by
  obtain ⟨A,hA⟩ := h₀.exists_truncation hw hmb
  obtain ⟨B,hB⟩ := h₁.exists_truncation hw hmb
  have same : capFn Φ₀ w m = capFn Φ₁ w m := by
    funext p
    change Φ₀ (m + cut w (p.1 - m),p.2) + _ = Φ₁ (m + cut w (p.1 - m),p.2) + _
    rw [agree _ _ (by linarith [cut_nonpos hw (p.1 - m)])]
  refine ⟨A.symm.trans B,?_⟩
  rw [Diffeomorph.coe_trans,image_comp,← hA,A.symm_image_image,same,hB]

end AxialCap

section Mirror
variable [FiniteDimensional ℝ E]

/-- The reflection of the axial coordinate. -/
def reflect : (ℝ × E) ≃ₘ[ℝ] (ℝ × E) where
  toFun p := (-p.1,p.2)
  invFun p := (-p.1,p.2)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := (contDiff_fst.neg.prodMk contDiff_snd).contMDiff
  contMDiff_invFun := (contDiff_fst.neg.prodMk contDiff_snd).contMDiff

theorem reflect_image (Φ : ℝ × E → ℝ) :
    reflect '' {p : ℝ × E | Φ p ≤ 0} = {p | Φ (-p.1,p.2) ≤ 0} := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    change Φ (-(-q.1),q.2) ≤ 0
    rwa [neg_neg]
  · intro hp
    exact ⟨(-p.1,p.2),hp,by change (-(-p.1),p.2) = p; rw [neg_neg]⟩

/-- The mirrored hypotheses: a submersion over the slab `[-b, -(m - w)]`
and a function that decreases along the axis for `t ≤ -(b - w)`. -/
theorem AxialCap.mirror {Φ : ℝ × E → ℝ} {w m b : ℝ} (smooth : ContDiff ℝ ∞ Φ)
    (compact : IsCompact {p | Φ p ≤ 0}) (regular : ∀ p, Φ p = 0 → fderiv ℝ Φ p ≠ 0)
    (submersion : ∀ t ∈ Icc (-b) (-(m - w)), ∀ y, Φ (t,y) = 0 →
      fderiv ℝ (fun z : E => Φ (t,z)) y ≠ 0)
    (monotone : ∀ t y, t ≤ -(b - w) → fderiv ℝ Φ (t,y) (1,0) < 0) :
    AxialCap (fun p : ℝ × E => Φ (-p.1,p.2)) w m b := by
  let ρ : ℝ × E →L[ℝ] ℝ × E :=
    (-(ContinuousLinearMap.fst ℝ ℝ E)).prod (ContinuousLinearMap.snd ℝ ℝ E)
  have deriv (p : ℝ × E) : HasFDerivAt (fun q : ℝ × E => Φ (-q.1,q.2))
      ((fderiv ℝ Φ (-p.1,p.2)).comp ρ) p :=
    ((smooth.differentiable (by simp)) (-p.1,p.2)).hasFDerivAt.comp p ρ.hasFDerivAt
  refine ⟨smooth.comp (contDiff_fst.neg.prodMk contDiff_snd),?_,?_,?_,?_⟩
  · rw [← reflect_image]
    exact compact.image reflect.continuous
  · intro p hp
    rw [(deriv p).fderiv]
    intro zero
    apply regular (-p.1,p.2) hp
    refine ContinuousLinearMap.ext fun v => ?_
    have hv := congrArg (fun A : ℝ × E →L[ℝ] ℝ => A (-v.1,v.2)) zero
    simpa [ρ] using hv
  · intro t ht y hy
    exact submersion (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩ y hy
  · intro t y ht
    rw [(deriv (t,y)).fderiv]
    have neg := monotone (-t) y (by linarith)
    have vec : ρ ((1:ℝ),(0:E)) = -((1:ℝ),(0:E)) := by simp [ρ]
    change 0 < fderiv ℝ Φ (-t,y) (ρ (1,0))
    rw [vec,map_neg]
    linarith

/-- **Recognition at the left end.** Two bodies whose mirror images
satisfy the hypotheses and whose functions agree for `t ≥ -m` are images
of each other under a diffeomorphism of the ambient space. -/
theorem AxialCap.exists_diffeomorph_left {Φ₀ Φ₁ : ℝ × E → ℝ} {w m b : ℝ}
    (h₀ : AxialCap (fun p : ℝ × E => Φ₀ (-p.1,p.2)) w m b)
    (h₁ : AxialCap (fun p : ℝ × E => Φ₁ (-p.1,p.2)) w m b) (hw : 0 < w) (hmb : m ≤ b)
    (agree : ∀ t y, -m ≤ t → Φ₀ (t,y) = Φ₁ (t,y)) :
    ∃ D : (ℝ × E) ≃ₘ[ℝ] (ℝ × E), D '' {p | Φ₀ p ≤ 0} = {p | Φ₁ p ≤ 0} := by
  obtain ⟨D,hD⟩ := h₀.exists_diffeomorph h₁ hw hmb
    (fun t y ht => agree (-t) y (by linarith))
  refine ⟨(reflect.trans D).trans reflect,?_⟩
  have back : reflect '' {p : ℝ × E | Φ₁ (-p.1,p.2) ≤ 0} = {p | Φ₁ p ≤ 0} := by
    rw [reflect_image (fun p : ℝ × E => Φ₁ (-p.1,p.2))]
    ext p
    change Φ₁ (-(-p.1),p.2) ≤ 0 ↔ Φ₁ p ≤ 0
    rw [neg_neg]
  rw [Diffeomorph.coe_trans,Diffeomorph.coe_trans,image_comp,image_comp,reflect_image,hD,back]

end Mirror

end ExtendibilityPaper.SectionNine.BridgeAxialSubmersion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeAxialSubmersion.sublevel_path_diffeomorph,
      ``ExtendibilityPaper.SectionNine.BridgeAxialSubmersion.capFn_regular,
      ``ExtendibilityPaper.SectionNine.BridgeAxialSubmersion.capFn_sublevel_subset,
      ``ExtendibilityPaper.SectionNine.BridgeAxialSubmersion.AxialCap.slide,
      ``ExtendibilityPaper.SectionNine.BridgeAxialSubmersion.AxialCap.close,
      ``ExtendibilityPaper.SectionNine.BridgeAxialSubmersion.AxialCap.exists_truncation,
      ``ExtendibilityPaper.SectionNine.BridgeAxialSubmersion.AxialCap.exists_diffeomorph,
      ``ExtendibilityPaper.SectionNine.BridgeAxialSubmersion.fderiv_ne_zero_of_slice,
      ``ExtendibilityPaper.SectionNine.BridgeAxialSubmersion.reflect_image,
      ``ExtendibilityPaper.SectionNine.BridgeAxialSubmersion.AxialCap.mirror,
      ``ExtendibilityPaper.SectionNine.BridgeAxialSubmersion.AxialCap.exists_diffeomorph_left] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeAxialSubmersion.AxialCap.exists_diffeomorph
