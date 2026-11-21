import ExtendibilityPaper.SectionNine.BridgeInwardExteriorGapModel
import ExtendibilityPaper.Geometry.RawFamilyParametricInterval

/-! Postcomposition of a planar immersed region by `w ↦ exp (b w)`.

The exponential has a nonsingular derivative at every point of the plane
and for every rate `b ≠ 0`. Hence it sends an immersed region to an
immersed region with the same source and the same boundary marking. For
`0 < b < π` it is injective on every closed disk of radius one, whatever
the center.

For a compact source, the rates `b = (π - δ) / cos δ`, `0 ≤ δ ≤ 1/4`, give
a compact smooth family of immersions. One radius is therefore a tame
radius for all of them, including the member with `b = π`. The radius is
obtained before `δ` is chosen. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped ContDiff Manifold Real
namespace ExtendibilityPaper.SectionNine.GapHost
open ExtendibilityPaper.Geometry ExteriorGap

/-- For a rate below `π` the exponential is injective on every closed
disk of radius one. -/
theorem expMap_injOn_closedBall {b : ℝ} (pos : 0 < b) (small : b < π) (c : Ambient 2) :
    InjOn (expMap b) (closedBall c 1) := by
  intro w₁ h₁ w₂ h₂ eq
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (plane.injective eq)
  have near : ‖plane.symm w₁ - plane.symm w₂‖ ≤ 2 := by
    rw [← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
    have triangle := dist_triangle_right w₁ w₂ c
    linarith [mem_closedBall.mp h₁, mem_closedBall.mp h₂]
  have diff : (b : ℂ) * (plane.symm w₁ - plane.symm w₂) = n * (2 * π * Complex.I) := by
    rw [mul_sub, hn]; ring
  have size : |(n : ℝ)| * (2 * π) ≤ b * 2 := by
    have h := congrArg norm diff
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs,
      abs_of_pos pos] at h
    have two : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
      rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      simp
    rw [two] at h
    rw [← h]
    exact mul_le_mul_of_nonneg_left near pos.le
  have zero : n = 0 := by
    have lt : |(n : ℝ)| < 1 := by
      by_contra! big
      nlinarith [Real.pi_pos]
    exact_mod_cast Int.abs_lt_one_iff.mp (by exact_mod_cast lt)
  rw [zero] at hn
  have same : plane.symm w₁ = plane.symm w₂ := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr pos.ne')
    simpa using hn
  exact plane.symm.injective same

/-- A smooth disk inside a closed disk of radius one, followed by the
exponential at a rate below `π`. -/
def expDisk (G : SmoothDiskEmbedding 2) {b : ℝ} (pos : 0 < b) (small : b < π) {c : Ambient 2}
    (inside : G.image ⊆ closedBall c 1) : SmoothDiskEmbedding 2 where
  map := ⟨fun x => expMap b (G.map x),
    (contDiff_expMap.comp (contDiff_prodMk_right b)).contMDiff.comp G.map.contMDiff⟩
  injective x y eq :=
    G.injective (expMap_injOn_closedBall pos small c (inside ⟨x, rfl⟩) (inside ⟨y, rfl⟩) eq)
  differential_injective x := by
    have inner := (G.map.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    have total := ((hasFDerivAt_expMap b (G.map x)).hasMFDerivAt.comp x inner).mfderiv
    change Injective (mfderiv (𝓡∂ 2) (𝓡 2) (expMap b ∘ G.map) x)
    rw [total]
    exact (expDerivative_injective pos.ne' (G.map x)).comp (G.differential_injective x)

@[simp] theorem expDisk_map (G : SmoothDiskEmbedding 2) {b : ℝ} (pos : 0 < b) (small : b < π)
    {c : Ambient 2} (inside : G.image ⊆ closedBall c 1) (x : RoundBall.Source 2) :
    (expDisk G pos small inside).map x = expMap b (G.map x) := rfl

theorem expDisk_image (G : SmoothDiskEmbedding 2) {b : ℝ} (pos : 0 < b) (small : b < π)
    {c : Ambient 2} (inside : G.image ⊆ closedBall c 1) :
    (expDisk G pos small inside).image = expMap b '' G.image :=
  range_comp (expMap b) G.map

/-- The embedded lobe is the image of the closed unit disk. -/
theorem disk_image (b : ℝ) (pos : 0 < b) (small : b < π) :
    (disk b pos small).image = expMap b '' closedBall 0 1 := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, x.property, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩

section Region
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (2-1)) N]

/-- An immersed planar region followed by the exponential. The source and
the boundary marking are unchanged. -/
def expRegion (f : ImmersedRegion 2 M N) (b : ℝ) (hb : b ≠ 0) : ImmersedRegion 2 M N where
  boundary := f.boundary
  map := ⟨fun x => expMap b (f.map x),
    (contDiff_expMap.comp (contDiff_prodMk_right b)).contMDiff.comp f.map.contMDiff⟩
  differential_injective x := by
    have inner := (f.map.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    have total := ((hasFDerivAt_expMap b (f.map x)).hasMFDerivAt.comp x inner).mfderiv
    change Injective (mfderiv (𝓡∂ 2) (𝓡 2) (expMap b ∘ f.map) x)
    rw [total]
    exact (expDerivative_injective hb (f.map x)).comp (f.differential_injective x)

@[simp] theorem expRegion_map (f : ImmersedRegion 2 M N) (b : ℝ) (hb : b ≠ 0) (x : M) :
    (expRegion f b hb).map x = expMap b (f.map x) := rfl

@[simp] theorem expRegion_boundary (f : ImmersedRegion 2 M N) (b : ℝ) (hb : b ≠ 0) :
    (expRegion f b hb).boundary = f.boundary := rfl

theorem expRegion_congr (f : ImmersedRegion 2 M N) {b c : ℝ} (eq : b = c) (hb : b ≠ 0)
    (hc : c ≠ 0) : expRegion f b hb = expRegion f c hc := by
  subst eq
  rfl

theorem angle_mem (t : unitInterval) : 0 ≤ (t : ℝ) / 4 ∧ (t : ℝ) / 4 ≤ 1 / 4 :=
  ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

theorem contMDiff_rate :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun t : unitInterval => rate ((t : ℝ) / 4)) := by
  have smooth : ContDiffOn ℝ ∞ (fun τ : ℝ => rate (τ / 4)) (Ioo (-1) 2) := by
    unfold rate
    refine ContDiffOn.div ?_ ?_ ?_
    · exact (contDiff_const.sub (contDiff_id.div_const 4)).contDiffOn
    · exact (Real.contDiff_cos.comp (contDiff_id.div_const 4)).contDiffOn
    · intro τ hτ
      exact (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hτ.1, Real.two_le_pi], by linarith [hτ.2, Real.two_le_pi]⟩).ne'
  exact smooth.contMDiffOn.comp_contMDiff contMDiff_subtypeVal_Icc
    (fun t => ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)

/-- The closed family of exponential images of one immersed region. At
`t = 0` the rate is `π`. -/
def hostFamily (f : ImmersedRegion 2 M N) (t : unitInterval) : ImmersedRegion 2 M N :=
  expRegion f (rate ((t : ℝ) / 4)) (rate_pos (angle_mem t).1 (angle_mem t).2).ne'

/-- The exponential at the moving rate, after any smooth map into the plane. -/
theorem contMDiff_exp_rate_comp {h : M → Ambient 2} (smooth : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ h) :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡 2) ∞
      (fun z : unitInterval × M => expMap (rate ((z.1 : ℝ) / 4)) (h z.2)) := by
  have time : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞
      (fun z : unitInterval × M => rate ((z.1 : ℝ) / 4)) :=
    contMDiff_rate.comp contMDiff_fst
  have point : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡 2) ∞ (fun z : unitInterval × M => h z.2) :=
    smooth.comp contMDiff_snd
  have pair : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ × Ambient 2) ∞
      (fun z : unitInterval × M => (rate ((z.1 : ℝ) / 4), h z.2)) :=
    time.prodMk_space point
  have outer : ContMDiff 𝓘(ℝ, ℝ × Ambient 2) (𝓡 2) ∞ (fun p : ℝ × Ambient 2 => expMap p.1 p.2) :=
    contDiff_expMap.contMDiff
  have total := outer.comp pair
  exact total

theorem contMDiff_hostFamily (f : ImmersedRegion 2 M N) :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡 2) ∞
      (fun z : unitInterval × M => (hostFamily f z.1).map z.2) :=
  contMDiff_exp_rate_comp f.map.contMDiff

variable [IsManifold (𝓡∂ 2) ∞ M] [CompactSpace M] [T2Space M] [IsManifold (𝓡 (2-1)) ∞ N]

/-- One radius is a tame radius, in the one-sided sense, for every
exponential image of an immersed region, including the image at rate
`π`. It is obtained from the region alone. The reference collar may
belong to any immersion of the same source. -/
theorem exists_uniform_host_radius {f : ImmersedRegion 2 M N} {R : ℝ} (tame : f.IsTame R)
    (h : ImmersedRegion 2 M N) (same : f.boundary = h.boundary) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/4),
      (expRegion h (rate δ) (rate_pos h₀ h₁).ne').IsTame ε := by
  obtain ⟨hR, normal, _, ⟨u⟩⟩ := tame
  obtain ⟨ε, hε, all⟩ := u.exists_uniform_isTame_of_compact_source (IP := 𝓡∂ 1) hR (hostFamily h)
    (fun _ => same) (contMDiff_hostFamily h)
  refine ⟨ε, hε, fun δ h₀ h₁ => ?_⟩
  let t : unitInterval := ⟨4 * δ, by linarith, by linarith⟩
  have angle : (t : ℝ) / 4 = δ := by
    change 4 * δ / 4 = δ
    ring
  have member := all t
  rwa [hostFamily, expRegion_congr h (congrArg rate angle) _ (rate_pos h₀ h₁).ne'] at member

end Region

/-- The exponential images of one smooth disk have one tame radius,
including the image at rate `π`. -/
theorem exists_uniform_disk_radius (G : SmoothDiskEmbedding 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/4),
      (expRegion G.toImmersedRegion (rate δ) (rate_pos h₀ h₁).ne').IsTame ε := by
  exact exists_uniform_host_radius (RoundBall.isTame 2 0 1 one_pos) G.toImmersedRegion rfl

end ExtendibilityPaper.SectionNine.GapHost

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.GapHost.expMap_injOn_closedBall,
      ``ExtendibilityPaper.SectionNine.GapHost.expDisk,
      ``ExtendibilityPaper.SectionNine.GapHost.expRegion,
      ``ExtendibilityPaper.SectionNine.GapHost.contMDiff_hostFamily,
      ``ExtendibilityPaper.SectionNine.GapHost.expRegion_congr,
      ``ExtendibilityPaper.SectionNine.GapHost.exists_uniform_host_radius,
      ``ExtendibilityPaper.SectionNine.GapHost.exists_uniform_disk_radius] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
