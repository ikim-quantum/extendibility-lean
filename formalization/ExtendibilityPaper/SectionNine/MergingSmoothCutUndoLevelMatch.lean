import ExtendibilityPaper.SectionNine.MergingFixedCutCollarChain
import ExtendibilityPaper.SectionNine.MergingFullCutCollarFamily
import ExtendibilityPaper.Geometry.SmoothNearIdentity
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Local families matching the levels of a moving defining function

Let `W (τ,z)` be a continuous function of a real parameter and a point,
`C∞` on an open set `Ω`, and let `K` be a compact set which on `Ω` is the
nonpositive set of `W (τ,·)` for every `τ`. Suppose that at a base parameter
`τ₀` the function `W (τ₀,·)` is regular at every point of `K` of depth at
most `κ₁`.

`exists_level_matching_family` gives, for all parameters `τ` near `τ₀`, a
jointly `C∞` family of diffeomorphisms `N τ` with `N τ '' K = K` and

  `W (τ, N τ z) = W (τ₀, z)`    for `z ∈ K` of depth at most `κ < κ₁`,

together with the same identity for the inverse. So `N τ` carries each
shallow level of the base function onto the level of the same value at
parameter `τ`.

The map moves a point `z` along the normalized gradient of the base function
by the unique small root `μ` of `W (τ, z + μ ν z) = W (τ₀, z)`. The root is
smooth by the implicit function theorem and its uniqueness on a fixed
interval. A cutoff makes the displacement compactly supported; for
parameters near `τ₀` its differential is small, so the result is a global
diffeomorphism by the near-identity theorem. Where the cutoff is not one the
base function is bounded away from zero and from the matched depths, and the
displaced value stays between the unmoved value and the base value.

No flow of a vector field is used.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace NNReal
namespace ExtendibilityPaper.SectionNine.StandardMerging.CutUndo
open Geometry

/-! ### A parametrized root with uniqueness -/

/-- A function of a parameter and a real variable, increasing in the real
variable at rate more than `1/2` on a fixed interval and small at its
center, has a unique root in the interval. The root depends smoothly on the
parameter, and along the segment from the center to the root the function
stays between its value at the center and zero. -/
theorem exists_smooth_root {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {h : P × ℝ → ℝ} {Θ : Set (P × ℝ)} (hΘ : IsOpen Θ) (hh : ContDiffOn ℝ ∞ h Θ)
    {A : Set P} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hdom : ∀ p ∈ A, ∀ μ ∈ Icc (-r₀) r₀, (p,μ) ∈ Θ ∧ 1/2 < fderiv ℝ h (p,μ) ((0:P),(1:ℝ)))
    (hsmall : ∀ p ∈ A, |h (p,0)| < r₀/4) :
    ∃ μ₀ : P → ℝ,
      (∀ p ∈ A, μ₀ p ∈ Ioo (-r₀) r₀ ∧ h (p,μ₀ p) = 0 ∧
        (∀ μ ∈ Icc (-r₀) r₀, h (p,μ) = 0 → μ = μ₀ p) ∧
        ∀ θ ∈ Icc (0:ℝ) 1, |h (p,θ * μ₀ p)| ≤ |h (p,0)|) ∧
      ∀ p ∈ interior A, ContDiffAt ℝ ∞ μ₀ p := by
  have hderiv : ∀ p ∈ A, ∀ μ ∈ Icc (-r₀) r₀,
      HasDerivAt (fun m => h (p,m)) (fderiv ℝ h (p,μ) ((0:P),(1:ℝ))) μ := by
    intro p hp μ hμ
    have hf : HasFDerivAt h (fderiv ℝ h (p,μ)) (p,μ) :=
      ((hh.contDiffAt (hΘ.mem_nhds (hdom p hp μ hμ).1)).differentiableAt (by simp)).hasFDerivAt
    exact hf.comp_hasDerivAt μ ((hasDerivAt_const μ p).prodMk (hasDerivAt_id μ))
  have hmono : ∀ p ∈ A, StrictMonoOn (fun m => h (p,m)) (Icc (-r₀) r₀) := by
    intro p hp
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro μ hμ
      exact (hderiv p hp μ hμ).continuousAt.continuousWithinAt
    · intro μ hμ
      rw [interior_Icc] at hμ
      have hμ' : μ ∈ Icc (-r₀) r₀ := Ioo_subset_Icc_self hμ
      rw [(hderiv p hp μ hμ').deriv]
      linarith [(hdom p hp μ hμ').2]
  have growth : ∀ p ∈ A, ∀ x ∈ Icc (-r₀) r₀, ∀ y ∈ Icc (-r₀) r₀, x ≤ y →
      1/2 * (y - x) ≤ h (p,y) - h (p,x) := by
    intro p hp x hx y hy hxy
    apply (convex_Icc (-r₀) r₀).mul_sub_le_image_sub_of_le_deriv (f := fun m => h (p,m))
      (fun μ hμ => (hderiv p hp μ hμ).continuousAt.continuousWithinAt)
      (fun μ hμ => by
        rw [interior_Icc] at hμ
        exact (hderiv p hp μ (Ioo_subset_Icc_self hμ)).differentiableAt.differentiableWithinAt)
      (fun μ hμ => by
        rw [interior_Icc] at hμ
        have hμ' : μ ∈ Icc (-r₀) r₀ := Ioo_subset_Icc_self hμ
        rw [(hderiv p hp μ hμ').deriv]
        exact (hdom p hp μ hμ').2.le) x hx y hy hxy
  have key : ∀ p ∈ A, ∃ m : ℝ, m ∈ Ioo (-r₀) r₀ ∧ h (p,m) = 0 ∧
      (∀ μ ∈ Icc (-r₀) r₀, h (p,μ) = 0 → μ = m) ∧
      ∀ θ ∈ Icc (0:ℝ) 1, |h (p,θ * m)| ≤ |h (p,0)| := by
    intro p hp
    have h0 : (0:ℝ) ∈ Icc (-r₀) r₀ := ⟨by linarith,by linarith⟩
    have hl : (-r₀) ∈ Icc (-r₀) r₀ := ⟨le_rfl,by linarith⟩
    have hrr : r₀ ∈ Icc (-r₀) r₀ := ⟨by linarith,le_rfl⟩
    obtain ⟨lo,hi⟩ := abs_lt.mp (hsmall p hp)
    have gneg := growth p hp (-r₀) hl 0 h0 (by linarith)
    have gpos := growth p hp 0 h0 r₀ hrr (by linarith)
    have hcont : ContinuousOn (fun m => h (p,m)) (Icc (-r₀) r₀) := fun μ hμ =>
      (hderiv p hp μ hμ).continuousAt.continuousWithinAt
    have hzero : (0:ℝ) ∈ Icc (h (p,-r₀)) (h (p,r₀)) := ⟨by linarith,by linarith⟩
    obtain ⟨m,hm,hroot⟩ := intermediate_value_Icc (by linarith : -r₀ ≤ r₀) hcont hzero
    have hroot' : h (p,m) = 0 := hroot
    have hmIoo : m ∈ Ioo (-r₀) r₀ := by
      refine ⟨lt_of_le_of_ne hm.1 ?_,lt_of_le_of_ne hm.2 ?_⟩
      · rintro rfl
        linarith
      · rintro rfl
        linarith
    refine ⟨m,hmIoo,hroot',fun μ hμ hμ0 => (hmono p hp).injOn hμ hm (hμ0.trans hroot'.symm),?_⟩
    intro θ hθ
    have mon := (hmono p hp).monotoneOn
    rcases le_total 0 m with hm0 | hm0
    · have hθm : θ * m ∈ Icc (-r₀) r₀ :=
        ⟨by nlinarith [mul_nonneg hθ.1 hm0],by nlinarith [mul_le_mul_of_nonneg_right hθ.2 hm0,hm.2]⟩
      have h1 : h (p,0) ≤ h (p,θ * m) := mon h0 hθm (mul_nonneg hθ.1 hm0)
      have h2 : h (p,θ * m) ≤ h (p,m) := mon hθm hm (by nlinarith [mul_le_mul_of_nonneg_right hθ.2 hm0])
      rw [hroot'] at h2
      rw [abs_of_nonpos h2,abs_of_nonpos (h1.trans h2)]
      linarith
    · have hθm : θ * m ∈ Icc (-r₀) r₀ :=
        ⟨by nlinarith [mul_le_mul_of_nonneg_left hm0 hθ.1,
          mul_le_mul_of_nonneg_right hθ.2 (neg_nonneg.mpr hm0),hm.1],
          by nlinarith [mul_nonneg hθ.1 (neg_nonneg.mpr hm0)]⟩
      have h1 : h (p,θ * m) ≤ h (p,0) := mon hθm h0 (by nlinarith [mul_nonneg hθ.1 (neg_nonneg.mpr hm0)])
      have h2 : h (p,m) ≤ h (p,θ * m) :=
        mon hm hθm (by nlinarith [mul_le_mul_of_nonneg_right hθ.2 (neg_nonneg.mpr hm0)])
      rw [hroot'] at h2
      rw [abs_of_nonneg h2,abs_of_nonneg (h2.trans h1)]
      exact h1
  choose! μ₀ hμ₀ using key
  refine ⟨μ₀,hμ₀,?_⟩
  intro p hp
  have hpA : p ∈ A := interior_subset hp
  obtain ⟨hIoo,hroot,huniq,-⟩ := hμ₀ p hpA
  have hmem : μ₀ p ∈ Icc (-r₀) r₀ := Ioo_subset_Icc_self hIoo
  have hG : ContDiffAt ℝ ∞ h (p,μ₀ p) := hh.contDiffAt (hΘ.mem_nhds (hdom p hpA _ hmem).1)
  let c : ℝ := fderiv ℝ h (p,μ₀ p) ((0:P),(1:ℝ))
  have hc : 0 < c := by linarith [(hdom p hpA _ hmem).2]
  have hv : fderiv ℝ h (p,μ₀ p) ∘L ContinuousLinearMap.inr ℝ P ℝ =
      c • ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp [c]
  have hinv : (fderiv ℝ h (p,μ₀ p) ∘L ContinuousLinearMap.inr ℝ P ℝ).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · ext
      simp [hv,smul_smul,hc.ne']
    · ext
      simp [hv,smul_smul,hc.ne']
  let ψ : P → ℝ := hG.implicitFunction (by simp) hinv
  have hψ : ContDiffAt ℝ ∞ ψ p := hG.contDiffAt_implicitFunction (by simp) hinv
  have hψp : ψ p = μ₀ p := hG.implicitFunction_apply_self (by simp) hinv
  have hwide : ∀ᶠ q in 𝓝 p, ψ q ∈ Ioo (-r₀) r₀ :=
    hψ.continuousAt.eventually (isOpen_Ioo.mem_nhds (by rw [hψp]; exact hIoo))
  apply hψ.congr_of_eventuallyEq
  filter_upwards [hG.eventually_apply_implicitFunction (by simp) hinv,hwide,
    mem_interior_iff_mem_nhds.mp hp] with q hq hqw hqA
  exact ((hμ₀ q hqA).2.2.1 (ψ q) (Ioo_subset_Icc_self hqw) (hq.trans hroot)).symm

/-! ### Closeness of the spatial differential for small parameters -/

/-- Over a compact set the spatial differential of a `C∞` family is within
any tolerance of its value at parameter zero, for all small parameters. -/
theorem exists_param_fderiv_close {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ × E → F} {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) {K : Set E} (hK : IsCompact K) (hKΩ : ∀ z ∈ K, ((0:ℝ),z) ∈ Ω)
    {m : ℝ} (hm : 0 < m) :
    ∃ η > 0, ∀ τ, |τ| < η → ∀ z ∈ K, (τ,z) ∈ Ω ∧
      ‖fderiv ℝ (fun w => g (τ,w)) z - fderiv ℝ (fun w => g (0,w)) z‖ ≤ m := by
  let A : ℝ × E → (E →L[ℝ] F) := fun p => (fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hA : ContinuousOn A Ω :=
    (hg.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_comp continuousOn_const
  have hpartial : ∀ p ∈ Ω, fderiv ℝ (fun w => g (p.1,w)) p.2 = A p := by
    intro p hp
    have hd : HasFDerivAt g (fderiv ℝ g p) (p.1,p.2) :=
      ((hg.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    exact (hd.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  let zero : ℝ × E → ℝ × E := fun p => (0,p.2)
  have hzero : Continuous zero := continuous_const.prodMk continuous_snd
  let S : Set (ℝ × E) := Ω ∩ zero ⁻¹' Ω
  have hS : IsOpen S := hΩ.inter (hΩ.preimage hzero)
  have hmaps : MapsTo zero S Ω := fun p hp => hp.2
  have h₂ : ContinuousOn (fun p => ‖A p - A (zero p)‖) S :=
    ((hA.mono inter_subset_left).sub (hA.comp hzero.continuousOn hmaps)).norm
  let O : Set (ℝ × E) := S ∩ (fun p => ‖A p - A (zero p)‖) ⁻¹' Iio m
  have hO : IsOpen O := h₂.isOpen_inter_preimage hS isOpen_Iio
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ O := by
    rintro ⟨τ,z⟩ ⟨hτ,hz⟩
    have hτ0 : τ = 0 := hτ
    subst hτ0
    refine ⟨⟨hKΩ z hz,hKΩ z hz⟩,?_⟩
    change ‖A (0,z) - A (0,z)‖ < m
    rwa [sub_self,norm_zero]
  obtain ⟨u,v,hu,-,h0,hKv,hprod⟩ := generalized_tube_lemma isCompact_singleton hK hO hsub
  obtain ⟨η,hη,hball⟩ := Metric.isOpen_iff.mp hu 0 (h0 rfl)
  refine ⟨η,hη,fun τ hτ z hz => ?_⟩
  obtain ⟨hS₁,hder⟩ := hprod (show (τ,z) ∈ u ×ˢ v from
    ⟨hball (by rwa [mem_ball_zero_iff,Real.norm_eq_abs]),hKv hz⟩)
  refine ⟨hS₁.1,?_⟩
  rw [hpartial (τ,z) hS₁.1,hpartial (0,z) (hKΩ z hz)]
  exact (show ‖A (τ,z) - A (0,z)‖ < m from hder).le

/-! ### The level-matching family -/

/-- **Local level-matching family.** -/
theorem exists_level_matching_family {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {W : ℝ × E → ℝ} (hWc : Continuous W) {Ω : Set (ℝ × E)}
    (hΩ : IsOpen Ω) (hW : ContDiffOn ℝ ∞ W Ω) {K : Set E} (hK : IsCompact K) {κ κ₁ τ₀ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ : κ < κ₁)
    (hreg : ∀ z ∈ K, -κ₁ ≤ W (τ₀,z) → (τ₀,z) ∈ Ω ∧ fderiv ℝ (fun y => W (τ₀,y)) z ≠ 0)
    (hside : ∀ p ∈ Ω, p.2 ∈ K ↔ W p ≤ 0) :
    ∃ δ > 0, ∃ N : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun p : ℝ × E => N p.1 p.2) ∧
      ∀ τ, |τ - τ₀| < δ → N τ '' K = K ∧
        (∀ z ∈ K, -κ ≤ W (τ₀,z) → W (τ,N τ z) = W (τ₀,z)) ∧
        (∀ y ∈ K, -κ ≤ W (τ,y) → W (τ₀,(N τ).symm y) = W (τ,y)) := by
  classical
  let a : E → ℝ := fun z => W (τ₀,z)
  have hac : Continuous a := hWc.comp (continuous_const.prodMk continuous_id)
  let Ω₀ : Set E := {z | (τ₀,z) ∈ Ω}
  have hΩ₀ : IsOpen Ω₀ := hΩ.preimage (continuous_const.prodMk continuous_id)
  have ha : ContDiffOn ℝ ∞ a Ω₀ :=
    hW.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => hz)
  have hda : ContDiffOn ℝ ∞ (fderiv ℝ a) Ω₀ := ha.fderiv_of_isOpen hΩ₀ (by simp)
  let O₀ : Set E := Ω₀ ∩ (fderiv ℝ a) ⁻¹' {0}ᶜ
  have hO₀ : IsOpen O₀ := hda.continuousOn.isOpen_inter_preimage hΩ₀ isOpen_compl_singleton
  -- the normalized gradient
  let G : E → E := fun z => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ a z)
  have hG : ContDiffOn ℝ ∞ G O₀ :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn (hda.mono inter_subset_left)
  have hG0 : ∀ z ∈ O₀, G z ≠ 0 := fun z hz h0 =>
    hz.2 ((LinearIsometryEquiv.map_eq_zero_iff _).mp h0)
  let ν : E → E := fun z => (‖G z‖^2)⁻¹ • G z
  have hν : ContDiffOn ℝ ∞ ν O₀ :=
    ((hG.norm_sq ℝ).inv (fun z hz => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hG0 z hz)))).smul hG
  have haν : ∀ z ∈ O₀, fderiv ℝ a z (ν z) = 1 := by
    intro z hz
    have h1 : fderiv ℝ a z (G z) = ‖G z‖^2 := by
      have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := G z) (y := fderiv ℝ a z)
      rw [← real_inner_self_eq_norm_sq]
      exact this.symm
    change fderiv ℝ a z ((‖G z‖^2)⁻¹ • G z) = 1
    rw [map_smul,h1,smul_eq_mul,inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hG0 z hz)))]
  -- the shallow part of `K` and the cutoff
  let S₁ : Set E := K ∩ a ⁻¹' Ici (-κ₁)
  have hS₁ : IsCompact S₁ := hK.inter_right (isClosed_Ici.preimage hac)
  have hS₁O : S₁ ⊆ O₀ := fun z hz => ⟨(hreg z hz.1 hz.2).1,(hreg z hz.1 hz.2).2⟩
  obtain ⟨ρ,hρ,hρsub⟩ := hS₁.exists_cthickening_subset_open hO₀ hS₁O
  let C' : Set E := cthickening (ρ/2) S₁
  have hC' : IsCompact C' := hS₁.cthickening
  have hC'O : C' ⊆ O₀ := (cthickening_mono (by linarith) _).trans hρsub
  have hS₁int : S₁ ⊆ interior C' :=
    (self_subset_thickening (half_pos hρ) _).trans
      (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening)
  obtain ⟨χ,hχone,hχout,hχrange⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ,E)
    (n := ⊤) hS₁.isClosed hS₁int
  have hχs : ContDiff ℝ ∞ (fun z => χ z) := χ.contMDiff.contDiff
  obtain ⟨U₁,hU₁open,hS₁U₁,hU₁one⟩ := mem_nhdsSet_iff_exists.mp hχone
  have hχ1 : ∀ z ∈ U₁, χ z = 1 := fun z hz => hU₁one hz
  have hκ₃ : ∃ κ₃ > 0, ∀ z ∈ C', z ∉ U₁ → κ₃ ≤ |a z| := by
    have hcomp : IsCompact (C' \ U₁) := hC'.diff hU₁open
    rcases (C' \ U₁).eq_empty_or_nonempty with he | hne
    · refine ⟨1,one_pos,fun z hz hzn => ?_⟩
      have : z ∈ C' \ U₁ := ⟨hz,hzn⟩
      rw [he] at this
      exact absurd this (notMem_empty z)
    · obtain ⟨z₀,hz₀,hmin⟩ := hcomp.exists_isMinOn hne hac.abs.continuousOn
      refine ⟨|a z₀|,abs_pos.mpr ?_,fun z hz hzn => hmin ⟨hz,hzn⟩⟩
      intro h0
      apply hz₀.2
      apply hS₁U₁
      have hKz : z₀ ∈ K := (hside (τ₀,z₀) (hC'O hz₀.1).1).mpr (le_of_eq h0)
      refine ⟨hKz,?_⟩
      change -κ₁ ≤ a z₀
      rw [h0]
      linarith
  obtain ⟨κ₃,hκ₃pos,hκ₃⟩ := hκ₃
  -- the equation for the displacement
  let inner : (ℝ × E) × ℝ → ℝ × E := fun q => (τ₀ + q.1.1,q.1.2 + q.2 • ν q.1.2)
  let h : (ℝ × E) × ℝ → ℝ := fun q => W (inner q) - a q.1.2
  let S : Set ((ℝ × E) × ℝ) := {q | q.1.2 ∈ O₀}
  have hSopen : IsOpen S := hO₀.preimage (continuous_snd.comp continuous_fst)
  have hinner : ContDiffOn ℝ ∞ inner S :=
    (contDiffOn_const.add contDiff_fst.fst.contDiffOn).prodMk
      (contDiff_fst.snd.contDiffOn.add
        (contDiff_snd.contDiffOn.smul (hν.comp contDiff_fst.snd.contDiffOn (fun q hq => hq))))
  let Θ : Set ((ℝ × E) × ℝ) := S ∩ inner ⁻¹' Ω
  have hΘ : IsOpen Θ := hinner.continuousOn.isOpen_inter_preimage hSopen hΩ
  have hh : ContDiffOn ℝ ∞ h Θ :=
    (hW.comp (hinner.mono inter_subset_left) (fun q hq => hq.2)).sub
      (ha.comp contDiff_fst.snd.contDiffOn (fun q hq => hq.1.1))
  have hbase : ∀ z ∈ O₀, (((0:ℝ),z),(0:ℝ)) ∈ Θ ∧
      fderiv ℝ h (((0:ℝ),z),(0:ℝ)) ((0:ℝ × E),(1:ℝ)) = 1 := by
    intro z hz
    have hq : (((0:ℝ),z),(0:ℝ)) ∈ Θ := by
      refine ⟨hz,?_⟩
      change (τ₀ + 0,z + (0:ℝ) • ν z) ∈ Ω
      rw [add_zero,zero_smul,add_zero]
      exact hz.1
    refine ⟨hq,?_⟩
    have hf : HasFDerivAt h (fderiv ℝ h (((0:ℝ),z),(0:ℝ))) (((0:ℝ),z),(0:ℝ)) :=
      ((hh.contDiffAt (hΘ.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have d1 : HasDerivAt (fun m : ℝ => h (((0:ℝ),z),m))
        (fderiv ℝ h (((0:ℝ),z),(0:ℝ)) ((0:ℝ × E),(1:ℝ))) 0 :=
      hf.comp_hasDerivAt (0:ℝ) ((hasDerivAt_const (0:ℝ) ((0:ℝ),z)).prodMk (hasDerivAt_id (0:ℝ)))
    have hline : HasDerivAt (fun m : ℝ => z + m • ν z) (ν z) 0 := by
      simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const (ν z)).const_add z
    have had : HasFDerivAt a (fderiv ℝ a z) (z + (0:ℝ) • ν z) := by
      rw [zero_smul,add_zero]
      exact ((ha.contDiffAt (hΩ₀.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt
    have d2 : HasDerivAt (fun m : ℝ => h (((0:ℝ),z),m)) (fderiv ℝ a z (ν z)) 0 := by
      have hcomp := (had.comp_hasDerivAt (0:ℝ) hline).sub_const (a z)
      have hfun : (fun m : ℝ => h (((0:ℝ),z),m)) = fun m : ℝ => (a ∘ fun m : ℝ => z + m • ν z) m - a z := by
        funext m
        change W (τ₀ + 0,z + m • ν z) - a z = W (τ₀,z + m • ν z) - a z
        rw [add_zero]
      rw [hfun]
      exact hcomp
    rw [d1.unique d2,haν z hz]
  -- uniform interval of monotonicity
  let dμ : (ℝ × E) × ℝ → ℝ := fun q => fderiv ℝ h q ((0:ℝ × E),(1:ℝ))
  have hdμ : ContinuousOn dμ Θ :=
    (hh.continuousOn_fderiv_of_isOpen hΘ (by simp)).clm_apply continuousOn_const
  let Θ₁ : Set ((ℝ × E) × ℝ) := Θ ∩ dμ ⁻¹' Ioi (1/2)
  have hΘ₁ : IsOpen Θ₁ := hdμ.isOpen_inter_preimage hΘ isOpen_Ioi
  have hsubΘ : (({0} : Set ℝ) ×ˢ C') ×ˢ ({0} : Set ℝ) ⊆ Θ₁ := by
    rintro ⟨⟨σ,z⟩,μ⟩ ⟨⟨hσ,hz⟩,hμ⟩
    have hσ0 : σ = 0 := hσ
    have hμ0 : μ = 0 := hμ
    subst hσ0 hμ0
    obtain ⟨hq,hd⟩ := hbase z (hC'O hz)
    refine ⟨hq,?_⟩
    change (1:ℝ)/2 < fderiv ℝ h (((0:ℝ),z),(0:ℝ)) ((0:ℝ × E),(1:ℝ))
    rw [hd]
    norm_num
  obtain ⟨u,v,hu,hv,hsu,h0v,huv⟩ := generalized_tube_lemma
    (isCompact_singleton.prod hC') isCompact_singleton hΘ₁ hsubΘ
  obtain ⟨u₁,u₂,hu₁,hu₂,h0u₁,hCu₂,hu12⟩ := generalized_tube_lemma isCompact_singleton hC' hu hsu
  obtain ⟨r,hr,hrball⟩ := Metric.isOpen_iff.mp hv 0 (h0v rfl)
  obtain ⟨σ₀,hσ₀,hσball⟩ := Metric.isOpen_iff.mp hu₁ 0 (h0u₁ rfl)
  obtain ⟨ρ₂,hρ₂,hρ₂sub⟩ := hC'.exists_cthickening_subset_open hu₂ hCu₂
  let C₂ : Set E := cthickening ρ₂ C'
  have hC₂ : IsCompact C₂ := hC'.cthickening
  let U₂ : Set E := thickening ρ₂ C'
  have hU₂C₂ : U₂ ⊆ C₂ := thickening_subset_cthickening _ _
  have hC'U₂ : C' ⊆ U₂ := self_subset_thickening hρ₂ _
  have hdomain : ∀ σ, |σ| < σ₀ → ∀ z ∈ C₂, ∀ μ ∈ Icc (-(r/2)) (r/2),
      ((σ,z),μ) ∈ Θ ∧ 1/2 < fderiv ℝ h ((σ,z),μ) ((0:ℝ × E),(1:ℝ)) := by
    intro σ hσ z hz μ hμ
    have hmem : ((σ,z),μ) ∈ Θ₁ := huv ⟨hu12 ⟨hσball (by rwa [mem_ball_zero_iff,Real.norm_eq_abs]),
      hρ₂sub hz⟩,hrball (by
        rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_lt]
        constructor <;> linarith [hμ.1,hμ.2])⟩
    exact ⟨hmem.1,hmem.2⟩
  have hC₂O : C₂ ⊆ O₀ := fun z hz =>
    (hdomain 0 (by rw [abs_zero]; exact hσ₀) z hz 0 ⟨by linarith,by linarith⟩).1.1
  -- closeness of values for small parameters
  have hε : 0 < min (r/2/4) (min κ₃ (κ₁ - κ)) :=
    lt_min (by positivity) (lt_min hκ₃pos (by linarith))
  obtain ⟨η,hη,hval⟩ := LevelStep.exists_param_value_close
    (g := fun p : ℝ × E => W (τ₀ + p.1,p.2))
    (hWc.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)) (hC₂.union hK) hε
  have hval' : ∀ σ, |σ| < η → ∀ z ∈ C₂ ∪ K,
      |W (τ₀ + σ,z) - a z| < min (r/2/4) (min κ₃ (κ₁ - κ)) := by
    intro σ hσ z hz
    have := hval σ hσ z hz
    simpa only [add_zero] using this
  have hσ₁ : 0 < min σ₀ η := lt_min hσ₀ hη
  let A : Set (ℝ × E) := Ioo (-(min σ₀ η)) (min σ₀ η) ×ˢ C₂
  have hAσ : ∀ p ∈ A, |p.1| < σ₀ ∧ |p.1| < η := fun p hp =>
    ⟨(abs_lt.mpr hp.1).trans_le (min_le_left _ _),(abs_lt.mpr hp.1).trans_le (min_le_right _ _)⟩
  have hh0 : ∀ σ z, h ((σ,z),0) = W (τ₀ + σ,z) - a z := by
    intro σ z
    change W (τ₀ + σ,z + (0:ℝ) • ν z) - a z = _
    rw [zero_smul,add_zero]
  obtain ⟨μ₀,hroot,hμsmooth⟩ := exists_smooth_root hΘ hh (A := A) (r₀ := r/2) (by positivity)
    (fun p hp μ hμ => hdomain p.1 (hAσ p hp).1 p.2 hp.2 μ hμ)
    (fun p hp => by
      have hlt := hval' p.1 (hAσ p hp).2 p.2 (Or.inl hp.2)
      rw [show h (p,0) = W (τ₀ + p.1,p.2) - a p.2 from hh0 p.1 p.2]
      exact hlt.trans_le (min_le_left _ _))
  have hintA : Ioo (-(min σ₀ η)) (min σ₀ η) ×ˢ U₂ ⊆ interior A :=
    interior_maximal (prod_mono_right hU₂C₂) (isOpen_Ioo.prod isOpen_thickening)
  -- the displacement
  let Dev : ℝ × E → E := fun p => χ p.2 • (μ₀ p • ν p.2)
  have hχ0 : ∀ z, z ∉ C' → χ z = 0 := fun z hz => hχout z hz
  have hDev : ∀ p : ℝ × E, |p.1| < min σ₀ η → ContDiffAt ℝ ∞ Dev p := by
    intro p hp
    by_cases hz : p.2 ∈ U₂
    · have hpA : p ∈ interior A := hintA ⟨abs_lt.mp hp,hz⟩
      have hνp : ContDiffAt ℝ ∞ ν p.2 := hν.contDiffAt (hO₀.mem_nhds (hC₂O (hU₂C₂ hz)))
      exact (hχs.contDiffAt.comp p contDiffAt_snd).smul
        ((hμsmooth p hpA).smul (hνp.comp p contDiffAt_snd))
    · have hzC : p.2 ∉ C' := fun h => hz (hC'U₂ h)
      apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      filter_upwards [continuousAt_snd.eventually (hC'.isClosed.isOpen_compl.mem_nhds hzC)]
        with q hq
      change χ q.2 • (μ₀ q • ν q.2) = 0
      rw [hχ0 q.2 hq,zero_smul]
  have hDev0 : ∀ z, Dev ((0:ℝ),z) = 0 := by
    intro z
    by_cases hz : z ∈ C₂
    · have hp : ((0:ℝ),z) ∈ A := ⟨⟨by linarith,hσ₁⟩,hz⟩
      have h0 : h (((0:ℝ),z),0) = 0 := by
        rw [hh0]
        change W (τ₀ + 0,z) - W (τ₀,z) = 0
        rw [add_zero,sub_self]
      have := (hroot _ hp).2.2.1 0 ⟨by linarith,by linarith⟩ h0
      change χ z • (μ₀ ((0:ℝ),z) • ν z) = 0
      rw [← this,zero_smul,smul_zero]
    · change χ z • (μ₀ ((0:ℝ),z) • ν z) = 0
      rw [hχ0 z (fun h => hz (hU₂C₂ (hC'U₂ h))),zero_smul]
  have hDevOn : ContDiffOn ℝ ∞ Dev (Ioo (-(min σ₀ η)) (min σ₀ η) ×ˢ (univ : Set E)) :=
    fun p hp => (hDev p (abs_lt.mpr hp.1)).contDiffWithinAt
  obtain ⟨η₂,hη₂,hclose⟩ := exists_param_fderiv_close (isOpen_Ioo.prod isOpen_univ) hDevOn hC'
    (fun z _ => ⟨⟨by linarith,hσ₁⟩,trivial⟩) (m := 1/2) (by norm_num)
  have hzeroFun : (fun w : E => Dev ((0:ℝ),w)) = fun _ => (0:E) := funext hDev0
  have hσ₂ : 0 < min (min σ₀ η) η₂ := lt_min hσ₁ hη₂
  have hbound : ∀ σ, |σ| < min (min σ₀ η) η₂ → ∀ z, ‖fderiv ℝ (fun w => Dev (σ,w)) z‖ ≤ 1/2 := by
    intro σ hσ z
    have hz0 : fderiv ℝ (fun _ : E => (0:E)) z = 0 := (hasFDerivAt_const (0:E) z).fderiv
    by_cases hz : z ∈ C'
    · have := (hclose σ (hσ.trans_le (min_le_right _ _)) z hz).2
      rwa [hzeroFun,hz0,sub_zero] at this
    · have hev : (fun w => Dev (σ,w)) =ᶠ[𝓝 z] fun _ => (0:E) := by
        filter_upwards [hC'.isClosed.isOpen_compl.mem_nhds hz] with w hw
        change χ w • (μ₀ (σ,w) • ν w) = 0
        rw [hχ0 w hw,zero_smul]
      rw [hev.fderiv_eq,hz0,norm_zero]
      norm_num
  have hslice : ∀ σ, |σ| < min (min σ₀ η) η₂ → ContDiff ℝ ∞ (fun w => Dev (σ,w)) := by
    intro σ hσ
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (hDev (σ,z) (hσ.trans_le (min_le_left _ _))).comp z
      (contDiffAt_const.prodMk contDiffAt_id)
  let c : ℝ≥0 := ⟨1/2,by norm_num⟩
  have hc : c < 1 := by
    rw [← NNReal.coe_lt_coe]
    change (1:ℝ)/2 < 1
    norm_num
  have hLip : ∀ σ, |σ| < min (min σ₀ η) η₂ → LipschitzWith c (fun w => Dev (σ,w)) := by
    intro σ hσ
    apply lipschitzWith_of_nnnorm_fderiv_le ((hslice σ hσ).differentiable (by simp))
    intro z
    rw [← NNReal.coe_le_coe]
    exact hbound σ hσ z
  -- the global family
  let cl : ℝ → ℝ := fun τ => CutChain.clamp (min (min σ₀ η) η₂) (τ - τ₀)
  have hcl : ∀ τ, |cl τ| < min (min σ₀ η) η₂ := fun τ => CutChain.abs_clamp_lt hσ₂ _
  let gmap : ℝ → E → E := fun τ z => z + Dev (cl τ,z)
  have hjoint : ContDiff ℝ ∞ (fun p : ℝ × E => gmap p.1 p.2) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    have hin : ContDiffAt ℝ ∞ (fun q : ℝ × E => (cl q.1,q.2)) p :=
      (((CutChain.contDiff_clamp _).comp (contDiff_fst.sub contDiff_const)).prodMk
        contDiff_snd).contDiffAt
    have hcompDev : ContDiffAt ℝ ∞ (fun q : ℝ × E => Dev (cl q.1,q.2)) p :=
      ContDiffAt.comp (g := Dev) (f := fun q : ℝ × E => (cl q.1,q.2)) p
        (hDev (cl p.1,p.2) ((hcl p.1).trans_le (min_le_left _ _))) hin
    exact contDiffAt_snd.add hcompDev
  have hsm : ∀ τ, ContDiff ℝ ∞ (gmap τ) := fun τ =>
    hjoint.comp (contDiff_const.prodMk contDiff_id)
  have hdev : ∀ τ, LipschitzWith c (fun z => gmap τ z - z) := by
    intro τ
    have hfun : (fun z => gmap τ z - z) = fun w => Dev (cl τ,w) :=
      funext fun z => add_sub_cancel_left _ _
    rw [hfun]
    exact hLip (cl τ) (hcl τ)
  refine ⟨min (min σ₀ η) η₂/2,by positivity,
    fun τ => perturbationDiffeomorph (gmap τ) hc (hdev τ) (hsm τ),hjoint,?_⟩
  intro τ hτ
  have hclτ : cl τ = τ - τ₀ := CutChain.clamp_of_abs_le hσ₂ hτ.le
  have hσlt : |τ - τ₀| < min (min σ₀ η) η₂ := by linarith
  have hσ1 : |τ - τ₀| < min σ₀ η := hσlt.trans_le (min_le_left _ _)
  have hτeq : τ₀ + (τ - τ₀) = τ := by ring
  have hNapp : ∀ z, perturbationDiffeomorph (gmap τ) hc (hdev τ) (hsm τ) z =
      z + χ z • (μ₀ (τ - τ₀,z) • ν z) := by
    intro z
    change z + Dev (cl τ,z) = _
    rw [hclτ]
  have hpA : ∀ z ∈ C₂, ((τ - τ₀,z) : ℝ × E) ∈ A := fun z hz => ⟨abs_lt.mp hσ1,hz⟩
  -- exact matching where the cutoff is one
  have hexact : ∀ z ∈ C₂, χ z = 1 →
      W (τ,perturbationDiffeomorph (gmap τ) hc (hdev τ) (hsm τ) z) = a z := by
    intro z hz hone
    have hr0 := (hroot _ (hpA z hz)).2.1
    rw [hNapp,hone,one_smul]
    have : W (τ₀ + (τ - τ₀),z + μ₀ (τ - τ₀,z) • ν z) - a z = 0 := hr0
    rw [hτeq] at this
    linarith
  -- closeness everywhere on `C₂ ∪ K`
  have hnear : ∀ z ∈ C₂ ∪ K,
      |W (τ,perturbationDiffeomorph (gmap τ) hc (hdev τ) (hsm τ) z) - a z| <
        min (r/2/4) (min κ₃ (κ₁ - κ)) := by
    intro z hz
    have hbase' := hval' (τ - τ₀) (hσ1.trans_le (min_le_right _ _)) z hz
    rw [hτeq] at hbase'
    by_cases hzC : z ∈ C'
    · have hz₂ : z ∈ C₂ := hU₂C₂ (hC'U₂ hzC)
      have hint := (hroot _ (hpA z hz₂)).2.2.2 (χ z) (hχrange z)
      have e1 : h ((τ - τ₀,z),χ z * μ₀ (τ - τ₀,z)) =
          W (τ,perturbationDiffeomorph (gmap τ) hc (hdev τ) (hsm τ) z) - a z := by
        rw [hNapp,smul_smul]
        change W (τ₀ + (τ - τ₀),z + (χ z * μ₀ (τ - τ₀,z)) • ν z) - a z = _
        rw [hτeq]
      have e2 : h ((τ - τ₀,z),0) = W (τ,z) - a z := by
        rw [hh0,hτeq]
      rw [e1,e2] at hint
      exact hint.trans_lt hbase'
    · rw [hNapp,hχ0 z hzC,zero_smul,add_zero]
      exact hbase'
  -- membership in `Ω` of the moved points
  have hΩmoved : ∀ z ∈ C', (τ,perturbationDiffeomorph (gmap τ) hc (hdev τ) (hsm τ) z) ∈ Ω := by
    intro z hzC
    have hz₂ : z ∈ C₂ := hU₂C₂ (hC'U₂ hzC)
    obtain ⟨hIoo,-,-,-⟩ := hroot _ (hpA z hz₂)
    obtain ⟨h0,h1⟩ := hχrange z
    have hθ : χ z * μ₀ (τ - τ₀,z) ∈ Icc (-(r/2)) (r/2) := by
      rcases le_total 0 (μ₀ (τ - τ₀,z)) with hm | hm
      · exact ⟨by nlinarith [mul_nonneg h0 hm],
          by nlinarith [mul_le_mul_of_nonneg_right h1 hm,hIoo.2]⟩
      · exact ⟨by nlinarith [mul_le_mul_of_nonneg_right h1 (neg_nonneg.mpr hm),hIoo.1],
          by nlinarith [mul_nonneg h0 (neg_nonneg.mpr hm)]⟩
    have hmem := (hdomain (τ - τ₀) (hσ1.trans_le (min_le_left _ _)) z hz₂ _ hθ).1.2
    have hmem' : (τ₀ + (τ - τ₀),z + (χ z * μ₀ (τ - τ₀,z)) • ν z) ∈ Ω := hmem
    rw [hτeq] at hmem'
    rw [hNapp,smul_smul]
    exact hmem'
  -- the family preserves `K`
  have hKiff : ∀ z, z ∈ K ↔ perturbationDiffeomorph (gmap τ) hc (hdev τ) (hsm τ) z ∈ K := by
    intro z
    by_cases hzC : z ∈ C'
    · have hz₂ : z ∈ C₂ := hU₂C₂ (hC'U₂ hzC)
      have s1 := hside (τ₀,z) (hC'O hzC).1
      have s2 := hside _ (hΩmoved z hzC)
      change z ∈ K ↔ a z ≤ 0 at s1
      change _ ∈ K ↔ W (τ,_) ≤ 0 at s2
      rw [s1,s2]
      by_cases hzU : z ∈ U₁
      · rw [hexact z hz₂ (hχ1 z hzU)]
      · have hbig := hκ₃ z hzC hzU
        have hlt := (hnear z (Or.inl hz₂)).trans_le
          ((min_le_right _ _).trans (min_le_left _ _))
        obtain ⟨lo,hi⟩ := abs_lt.mp hlt
        rcases le_or_gt 0 (a z) with hpos | hneg
        · rw [abs_of_nonneg hpos] at hbig
          exact ⟨fun h => by linarith,fun h => by linarith⟩
        · rw [abs_of_neg hneg] at hbig
          exact ⟨fun _ => by linarith,fun _ => hneg.le⟩
    · rw [hNapp,hχ0 z hzC,zero_smul,add_zero]
  have himage : perturbationDiffeomorph (gmap τ) hc (hdev τ) (hsm τ) '' K = K := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (hKiff z).mp hz
    · intro hy
      refine ⟨(perturbationDiffeomorph (gmap τ) hc (hdev τ) (hsm τ)).symm y,?_,
        (perturbationDiffeomorph (gmap τ) hc (hdev τ) (hsm τ)).apply_symm_apply y⟩
      apply (hKiff _).mpr
      rwa [(perturbationDiffeomorph (gmap τ) hc (hdev τ) (hsm τ)).apply_symm_apply y]
  have hshallow : ∀ z ∈ K, -κ₁ ≤ a z → z ∈ C₂ ∧ χ z = 1 := by
    intro z hz hdepth
    have hzS : z ∈ S₁ := ⟨hz,hdepth⟩
    exact ⟨hU₂C₂ (hC'U₂ (interior_subset (hS₁int hzS))),hχ1 z (hS₁U₁ hzS)⟩
  refine ⟨himage,?_,?_⟩
  · intro z hz hdepth
    obtain ⟨hz₂,hone⟩ := hshallow z hz (by change -κ₁ ≤ W (τ₀,z); linarith)
    exact hexact z hz₂ hone
  · intro y hy hdepth
    have hzK : (perturbationDiffeomorph (gmap τ) hc (hdev τ) (hsm τ)).symm y ∈ K := by
      apply (hKiff _).mpr
      rwa [(perturbationDiffeomorph (gmap τ) hc (hdev τ) (hsm τ)).apply_symm_apply y]
    have happ := (perturbationDiffeomorph (gmap τ) hc (hdev τ) (hsm τ)).apply_symm_apply y
    have hdeep : -κ₁ ≤ a ((perturbationDiffeomorph (gmap τ) hc (hdev τ) (hsm τ)).symm y) := by
      by_contra hnot
      rw [not_le] at hnot
      have hlt := (hnear _ (Or.inr hzK)).trans_le
        ((min_le_right _ _).trans (min_le_right _ _))
      rw [happ] at hlt
      obtain ⟨lo,hi⟩ := abs_lt.mp hlt
      linarith
    obtain ⟨hz₂,hone⟩ := hshallow _ hzK hdeep
    have := hexact _ hz₂ hone
    rw [happ] at this
    exact this.symm

end ExtendibilityPaper.SectionNine.StandardMerging.CutUndo

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutUndo.exists_smooth_root,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutUndo.exists_param_fderiv_close,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutUndo.exists_level_matching_family] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
