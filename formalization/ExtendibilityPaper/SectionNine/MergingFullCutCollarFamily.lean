import ExtendibilityPaper.SectionNine.MergingWholeTrenchDiskSoft

/-!
# A parameter family of regular-level steps

One reference function `f` with compact regular zero level, and target
functions `g (τ,·)` depending on a real parameter `τ` in an open set `I`,
each satisfying the hypotheses of one regular-level step over the same tube.

* The crossing height of the fibers is, near every level point and every
  parameter, the restriction of one function which is `C∞` in the parameter
  and the ambient point together. This is the implicit function theorem in
  the variables `(τ,x,t)`; uniqueness of the crossing on each fiber identifies
  the local roots with the heights.
* The time-one maps of the steps therefore form a map which is `C∞` on
  `I × E`.
* A `C∞` family which is the reference function at parameter zero is within
  any tolerance of it, in value and in spatial differential, over a compact
  set for all small parameters. This is compactness only.

No isotopy, height or collar is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff InnerProductSpace Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.LevelStep
open Geometry Geometry.SmoothLevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The time-one map carries the reference level into the zero set of the
target function. -/
theorem isotopy_one_level_zero {f g : E → ℝ} {r ρ : ℝ} (D : Data f g r ρ) {x : E}
    (hx : f x = 0) : g (isotopy D 1 x) = 0 := by
  have h := isotopy_one_offset D ⟨x,hx⟩ (t := 0) (by simpa using D.hr)
  simp only [zero_smul,add_zero,SmoothNormalReparametrization.reparametrize_zero] at h
  rw [h]
  exact height_spec D ⟨x,hx⟩

section Family
variable {f : E → ℝ} {g : ℝ × E → ℝ} {r ρ : ℝ} {I : Set ℝ}
  (D : ∀ τ ∈ I, Data f (fun x => g (τ,x)) r ρ)

/-- Near every parameter and level point the crossing heights of all nearby
parameters are the values of one jointly `C∞` function. -/
theorem exists_joint_smooth_height {τ₀ : ℝ} (hτ₀ : τ₀ ∈ I) (x : {x : E // f x = 0})
    (joint : ContDiffAt ℝ ∞ g (τ₀,x.val + (height (D τ₀ hτ₀) x).val • normal f x.val)) :
    ∃ ψ : ℝ × E → ℝ, ContDiffAt ℝ ∞ ψ (τ₀,x.val) ∧
      ∀ᶠ p in 𝓝 (τ₀,x.val), ∀ (hτ : p.1 ∈ I) (hy : f p.2 = 0),
        (height (D p.1 hτ) ⟨p.2,hy⟩).val = ψ p := by
  have D₀ := D τ₀ hτ₀
  let t : ℝ := (height (D τ₀ hτ₀) x).val
  have ht : |t| < r := abs_height_lt (D τ₀ hτ₀) x
  let G : (ℝ × E) × ℝ → ℝ := fun q => g (q.1.1,q.1.2 + q.2 • normal f q.1.2)
  have hn : ContDiffAt ℝ ∞ (normal f) x.val :=
    contDiffAt_normal D₀.smooth (D₀.regular x.val x.property)
  have hinner : ContDiffAt ℝ ∞ (fun q : (ℝ × E) × ℝ => (q.1.1,q.1.2 + q.2 • normal f q.1.2))
      ((τ₀,x.val),t) :=
    contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.add
      (contDiffAt_snd.smul (hn.comp ((τ₀,x.val),t) contDiffAt_fst.snd)))
  have hG : ContDiffAt ℝ ∞ G ((τ₀,x.val),t) := joint.comp ((τ₀,x.val),t) hinner
  have hz : G ((τ₀,x.val),t) = 0 := height_spec (D τ₀ hτ₀) x
  let c : ℝ := fderiv ℝ (fun y => g (τ₀,y)) (x.val + t • normal f x.val) (normal f x.val)
  have hc : 0 < c := D₀.mono x.val x.property t ht
  have hv : fderiv ℝ G ((τ₀,x.val),t) ∘L ContinuousLinearMap.inr ℝ (ℝ × E) ℝ =
      c • ContinuousLinearMap.id ℝ ℝ := by
    have hcomp := (hG.differentiableAt (by simp)).hasFDerivAt.comp t
      ((hasFDerivAt_const (τ₀,x.val) t).prodMk (hasFDerivAt_id t))
    have hscalar := hasDerivAt_fiber D₀ x.property ht
    have he := hcomp.unique hscalar.hasFDerivAt
    convert he using 1
    · ext
      simp
    · ext
      simp [c,mul_comm]
  have hinv : (fderiv ℝ G ((τ₀,x.val),t) ∘L ContinuousLinearMap.inr ℝ (ℝ × E) ℝ).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · ext
      simp [hv,smul_smul,hc.ne']
    · ext
      simp [hv,smul_smul,hc.ne']
  let ψ : ℝ × E → ℝ := hG.implicitFunction (by simp) hinv
  have hψ : ContDiffAt ℝ ∞ ψ (τ₀,x.val) := hG.contDiffAt_implicitFunction (by simp) hinv
  have hψx : ψ (τ₀,x.val) = t := hG.implicitFunction_apply_self (by simp) hinv
  refine ⟨ψ,hψ,?_⟩
  have hwide : ∀ᶠ p in 𝓝 (τ₀,x.val), ψ p ∈ Ioo (-r) r :=
    hψ.continuousAt.eventually (isOpen_Ioo.mem_nhds (by rw [hψx]; exact abs_lt.mp ht))
  filter_upwards [hG.eventually_apply_implicitFunction (by simp) hinv,hwide] with p hp hpt
  intro hτ hy
  exact height_unique (D p.1 hτ) ⟨p.2,hy⟩ (abs_lt.mpr hpt) (hp.trans hz)

open Classical in
/-- The time-one maps of all the steps. Parameters outside `I` are sent to
the identity; nothing is claimed there. -/
def familyMap (p : ℝ × E) : E :=
  if h : p.1 ∈ I then isotopy (D p.1 h) 1 p.2 else p.2

theorem familyMap_of_mem {τ : ℝ} (hτ : τ ∈ I) (z : E) :
    familyMap D (τ,z) = isotopy (D τ hτ) 1 z := by
  simp only [familyMap,hτ,↓reduceDIte]

/-- **Joint smoothness.** The time-one maps depend smoothly on the parameter
and the point together. -/
theorem contDiffOn_familyMap (hI : IsOpen I)
    (joint : ∀ τ ∈ I, ∀ x, f x = 0 → ∀ t, |t| < r → ContDiffAt ℝ ∞ g (τ,x + t • normal f x)) :
    ContDiffOn ℝ ∞ (familyMap D) (I ×ˢ univ) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have hτ₀ : p.1 ∈ I := hp.1
  have D₀ := D p.1 hτ₀
  have hIev : ∀ᶠ q : ℝ × E in 𝓝 p, q.1 ∈ I := continuousAt_fst.eventually (hI.mem_nhds hτ₀)
  by_cases hz : p.2 ∈ thickening r {x | f x = 0}
  · let C := nearestNormalCoordinates D₀.compact r
    have hs := nearestNormalCoordinates_spec D₀.smooth D₀.compact D₀.regular hz
    have hc : ContDiffAt ℝ ∞ C p.2 :=
      (contDiffOn_nearestNormalCoordinates D₀.smooth D₀.compact D₀.regular D₀.tube
        D₀.curv).contDiffAt (isOpen_thickening.mem_nhds hz)
    let x₀ : {x : E // f x = 0} := ⟨(C p.2).1,hs.1⟩
    obtain ⟨ψ,hψ,hψe⟩ := exists_joint_smooth_height D hτ₀ x₀
      (joint p.1 hτ₀ x₀.val x₀.property _ (abs_height_lt (D p.1 hτ₀) x₀))
    have hcc : ContDiffAt ℝ ∞ (fun q : ℝ × E => C q.2) p := hc.comp p contDiffAt_snd
    have hpair : ContDiffAt ℝ ∞ (fun q : ℝ × E => (q.1,(C q.2).1)) p :=
      contDiffAt_fst.prodMk hcc.fst
    have hheight : ContDiffAt ℝ ∞ (fun q : ℝ × E => ψ (q.1,(C q.2).1)) p := hψ.comp p hpair
    have hn0 : ContDiffAt ℝ ∞ (normal f) (C p.2).1 :=
      contDiffAt_normal D₀.smooth (D₀.regular _ hs.1)
    have hn : ContDiffAt ℝ ∞ (fun q : ℝ × E => normal f (C q.2).1) p := by
      simpa only [Function.comp_def] using (ContDiffAt.comp p hn0 hcc.fst)
    have hformula : ContDiffAt ℝ ∞ (fun q : ℝ × E =>
        (C q.2).1 + SmoothNormalReparametrization.reparametrize (half_pos D₀.hr)
          (ψ (q.1,(C q.2).1)) (C q.2).2 • normal f (C q.2).1) p :=
      hcc.fst.add (((SmoothNormalReparametrization.contDiff_reparametrize
        (half_pos D₀.hr)).contDiffAt.comp p (hheight.prodMk hcc.snd)).smul hn)
    apply hformula.congr_of_eventuallyEq
    have he : ∀ᶠ q : ℝ × E in 𝓝 p, ∀ (hτ : q.1 ∈ I) (hy : f (C q.2).1 = 0),
        (height (D q.1 hτ) ⟨(C q.2).1,hy⟩).val = ψ (q.1,(C q.2).1) :=
      hpair.continuousAt.eventually hψe
    have ht : ∀ᶠ q : ℝ × E in 𝓝 p, q.2 ∈ thickening r {x | f x = 0} :=
      continuousAt_snd.eventually (isOpen_thickening.mem_nhds hz)
    filter_upwards [he,ht,hIev] with q hq hqt hqI
    obtain ⟨hc1,hc2,hc3⟩ := nearestNormalCoordinates_spec D₀.smooth D₀.compact D₀.regular hqt
    have hzeq : (C q.2).1 + (C q.2).2 • normal f (C q.2).1 = q.2 := congrArg Prod.fst hc3
    have hoff := isotopy_one_offset (D q.1 hqI) ⟨(C q.2).1,hc1⟩ hc2
    rw [hzeq,hq hqI hc1] at hoff
    change familyMap D (q.1,q.2) = _
    rw [familyMap_of_mem D hqI,hoff]
  · have hzK : p.2 ∉ cthickening (5*r/8) {x | f x = 0} := fun h =>
      hz (cthickening_subset_thickening' D₀.hr (by linarith [D₀.hr] : 5*r/8 < r) _ h)
    apply contDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (isClosed_cthickening.isOpen_compl.mem_nhds hzK),
      hIev] with q hq hqI
    change familyMap D (q.1,q.2) = q.2
    rw [familyMap_of_mem D hqI]
    exact isotopy_fixed (D q.1 hqI) 1 hq

end Family

section Soft
variable {g : ℝ × E → ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Over a compact set a continuous family is uniformly close to its member
at parameter zero for all small parameters. -/
theorem exists_param_value_close {E : Type*} [NormedAddCommGroup E] {g : ℝ × E → ℝ}
    (hg : Continuous g) {K : Set E} (hK : IsCompact K) {μ : ℝ} (hμ : 0 < μ) :
    ∃ η > 0, ∀ τ, |τ| < η → ∀ z ∈ K, |g (τ,z) - g (0,z)| < μ := by
  let O : Set (ℝ × E) := {p | |g p - g (0,p.2)| < μ}
  have hO : IsOpen O :=
    isOpen_lt ((hg.sub (hg.comp (continuous_const.prodMk continuous_snd))).abs) continuous_const
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ O := by
    rintro ⟨τ,z⟩ ⟨hτ,-⟩
    have hτ0 : τ = 0 := hτ
    subst hτ0
    change |g (0,z) - g (0,z)| < μ
    rwa [sub_self,abs_zero]
  obtain ⟨u,v,hu,-,h0,hKv,hprod⟩ := generalized_tube_lemma isCompact_singleton hK hO hsub
  obtain ⟨η,hη,hball⟩ := Metric.isOpen_iff.mp hu 0 (h0 rfl)
  refine ⟨η,hη,fun τ hτ z hz => ?_⟩
  exact hprod (show (τ,z) ∈ u ×ˢ v from
    ⟨hball (by rwa [mem_ball_zero_iff,Real.norm_eq_abs]),hKv hz⟩)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Over a compact set a `C∞` family which is `f` at parameter zero is within
any tolerance of `f`, in value and in spatial differential, for all small
parameters. -/
theorem exists_param_close {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {g : ℝ × E → ℝ} {W : Set (ℝ × E)} (hW : IsOpen W)
    (hg : ContDiffOn ℝ ∞ g W) {K : Set E} (hK : IsCompact K) (hKW : ∀ z ∈ K, ((0:ℝ),z) ∈ W)
    (hfg : ∀ z ∈ K, f =ᶠ[𝓝 z] fun w => g (0,w)) {m : ℝ} (hm : 0 < m) :
    ∃ η > 0, ∀ τ, |τ| < η → ∀ z ∈ K, (τ,z) ∈ W ∧ |g (τ,z) - f z| ≤ m ∧
      ‖fderiv ℝ (fun w => g (τ,w)) z - fderiv ℝ f z‖ ≤ m := by
  let A : ℝ × E → (E →L[ℝ] ℝ) := fun p => (fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hA : ContinuousOn A W :=
    (hg.continuousOn_fderiv_of_isOpen hW (by simp)).clm_comp continuousOn_const
  have hpartial : ∀ p ∈ W, fderiv ℝ (fun w => g (p.1,w)) p.2 = A p := by
    intro p hp
    have hd : HasFDerivAt g (fderiv ℝ g p) (p.1,p.2) :=
      ((hg.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    exact (hd.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  let zero : ℝ × E → ℝ × E := fun p => (0,p.2)
  have hzero : Continuous zero := continuous_const.prodMk continuous_snd
  let S : Set (ℝ × E) := W ∩ zero ⁻¹' W
  have hS : IsOpen S := hW.inter (hW.preimage hzero)
  have hmaps : MapsTo zero S W := fun p hp => hp.2
  have h₁ : ContinuousOn (fun p => |g p - g (zero p)|) S :=
    ((hg.continuousOn.mono inter_subset_left).sub
      (hg.continuousOn.comp hzero.continuousOn hmaps)).abs
  have h₂ : ContinuousOn (fun p => ‖A p - A (zero p)‖) S :=
    ((hA.mono inter_subset_left).sub (hA.comp hzero.continuousOn hmaps)).norm
  let O : Set (ℝ × E) := (S ∩ (fun p => |g p - g (zero p)|) ⁻¹' Iio m) ∩
    (S ∩ (fun p => ‖A p - A (zero p)‖) ⁻¹' Iio m)
  have hO : IsOpen O :=
    (h₁.isOpen_inter_preimage hS isOpen_Iio).inter (h₂.isOpen_inter_preimage hS isOpen_Iio)
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ O := by
    rintro ⟨τ,z⟩ ⟨hτ,hz⟩
    have hτ0 : τ = 0 := hτ
    subst hτ0
    have hmem : ((0:ℝ),z) ∈ S := ⟨hKW z hz,hKW z hz⟩
    refine ⟨⟨hmem,?_⟩,hmem,?_⟩
    · change |g (0,z) - g (0,z)| < m
      rwa [sub_self,abs_zero]
    · change ‖A (0,z) - A (0,z)‖ < m
      rwa [sub_self,norm_zero]
  obtain ⟨u,v,hu,-,h0,hKv,hprod⟩ := generalized_tube_lemma isCompact_singleton hK hO hsub
  obtain ⟨η,hη,hball⟩ := Metric.isOpen_iff.mp hu 0 (h0 rfl)
  refine ⟨η,hη,fun τ hτ z hz => ?_⟩
  obtain ⟨⟨hS₁,hval⟩,-,hder⟩ := hprod (show (τ,z) ∈ u ×ˢ v from
    ⟨hball (by rwa [mem_ball_zero_iff,Real.norm_eq_abs]),hKv hz⟩)
  have hf0 : f z = g (0,z) := (hfg z hz).self_of_nhds
  have hd0 : fderiv ℝ f z = A (0,z) := by
    rw [(hfg z hz).fderiv_eq]
    exact hpartial (0,z) (hKW z hz)
  refine ⟨hS₁.1,?_,?_⟩
  · rw [hf0]
    exact (show |g (τ,z) - g (0,z)| < m from hval).le
  · rw [hd0,hpartial (τ,z) hS₁.1]
    exact (show ‖A (τ,z) - A (0,z)‖ < m from hder).le

end Soft

end ExtendibilityPaper.SectionNine.StandardMerging.LevelStep

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.LevelStep.isotopy_one_level_zero,
      ``ExtendibilityPaper.SectionNine.StandardMerging.LevelStep.exists_joint_smooth_height,
      ``ExtendibilityPaper.SectionNine.StandardMerging.LevelStep.contDiffOn_familyMap,
      ``ExtendibilityPaper.SectionNine.StandardMerging.LevelStep.exists_param_value_close,
      ``ExtendibilityPaper.SectionNine.StandardMerging.LevelStep.exists_param_close] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
