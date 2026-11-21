import ExtendibilityPaper.SectionNine.MergingWholeTrenchDiskStep
import ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedLevel

/-!
# Step data from compactness

A globally `C∞` function with compact sublevel and regular zero level has a
tube radius `r`, as small as desired, and a tolerance `m > 0` such that every
function which is `C∞` on the normal fibers of the tube and within `m` of it
there, in value and in differential, satisfies the hypotheses of one
regular-level isotopy step with crossing bound `r/4`.

The tube radius and curvature come from the existing compact-level geometry.
The fiber slope bound and the tolerance come from compactness of the level.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff InnerProductSpace Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.LevelStep
open Geometry Geometry.SmoothLevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem hasDerivAt_line (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (x n : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • n)) (fderiv ℝ f (x + t • n) n) t := by
  have hl : HasDerivAt (fun s : ℝ => x + s • n) n t := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id t).smul_const n).const_add x
  simpa only [Function.comp_def] using
    ((hf.differentiable (by simp) (x + t • n)).hasFDerivAt.comp_hasDerivAt t hl)

/-- A compact regular level has a tube radius and a positive lower bound for
the slope of the function along every normal fiber of the tube. -/
private theorem exists_tube_slope {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsub : IsCompact {x | f x ≤ 0}) (hreg : ∀ x, f x = 0 → 0 < ‖fderiv ℝ f x‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r γ : ℝ, 0 < r ∧ r ≤ ε ∧ 0 < γ ∧
      InjOn (NormalTube.normalMap (Subtype.val : {x : E // f x = 0} → E)
        (fun x => normal f x.val)) (univ ×ˢ Ioo (-r) r) ∧
      (∀ x, f x = 0 → r * ‖fderiv ℝ (normal f) x‖ ≤ 1) ∧
      ∀ x, f x = 0 → ∀ t, |t| ≤ r → γ ≤ fderiv ℝ f (x + t • normal f x) (normal f x) := by
  have hlevel : IsCompact {x | f x = 0} :=
    hsub.of_isClosed_subset (isClosed_eq hf.continuous continuous_const) fun x hx => le_of_eq hx
  let H : ℝ → E ≃ₘ[ℝ] E := fun _ => Diffeomorph.refl 𝓘(ℝ,E) E ∞
  have hH : ContDiff ℝ ∞ (fun p : ℝ × E => H p.1 p.2) := contDiff_snd
  obtain ⟨r₁,A,hr₁,-,-,-,htube,hcurv⟩ := SmoothDiffeomorphAmplifiedLevel.exists_base_geometry
    H f hH hf (isCompact_singleton (x := (0:ℝ))) 0 hsub hreg (0:E) 0
  have htube' : InjOn (NormalTube.normalMap (Subtype.val : {x : E // f x = 0} → E)
      (fun x => normal f x.val)) (univ ×ˢ Ioo (-r₁) r₁) := htube 0 rfl
  have hcurv' : ∀ x, f x = 0 → r₁ * ‖fderiv ℝ (normal f) x‖ ≤ 1 := fun x hx => hcurv 0 rfl x hx
  let : CompactSpace {x : E // f x = 0} := isCompact_iff_compactSpace.mp hlevel
  have hn : Continuous (fun x : {x : E // f x = 0} => normal f x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (contDiffAt_normal hf (hreg x.val x.property)).continuousAt.comp
        continuous_subtype_val.continuousAt
  let Γ : {x : E // f x = 0} × ℝ → ℝ := fun p =>
    fderiv ℝ f (p.1.val + p.2 • normal f p.1.val) (normal f p.1.val)
  have hΓ : Continuous Γ :=
    ((hf.continuous_fderiv (by simp)).comp ((continuous_subtype_val.comp continuous_fst).add
      (continuous_snd.smul (hn.comp continuous_fst)))).clm_apply (hn.comp continuous_fst)
  have hopen : IsOpen {p : {x : E // f x = 0} × ℝ | 0 < Γ p} := isOpen_lt continuous_const hΓ
  have hzero : (univ : Set {x : E // f x = 0}) ×ˢ ({0} : Set ℝ) ⊆
      {p : {x : E // f x = 0} × ℝ | 0 < Γ p} := by
    rintro ⟨x,t⟩ ⟨-,ht⟩
    have ht0 : t = 0 := ht
    subst ht0
    change 0 < fderiv ℝ f (x.val + (0:ℝ) • normal f x.val) (normal f x.val)
    rw [zero_smul,add_zero,fderiv_normal (hreg x.val x.property)]
    exact hreg x.val x.property
  obtain ⟨u,v,-,hv,hu,hv0,hprod⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hopen hzero
  obtain ⟨r₂,hr₂,hball⟩ := Metric.isOpen_iff.mp hv 0 (hv0 rfl)
  set r := min ε (min r₁ (r₂/2)) with hrdef
  have hr : 0 < r := lt_min hε (lt_min hr₁ (by positivity))
  have hrε : r ≤ ε := min_le_left _ _
  have hrr₁ : r ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hrr₂ : r ≤ r₂/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hpos (x : {x : E // f x = 0}) (t : ℝ) (ht : |t| ≤ r) : 0 < Γ (x,t) := by
    apply hprod
    refine ⟨hu trivial,hball ?_⟩
    rw [mem_ball_zero_iff,Real.norm_eq_abs]
    linarith
  have htubeR : InjOn (NormalTube.normalMap (Subtype.val : {x : E // f x = 0} → E)
      (fun x => normal f x.val)) (univ ×ˢ Ioo (-r) r) :=
    htube'.mono (prod_mono_right (Ioo_subset_Ioo (neg_le_neg hrr₁) hrr₁))
  have hcurvR : ∀ x, f x = 0 → r * ‖fderiv ℝ (normal f) x‖ ≤ 1 := fun x hx =>
    (mul_le_mul_of_nonneg_right hrr₁ (norm_nonneg _)).trans (hcurv' x hx)
  rcases isEmpty_or_nonempty {x : E // f x = 0} with hempty | hnonempty
  · exact ⟨r,1,hr,hrε,one_pos,htubeR,hcurvR,fun x hx => (hempty.false ⟨x,hx⟩).elim⟩
  · obtain ⟨x₀⟩ := hnonempty
    have hne : ((univ : Set {x : E // f x = 0}) ×ˢ Icc (-r) r).Nonempty :=
      ⟨(x₀,0),trivial,by constructor <;> linarith⟩
    obtain ⟨p₀,hp₀,hmin⟩ := (isCompact_univ.prod isCompact_Icc).exists_isMinOn hne hΓ.continuousOn
    refine ⟨r,Γ p₀,hr,hrε,?_,htubeR,hcurvR,?_⟩
    · exact hpos p₀.1 p₀.2 (abs_le.mpr hp₀.2)
    · intro x hx t ht
      exact hmin (a := (⟨x,hx⟩,t)) ⟨trivial,abs_le.mp ht⟩

/-- Step data from closeness on the tube. -/
theorem exists_data {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hsub : IsCompact {x | f x ≤ 0})
    (hreg : ∀ x, f x = 0 → 0 < ‖fderiv ℝ f x‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ r m : ℝ, 0 < r ∧ r ≤ ε ∧ 0 < m ∧ ∀ g : E → ℝ,
      (∀ x, f x = 0 → ∀ t, |t| < r →
        ContDiffAt ℝ ∞ g (x + t • normal f x) ∧
        |g (x + t • normal f x) - f (x + t • normal f x)| ≤ m ∧
        ‖fderiv ℝ g (x + t • normal f x) - fderiv ℝ f (x + t • normal f x)‖ ≤ m) →
      Data f g r (r/4) := by
  obtain ⟨r,γ,hr,hrε,hγ,htube,hcurv,hslope⟩ := exists_tube_slope hf hsub hreg hε
  have hlevel : IsCompact {x | f x = 0} :=
    hsub.of_isClosed_subset (isClosed_eq hf.continuous continuous_const) fun x hx => le_of_eq hx
  refine ⟨r,min (γ/2) (γ*r/8),hr,hrε,lt_min (by positivity) (by positivity),fun g hg => ?_⟩
  have hm₁ : min (γ/2) (γ*r/8) ≤ γ/2 := min_le_left _ _
  have hm₂ : min (γ/2) (γ*r/8) ≤ γ*r/8 := min_le_right _ _
  have growth (x : E) (hx : f x = 0) {t₁ t₂ : ℝ} (h₁ : -r ≤ t₁) (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ r) :
      γ * (t₂ - t₁) ≤ f (x + t₂ • normal f x) - f (x + t₁ • normal f x) := by
    have hd := hasDerivAt_line f hf x (normal f x)
    apply (convex_Icc (-r) r).mul_sub_le_image_sub_of_le_deriv
      (f := fun s : ℝ => f (x + s • normal f x))
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hd t).deriv]
        exact hslope x hx t (abs_le.mpr ⟨ht.1.le,ht.2.le⟩))
      t₁ ⟨h₁,h₁₂.trans h₂⟩ t₂ ⟨h₁.trans h₁₂,h₂⟩ h₁₂
  refine {
    smooth := hf
    compact := hlevel
    regular := hreg
    hr := hr
    tube := htube
    curv := hcurv
    hρ := by positivity
    hρr := le_rfl
    target_smooth := fun x hx t ht => (hg x hx t ht).1
    mono := ?_
    sign := ?_ }
  · intro x hx t ht
    obtain ⟨-,-,hder⟩ := hg x hx t ht
    have hunit : ‖normal f x‖ = 1 := norm_normal f (hreg x hx)
    have hop := (fderiv ℝ g (x + t • normal f x) - fderiv ℝ f (x + t • normal f x)).le_opNorm
      (normal f x)
    rw [hunit,mul_one,sub_apply,Real.norm_eq_abs] at hop
    have hlow := (abs_le.mp (hop.trans hder)).1
    have hs := hslope x hx t ht.le
    linarith
  · intro x hx
    have hzero : f (x + (0:ℝ) • normal f x) = 0 := by rw [zero_smul,add_zero,hx]
    have hneg := growth x hx (t₁ := -(r/4)) (t₂ := 0) (by linarith) (by linarith) (by linarith)
    have hpos := growth x hx (t₁ := 0) (t₂ := r/4) (by linarith) (by linarith) (by linarith)
    rw [hzero] at hneg hpos
    obtain ⟨-,hv₁,-⟩ := hg x hx (-(r/4)) (by rw [abs_neg,abs_of_pos (by positivity)]; linarith)
    obtain ⟨-,hv₂,-⟩ := hg x hx (r/4) (by rw [abs_of_pos (by positivity)]; linarith)
    have hv₁' := (abs_le.mp hv₁).2
    have hv₂' := (abs_le.mp hv₂).1
    rw [sub_eq_add_neg,← neg_smul]
    constructor <;> nlinarith

end ExtendibilityPaper.SectionNine.StandardMerging.LevelStep

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.StandardMerging.LevelStep.exists_data] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
