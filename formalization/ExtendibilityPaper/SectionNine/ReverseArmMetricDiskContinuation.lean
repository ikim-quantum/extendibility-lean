import ExtendibilityPaper.SectionNine.MergingWholeTrenchDiskSoft
import ExtendibilityPaper.SectionNine.MergingWholeTrenchDiskLevel
import ExtendibilityPaper.Geometry.SmoothRoundIsotopyTransfer
import ExtendibilityPaper.Geometry.SmoothSublevelFrontier

/-! # Continuation of a regular sublevel along a one-parameter family

Let `Φ τ x` be `C∞` in both variables. Suppose that for every `τ` in a
compact interval the function `Φ τ` is positive off one fixed compact set and
has nonzero derivative on its zero level. Then for parameters `τ'` close to
`τ` a compactly supported smooth ambient isotopy carries the closed sublevel
of `Φ τ` onto that of `Φ τ'`, and the strict sublevel onto the strict
sublevel. The step is the graph isotopy of a regular level; its hypotheses
come from compactness of the level and continuity of `Φ` and of its partial
derivative. Chaining the steps over the interval shows that exact
roundifiability about a given center holds at one end exactly when it holds
at the other, and that the two end sublevels are diffeomorphic. No quantitative
bound on the dependence on `τ` is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Filter Topology Function
open scoped ContDiff InnerProductSpace Manifold
namespace ExtendibilityPaper.SectionNine.ReverseArmMetricDisk
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.SmoothLevel
  ExtendibilityPaper.Geometry.SmoothRoundIsotopy StandardMerging

section Chain

/-- A property of a real parameter that is locally constant on a compact
interval has the same truth value at both ends. -/
theorem iff_of_local_iff {P : ℝ → Prop} {a b : ℝ} (hab : a ≤ b)
    (hloc : ∀ τ ∈ Icc a b, ∃ δ > 0, ∀ τ' ∈ Icc a b, |τ' - τ| < δ → (P τ ↔ P τ')) :
    P a ↔ P b := by
  let S : Set ℝ := {τ | P a ↔ P τ}
  have hclosed : IsClosed (S ∩ Icc a b) := by
    apply isClosed_of_closure_subset
    intro x hx
    have hxI : x ∈ Icc a b := closure_minimal inter_subset_right isClosed_Icc hx
    obtain ⟨δ,hδ,hstep⟩ := hloc x hxI
    obtain ⟨y,⟨hy,hyI⟩,hxy⟩ := Metric.mem_closure_iff.mp hx δ hδ
    have h := hstep y hyI (by rwa [Real.dist_eq,abs_sub_comm] at hxy)
    exact ⟨(show P a ↔ P y from hy).trans h.symm,hxI⟩
  have ha : a ∈ S := show P a ↔ P a from Iff.rfl
  have hgt : ∀ x ∈ S ∩ Ico a b, S ∈ 𝓝[>] x := by
    rintro x ⟨hx,hxI⟩
    obtain ⟨δ,hδ,hstep⟩ := hloc x ⟨hxI.1,hxI.2.le⟩
    apply mem_of_superset (Ioo_mem_nhdsGT (lt_min (by linarith : x < x+δ) hxI.2))
    intro y hy
    have h := hstep y ⟨hxI.1.trans hy.1.le,(hy.2.trans_le (min_le_right _ _)).le⟩ (by
      rw [abs_lt]
      constructor <;> linarith [hy.1,hy.2.trans_le (min_le_left (x+δ) b)])
    exact show P a ↔ P y from (show P a ↔ P x from hx).trans h
  exact hclosed.Icc_subset_of_forall_mem_nhdsWithin ha hgt (right_mem_Icc.mpr hab)

end Chain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Transfer

/-- A compactly supported smooth isotopy from one pair of a body and its open
part onto another exchanges exact roundifiability in both directions. -/
theorem roundifiable_iff_of_isotopy {S O T V C : Set E} (c : E) (I : ℝ → E ≃ₘ[ℝ] E)
    (hI : ContDiff ℝ ∞ (fun p : ℝ × E => I p.1 p.2)) (hI0 : ∀ x, I 0 x = x)
    (hC : IsCompact C) (hfix : ∀ u x, x ∉ C → I u x = x)
    (hS : I 1 '' S = T) (hO : I 1 '' O = V) :
    Roundifiable S O c ↔ Roundifiable T V c := by
  constructor
  · intro h
    exact of_image h I hI hI0 hC hfix hS hO
  · intro h
    have hJ : ContDiff ℝ ∞ (fun p : ℝ × E => (I p.1).symm p.2) :=
      SmoothDiffeomorphFamilyInverse.contDiff_inverse_family I hI
    refine of_image h (fun u => (I u).symm) hJ ?_ hC ?_ ?_ ?_
    · intro x
      apply (I 0).injective
      change I 0 ((I 0).symm x) = I 0 x
      rw [Diffeomorph.apply_symm_apply, hI0]
    · intro u x hx
      apply (I u).injective
      change I u ((I u).symm x) = I u x
      rw [Diffeomorph.apply_symm_apply, hfix u x hx]
    · rw [← hS, (I 1).symm_image_image]
    · rw [← hO, (I 1).symm_image_image]

end Transfer

section Family
variable {Φ : ℝ → E → ℝ} {a b : ℝ} {K : Set E}

/-- The derivative in the space variable of a jointly smooth family. -/
theorem family_hasFDerivAt (hΦ : ContDiff ℝ ∞ (fun p : ℝ × E => Φ p.1 p.2)) (τ : ℝ) (x : E) :
    HasFDerivAt (Φ τ)
      ((fderiv ℝ (fun p : ℝ × E => Φ p.1 p.2) (τ,x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := by
  have h := ((hΦ.differentiable (by simp)) (τ,x)).hasFDerivAt.comp x
    ((hasFDerivAt_const τ x).prodMk (hasFDerivAt_id x))
  have e : (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.inr ℝ ℝ E := by
    ext v <;> simp
  rw [e] at h
  exact h

theorem family_contDiff (hΦ : ContDiff ℝ ∞ (fun p : ℝ × E => Φ p.1 p.2)) (τ : ℝ) :
    ContDiff ℝ ∞ (Φ τ) :=
  hΦ.comp (contDiff_const.prodMk contDiff_id)

/-- The partial derivative in the space variable is jointly continuous. -/
theorem family_continuous_fderiv (hΦ : ContDiff ℝ ∞ (fun p : ℝ × E => Φ p.1 p.2)) :
    Continuous (fun p : ℝ × E => fderiv ℝ (Φ p.1) p.2) := by
  have h : (fun p : ℝ × E => fderiv ℝ (Φ p.1) p.2) = fun p : ℝ × E =>
      (fderiv ℝ (fun q : ℝ × E => Φ q.1 q.2) p).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    funext p
    exact (family_hasFDerivAt hΦ p.1 p.2).fderiv
  rw [h]
  exact (hΦ.continuous_fderiv (by simp)).clm_comp continuous_const

/-- **One continuation step.** Every parameter of the interval has a
neighborhood of parameters whose closed and strict sublevels are the images
of its own under the time-one map of a compactly supported smooth isotopy. -/
theorem exists_local_isotopy (hΦ : ContDiff ℝ ∞ (fun p : ℝ × E => Φ p.1 p.2))
    (hK : IsCompact K) (hpos : ∀ τ ∈ Icc a b, ∀ x, x ∉ K → 0 < Φ τ x)
    (hreg : ∀ τ ∈ Icc a b, ∀ x, Φ τ x = 0 → 0 < ‖fderiv ℝ (Φ τ) x‖)
    {τ : ℝ} (hτ : τ ∈ Icc a b) :
    ∃ δ > 0, ∀ τ' ∈ Icc a b, |τ' - τ| < δ →
      ∃ (I : ℝ → E ≃ₘ[ℝ] E) (C : Set E), ContDiff ℝ ∞ (fun p : ℝ × E => I p.1 p.2) ∧
        (∀ x, I 0 x = x) ∧ IsCompact C ∧ (∀ u x, x ∉ C → I u x = x) ∧
        I 1 '' {x | Φ τ x ≤ 0} = {x | Φ τ' x ≤ 0} ∧
        I 1 '' {x | Φ τ x < 0} = {x | Φ τ' x < 0} := by
  set f := Φ τ with hfdef
  have hf : ContDiff ℝ ∞ f := family_contDiff hΦ τ
  have hfull : Continuous (fun p : ℝ × E => Φ p.1 p.2) := hΦ.continuous
  have hsub : IsCompact {x | f x ≤ 0} :=
    hK.of_isClosed_subset (isClosed_le hf.continuous continuous_const) fun x hx => by
      by_contra hxK
      exact absurd (hpos τ hτ x hxK) (not_lt.mpr hx)
  have hlevel : IsCompact {x | f x = 0} :=
    hsub.of_isClosed_subset (isClosed_eq hf.continuous continuous_const) fun x hx => le_of_eq hx
  obtain ⟨r,m,hr,-,hm,hdata⟩ := LevelStep.exists_data hf hsub (hreg τ hτ) one_pos
  -- closeness on the closed tube
  have hG := family_continuous_fderiv hΦ
  have hW : IsOpen {p : ℝ × E | |Φ p.1 p.2 - f p.2| < m ∧
      ‖fderiv ℝ (Φ p.1) p.2 - fderiv ℝ f p.2‖ < m} :=
    (isOpen_lt ((hfull.sub (hf.continuous.comp continuous_snd)).abs) continuous_const).inter
      (isOpen_lt ((hG.sub ((hf.continuous_fderiv (by simp)).comp continuous_snd)).norm)
        continuous_const)
  have hWsub : ({τ} : Set ℝ) ×ˢ cthickening r {x | f x = 0} ⊆
      {p : ℝ × E | |Φ p.1 p.2 - f p.2| < m ∧ ‖fderiv ℝ (Φ p.1) p.2 - fderiv ℝ f p.2‖ < m} := by
    rintro ⟨s,z⟩ ⟨hs,-⟩
    have hs' : s = τ := hs
    subst hs'
    change |Φ s z - Φ s z| < m ∧ ‖fderiv ℝ (Φ s) z - fderiv ℝ (Φ s) z‖ < m
    rw [sub_self, sub_self, abs_zero, norm_zero]
    exact ⟨hm,hm⟩
  obtain ⟨u₁,v₁,hu₁,-,hτu₁,hv₁,hprod₁⟩ :=
    generalized_tube_lemma isCompact_singleton hlevel.cthickening hW hWsub
  obtain ⟨δ₁,hδ₁,hball₁⟩ := Metric.isOpen_iff.mp hu₁ τ (hτu₁ rfl)
  -- sign agreement off the open tube
  have hK₂ : IsCompact (K \ thickening r {x | f x = 0}) := hK.diff isOpen_thickening
  have hW₂ : IsOpen {p : ℝ × E | 0 < Φ p.1 p.2 * f p.2} :=
    isOpen_lt continuous_const (hfull.mul (hf.continuous.comp continuous_snd))
  have hW₂sub : ({τ} : Set ℝ) ×ˢ (K \ thickening r {x | f x = 0}) ⊆
      {p : ℝ × E | 0 < Φ p.1 p.2 * f p.2} := by
    rintro ⟨s,z⟩ ⟨hs,-,hz⟩
    have hs' : s = τ := hs
    subst hs'
    change 0 < Φ s z * Φ s z
    apply mul_self_pos.mpr
    intro hzero
    exact hz (self_subset_thickening hr _ hzero)
  obtain ⟨u₂,v₂,hu₂,-,hτu₂,hv₂,hprod₂⟩ :=
    generalized_tube_lemma isCompact_singleton hK₂ hW₂ hW₂sub
  obtain ⟨δ₂,hδ₂,hball₂⟩ := Metric.isOpen_iff.mp hu₂ τ (hτu₂ rfl)
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro τ' hτ' hclose
  have hτ'₁ : τ' ∈ u₁ := hball₁ (by
    rw [mem_ball, Real.dist_eq]
    exact hclose.trans_le (min_le_left _ _))
  have hτ'₂ : τ' ∈ u₂ := hball₂ (by
    rw [mem_ball, Real.dist_eq]
    exact hclose.trans_le (min_le_right _ _))
  set g := Φ τ' with hgdef
  have hg : ContDiff ℝ ∞ g := family_contDiff hΦ τ'
  have D : LevelStep.Data f g r (r/4) := by
    apply hdata
    intro x hx t ht
    have hz : x + t • normal f x ∈ cthickening r {x | f x = 0} := by
      apply mem_cthickening_of_dist_le _ x _ _ hx
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_normal f (hreg τ hτ x hx), mul_one,
        Real.norm_eq_abs]
      exact ht.le
    obtain ⟨h1,h2⟩ := hprod₁ (show (τ',x + t • normal f x) ∈ u₁ ×ˢ v₁ from ⟨hτ'₁,hv₁ hz⟩)
    exact ⟨hg.contDiffAt,h1.le,h2.le⟩
  have hfar : ∀ z, z ∉ thickening r {x | f x = 0} → (z ∈ {x | g x ≤ 0} ↔ f z ≤ 0) := by
    intro z hz
    change g z ≤ 0 ↔ f z ≤ 0
    by_cases hzK : z ∈ K
    · have hsign : 0 < g z * f z :=
        hprod₂ (show (τ',z) ∈ u₂ ×ˢ v₂ from ⟨hτ'₂,hv₂ ⟨hzK,hz⟩⟩)
      rcases mul_pos_iff.mp hsign with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact iff_of_false (not_le.mpr h1) (not_le.mpr h2)
      · exact iff_of_true h1.le h2.le
    · exact iff_of_false (not_le.mpr (hpos τ' hτ' z hzK)) (not_le.mpr (hpos τ hτ z hzK))
  have himage : LevelStep.isotopy D 1 '' {z | f z ≤ 0} = {x | g x ≤ 0} :=
    LevelStep.isotopy_one_image D (fun x hx t ht => Iff.rfl) hfar
  have hne (σ : ℝ) (hσ : σ ∈ Icc a b) : ∀ x, Φ σ x = 0 → fderiv ℝ (Φ σ) x ≠ 0 := fun x hx =>
    norm_pos_iff.mp (hreg σ hσ x hx)
  refine ⟨LevelStep.isotopy D,cthickening (5*r/8) {x | f x = 0},LevelStep.contDiff_isotopy D,
    LevelStep.isotopy_zero D,hlevel.cthickening,fun u x hx => LevelStep.isotopy_fixed D u hx,
    himage,?_⟩
  rw [← interior_closedSublevel hf.continuous (hne τ hτ),
    ← interior_closedSublevel hg.continuous (hne τ' hτ'), ← himage]
  exact (LevelStep.isotopy D 1).toHomeomorph.image_interior _

/-- **Continuation of roundifiability.** Exact roundifiability of the closed
sublevel together with the strict sublevel, about any center, holds at one
end of the interval exactly when it holds at the other. -/
theorem roundifiable_sublevel_iff (hab : a ≤ b)
    (hΦ : ContDiff ℝ ∞ (fun p : ℝ × E => Φ p.1 p.2))
    (hK : IsCompact K) (hpos : ∀ τ ∈ Icc a b, ∀ x, x ∉ K → 0 < Φ τ x)
    (hreg : ∀ τ ∈ Icc a b, ∀ x, Φ τ x = 0 → 0 < ‖fderiv ℝ (Φ τ) x‖) (c : E) :
    Roundifiable {x | Φ a x ≤ 0} {x | Φ a x < 0} c ↔
      Roundifiable {x | Φ b x ≤ 0} {x | Φ b x < 0} c := by
  apply iff_of_local_iff (P := fun τ => Roundifiable {x | Φ τ x ≤ 0} {x | Φ τ x < 0} c) hab
  intro τ hτ
  obtain ⟨δ,hδ,hstep⟩ := exists_local_isotopy hΦ hK hpos hreg hτ
  refine ⟨δ,hδ,fun τ' hτ' hclose => ?_⟩
  obtain ⟨I,C,hI,hI0,hC,hfix,hS,hO⟩ := hstep τ' hτ' hclose
  exact roundifiable_iff_of_isotopy c I hI hI0 hC hfix hS hO

/-- The two end sublevels are images of each other under one ambient
diffeomorphism. -/
theorem exists_diffeomorph_sublevel (hab : a ≤ b)
    (hΦ : ContDiff ℝ ∞ (fun p : ℝ × E => Φ p.1 p.2))
    (hK : IsCompact K) (hpos : ∀ τ ∈ Icc a b, ∀ x, x ∉ K → 0 < Φ τ x)
    (hreg : ∀ τ ∈ Icc a b, ∀ x, Φ τ x = 0 → 0 < ‖fderiv ℝ (Φ τ) x‖) :
    ∃ Ψ : E ≃ₘ[ℝ] E, Ψ '' {x | Φ a x ≤ 0} = {x | Φ b x ≤ 0} := by
  obtain ⟨Ψ,hΨ,-⟩ := exists_diffeomorph_of_local_steps (𝒯 := fun τ => {x | Φ τ x ≤ 0}) (∅ : Set E)
    hab (fun τ hτ => by
      obtain ⟨δ,hδ,hstep⟩ := exists_local_isotopy hΦ hK hpos hreg hτ
      refine ⟨δ,hδ,fun τ' hτ' hclose => ?_⟩
      obtain ⟨I,C,-,-,-,-,hS,-⟩ := hstep τ' hτ' hclose
      exact ⟨I 1,hS,fun z hz => absurd hz (notMem_empty z)⟩)
  exact ⟨Ψ,hΨ⟩

end Family

end ExtendibilityPaper.SectionNine.ReverseArmMetricDisk

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.iff_of_local_iff,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.roundifiable_iff_of_isotopy,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.exists_local_isotopy,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.roundifiable_sublevel_iff,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.exists_diffeomorph_sublevel] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.roundifiable_sublevel_iff
