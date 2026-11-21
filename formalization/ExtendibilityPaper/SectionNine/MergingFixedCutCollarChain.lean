import ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Chaining jointly smooth families of diffeomorphisms along an interval

A *family* here is a map `Ψ : ℝ → E ≃ₘ E` such that `(τ,z) ↦ Ψ τ z` is `C∞`
on all of `ℝ × E`. Let `Q : ℝ → Set E` be sets over a compact interval
`[A,B]`. Suppose every parameter `τ₀ ∈ [A,B]` has a family which, for all
`τ` near `τ₀`, carries `Q τ₀` onto `Q τ`. Then one family carries `Q A` onto
`Q τ` for every `τ ∈ [A,B]`.

Naive concatenation of the local families is only continuous in the
parameter at the patch points. Instead, on an overlap `[m₁,m₂]` of the
family built so far, `Ψ`, and the next local family `N`, the new family is

  `Ψ' τ = N τ ∘ (N (λ τ))⁻¹ ∘ Ψ (λ τ)`,

where `λ` is a smooth time retraction: the identity up to `m₁` and constant
after `m₂`. Before `m₁` this is `Ψ τ` literally; after `m₁` the frozen time
`λ τ` stays in the overlap, and `N` transports from it to the actual
parameter. The inverse family is jointly smooth by the inverse-family
theorem. A Lebesgue number of the cover makes the induction finite.

Local families defined only near their base parameter are made global by
the smooth clamp `clamp`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.CutChain
open Geometry

/-! ### The time retraction and the clamp -/

/-- The identity up to `m₁`, the constant `m₁` after `m₂`. -/
def retract (m₁ m₂ τ : ℝ) : ℝ :=
  τ - Real.smoothTransition ((τ - m₁)/(m₂ - m₁)) * (τ - m₁)

theorem contDiff_retract (m₁ m₂ : ℝ) : ContDiff ℝ ∞ (retract m₁ m₂) :=
  contDiff_id.sub ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul (contDiff_id.sub contDiff_const))

theorem retract_of_le {m₁ m₂ τ : ℝ} (hm : m₁ < m₂) (hτ : τ ≤ m₁) : retract m₁ m₂ τ = τ := by
  unfold retract
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),zero_mul,sub_zero]

theorem retract_mem {m₁ m₂ τ : ℝ} (hm : m₁ < m₂) (hτ : m₁ ≤ τ) :
    retract m₁ m₂ τ ∈ Icc m₁ m₂ := by
  unfold retract
  have h0 := Real.smoothTransition.nonneg ((τ - m₁)/(m₂ - m₁))
  have h1 := Real.smoothTransition.le_one ((τ - m₁)/(m₂ - m₁))
  by_cases h : τ ≤ m₂
  · constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hτ)]
    · nlinarith [mul_nonneg h0 (sub_nonneg.mpr hτ)]
  · rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))]
    constructor <;> linarith

/-- A smooth map of the line into `(-δ,δ)` which is the identity on
`[-δ/2,δ/2]`. -/
def clamp (δ σ : ℝ) : ℝ :=
  σ * (Real.smoothTransition ((3*δ/4 - σ)/(δ/4)) * Real.smoothTransition ((3*δ/4 + σ)/(δ/4)))

theorem contDiff_clamp (δ : ℝ) : ContDiff ℝ ∞ (clamp δ) :=
  contDiff_id.mul
    ((Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const _)))

theorem clamp_of_abs_le {δ σ : ℝ} (hδ : 0 < δ) (h : |σ| ≤ δ/2) : clamp δ σ = σ := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  unfold clamp
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith)),
    mul_one,mul_one]

theorem abs_clamp_lt {δ : ℝ} (hδ : 0 < δ) (σ : ℝ) : |clamp δ σ| < δ := by
  have a0 := Real.smoothTransition.nonneg ((3*δ/4 - σ)/(δ/4))
  have a1 := Real.smoothTransition.le_one ((3*δ/4 - σ)/(δ/4))
  have b0 := Real.smoothTransition.nonneg ((3*δ/4 + σ)/(δ/4))
  have b1 := Real.smoothTransition.le_one ((3*δ/4 + σ)/(δ/4))
  by_cases hσ : |σ| < 3*δ/4
  · unfold clamp
    rw [abs_mul,abs_of_nonneg (mul_nonneg a0 b0)]
    have hab : Real.smoothTransition ((3*δ/4 - σ)/(δ/4)) *
        Real.smoothTransition ((3*δ/4 + σ)/(δ/4)) ≤ 1 := by nlinarith
    nlinarith [abs_nonneg σ,mul_le_mul_of_nonneg_left hab (abs_nonneg σ)]
  · rw [not_lt] at hσ
    have hzero : clamp δ σ = 0 := by
      unfold clamp
      rcases le_abs.mp hσ with h | h
      · rw [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),zero_mul,mul_zero]
      · rw [Real.smoothTransition.zero_of_nonpos (x := (3*δ/4 + σ)/(δ/4))
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),mul_zero,mul_zero]
    rw [hzero,abs_zero]
    exact hδ

/-! ### Extension over one overlap -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **One extension step.** A family carrying `X` onto `Q τ` for `τ ∈ SΨ` and
a family carrying `Y` onto `Q τ` for `τ ∈ SN`, both valid on an overlap
`[m₁,m₂]`, combine to one family which is valid on `SΨ` before `m₁` and on
`SN` after `m₁`. -/
theorem exists_extension {Q : ℝ → Set E} {X Y : Set E} {Ψ N : ℝ → E ≃ₘ[ℝ] E}
    (hΨ : ContDiff ℝ ∞ (fun p : ℝ × E => Ψ p.1 p.2))
    (hN : ContDiff ℝ ∞ (fun p : ℝ × E => N p.1 p.2)) {m₁ m₂ : ℝ} (hm : m₁ < m₂)
    {SΨ SN : Set ℝ} (gΨ : ∀ τ ∈ SΨ, Ψ τ '' X = Q τ) (gN : ∀ τ ∈ SN, N τ '' Y = Q τ)
    (hov : Icc m₁ m₂ ⊆ SΨ ∩ SN) :
    ∃ Ψ' : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun p : ℝ × E => Ψ' p.1 p.2) ∧
      (∀ τ ∈ SΨ, τ ≤ m₁ → Ψ' τ '' X = Q τ) ∧ (∀ τ ∈ SN, m₁ ≤ τ → Ψ' τ '' X = Q τ) := by
  have hNinv : ContDiff ℝ ∞ (fun p : ℝ × E => (N p.1).symm p.2) :=
    SmoothDiffeomorphFamilyInverse.contDiff_inverse_family N hN
  have hret : ContDiff ℝ ∞ (fun p : ℝ × E => retract m₁ m₂ p.1) :=
    (contDiff_retract m₁ m₂).comp contDiff_fst
  refine ⟨fun τ => (Ψ (retract m₁ m₂ τ)).trans ((N (retract m₁ m₂ τ)).symm.trans (N τ)),?_,?_,?_⟩
  · change ContDiff ℝ ∞ (fun p : ℝ × E =>
      N p.1 ((N (retract m₁ m₂ p.1)).symm (Ψ (retract m₁ m₂ p.1) p.2)))
    exact hN.comp (contDiff_fst.prodMk (hNinv.comp (hret.prodMk (hΨ.comp (hret.prodMk contDiff_snd)))))
  · intro τ hτ hle
    rw [← gΨ τ hτ]
    apply image_congr
    intro z _
    change N τ ((N (retract m₁ m₂ τ)).symm (Ψ (retract m₁ m₂ τ) z)) = Ψ τ z
    rw [retract_of_le hm hle]
    exact (N τ).apply_symm_apply _
  · intro τ hτ hge
    obtain ⟨hσΨ,hσN⟩ := hov (retract_mem hm hge)
    have hfun : (⇑((Ψ (retract m₁ m₂ τ)).trans ((N (retract m₁ m₂ τ)).symm.trans (N τ))) : E → E) =
        ⇑(N τ) ∘ ⇑(N (retract m₁ m₂ τ)).symm ∘ ⇑(Ψ (retract m₁ m₂ τ)) := rfl
    change ⇑((Ψ (retract m₁ m₂ τ)).trans ((N (retract m₁ m₂ τ)).symm.trans (N τ))) '' X = Q τ
    rw [hfun,image_comp,image_comp,gΨ _ hσΨ,← gN _ hσN,
      (N (retract m₁ m₂ τ)).symm_image_image,gN τ hτ]

/-! ### The chain -/

/-- **Chain of jointly smooth families.** Local families at every parameter
of a compact interval combine to one family carrying the first member onto
every member. -/
theorem exists_chain {Q : ℝ → Set E} {A B : ℝ}
    (hloc : ∀ τ₀ ∈ Icc A B, ∃ δ > 0, ∃ N : ℝ → E ≃ₘ[ℝ] E,
      ContDiff ℝ ∞ (fun p : ℝ × E => N p.1 p.2) ∧ ∀ τ, |τ - τ₀| < δ → N τ '' Q τ₀ = Q τ) :
    ∃ Ψ : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun p : ℝ × E => Ψ p.1 p.2) ∧
      ∀ τ ∈ Icc A B, Ψ τ '' Q A = Q τ := by
  rcases lt_or_ge B A with hBA | hAB
  · exact ⟨fun _ => Diffeomorph.refl 𝓘(ℝ,E) E ∞,contDiff_snd,
      fun τ hτ => absurd (hτ.1.trans hτ.2) (not_le.mpr hBA)⟩
  choose δ hδ N hN hNg using hloc
  have hcover : Icc A B ⊆ ⋃ x : Icc A B, ball (x : ℝ) (δ x x.property) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hδ x hx)⟩
  obtain ⟨ℓ,hℓ,hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun x : Icc A B => isOpen_ball (x := (x : ℝ)) (ε := δ x x.property)) hcover
  have uniform : ∀ x ∈ Icc A B, ∃ Y : Set E, ∃ M : ℝ → E ≃ₘ[ℝ] E,
      ContDiff ℝ ∞ (fun p : ℝ × E => M p.1 p.2) ∧ ∀ τ, |τ - x| < ℓ → M τ '' Y = Q τ := by
    intro x hx
    obtain ⟨y,hy⟩ := hleb x hx
    refine ⟨Q y,N y y.property,hN y y.property,fun τ hτ => hNg y y.property τ ?_⟩
    have hmem : τ ∈ ball (y : ℝ) (δ y y.property) :=
      hy (by rwa [mem_ball,Real.dist_eq])
    rwa [mem_ball,Real.dist_eq] at hmem
  have step : ∀ k : ℕ, ∃ Ψ : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun p : ℝ × E => Ψ p.1 p.2) ∧
      ∀ τ ∈ Icc A B, τ ≤ A + ((k : ℝ) + 1)*(ℓ/2) → Ψ τ '' Q A = Q τ := by
    intro k
    induction k with
    | zero =>
      obtain ⟨Y,M,hM,hMg⟩ := uniform A (left_mem_Icc.mpr hAB)
      have hYA : (M A).symm '' Q A = Y := by
        rw [← hMg A (by rw [sub_self,abs_zero]; exact hℓ),(M A).symm_image_image]
      refine ⟨fun τ => (M A).symm.trans (M τ),?_,?_⟩
      · change ContDiff ℝ ∞ (fun p : ℝ × E => M p.1 ((M A).symm p.2))
        exact hM.comp (contDiff_fst.prodMk ((M A).symm.contDiff.comp contDiff_snd))
      · intro τ hτ hle
        have hfun : (⇑((M A).symm.trans (M τ)) : E → E) = ⇑(M τ) ∘ ⇑(M A).symm := rfl
        change ⇑((M A).symm.trans (M τ)) '' Q A = Q τ
        rw [hfun,image_comp,hYA]
        apply hMg
        rw [abs_lt]
        constructor
        · linarith [hτ.1]
        · simp only [Nat.cast_zero,zero_add,one_mul] at hle
          linarith
    | succ k ih =>
      obtain ⟨Ψ,hΨ,hΨg⟩ := ih
      by_cases hB : B ≤ A + ((k : ℝ) + 1)*(ℓ/2)
      · exact ⟨Ψ,hΨ,fun τ hτ _ => hΨg τ hτ (hτ.2.trans hB)⟩
      · rw [not_le] at hB
        have hk : 0 ≤ ((k : ℝ) + 1)*(ℓ/2) := by positivity
        obtain ⟨Y,M,hM,hMg⟩ := uniform (A + ((k : ℝ) + 1)*(ℓ/2)) ⟨by linarith,hB.le⟩
        obtain ⟨Ψ',hΨ',hbefore,hafter⟩ := exists_extension (Q := Q) (X := Q A) (Y := Y) hΨ hM
          (m₁ := A + ((k : ℝ) + 1)*(ℓ/2) - ℓ/4) (m₂ := A + ((k : ℝ) + 1)*(ℓ/2)) (by linarith)
          (SΨ := {τ | τ ∈ Icc A B ∧ τ ≤ A + ((k : ℝ) + 1)*(ℓ/2)})
          (SN := {τ | |τ - (A + ((k : ℝ) + 1)*(ℓ/2))| < ℓ})
          (fun τ hτ => hΨg τ hτ.1 hτ.2) hMg (by
            intro τ hτ
            have hkk : 0 ≤ (k : ℝ)*(ℓ/2) := by positivity
            refine ⟨⟨⟨by nlinarith [hτ.1],hτ.2.trans hB.le⟩,hτ.2⟩,?_⟩
            change |τ - (A + ((k : ℝ) + 1)*(ℓ/2))| < ℓ
            rw [abs_lt]
            constructor <;> linarith [hτ.1,hτ.2])
        refine ⟨Ψ',hΨ',fun τ hτ hle => ?_⟩
        by_cases hsplit : τ ≤ A + ((k : ℝ) + 1)*(ℓ/2) - ℓ/4
        · exact hbefore τ ⟨hτ,by linarith⟩ hsplit
        · rw [not_le] at hsplit
          apply hafter τ _ hsplit.le
          change |τ - (A + ((k : ℝ) + 1)*(ℓ/2))| < ℓ
          push_cast at hle
          rw [abs_lt]
          constructor <;> linarith
  obtain ⟨k,hk⟩ := exists_nat_ge ((B - A)/(ℓ/2))
  obtain ⟨Ψ,hΨ,hΨg⟩ := step k
  refine ⟨Ψ,hΨ,fun τ hτ => hΨg τ hτ ?_⟩
  have h2 : 0 < ℓ/2 := by positivity
  have hmul : B - A ≤ (k : ℝ)*(ℓ/2) := (div_le_iff₀ h2).mp hk
  linarith [hτ.2]

end ExtendibilityPaper.SectionNine.StandardMerging.CutChain

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutChain.abs_clamp_lt,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutChain.exists_extension,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutChain.exists_chain] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
