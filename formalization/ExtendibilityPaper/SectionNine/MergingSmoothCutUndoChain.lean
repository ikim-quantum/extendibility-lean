import ExtendibilityPaper.SectionNine.MergingFixedCutCollarChain

/-!
# Chains of jointly smooth families transporting a structure

`CutChain.exists_chain` chains local families which carry one set onto
another. Here the property transported between two parameters is an
arbitrary relation `Good a b f` on diffeomorphisms which is closed under
composition and inversion (`Transport`). Local families at every parameter
of a compact interval then combine to one jointly smooth family which is
good from the first parameter to every parameter.

The construction is the same time retraction as in `exists_chain`: on an
overlap `[m₁,m₂]` the new family is `N τ ∘ (N (λ τ))⁻¹ ∘ Ψ (λ τ)`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.CutChain
open Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A relation between parameters, witnessed by diffeomorphisms, which is
closed under composition and inversion. -/
structure Transport (Good : ℝ → ℝ → (E ≃ₘ[ℝ] E) → Prop) : Prop where
  trans : ∀ {a b c : ℝ} {f g : E ≃ₘ[ℝ] E}, Good a b f → Good b c g → Good a c (f.trans g)
  symm : ∀ {a b : ℝ} {f : E ≃ₘ[ℝ] E}, Good a b f → Good b a f.symm

variable {Good : ℝ → ℝ → (E ≃ₘ[ℝ] E) → Prop}

/-- One extension step for a transported relation. -/
theorem Transport.exists_extension (G : Transport Good) {a y : ℝ} {Ψ N : ℝ → E ≃ₘ[ℝ] E}
    (hΨ : ContDiff ℝ ∞ (fun p : ℝ × E => Ψ p.1 p.2))
    (hN : ContDiff ℝ ∞ (fun p : ℝ × E => N p.1 p.2)) {m₁ m₂ : ℝ} (hm : m₁ < m₂)
    {SΨ SN : Set ℝ} (gΨ : ∀ τ ∈ SΨ, Good a τ (Ψ τ)) (gN : ∀ τ ∈ SN, Good y τ (N τ))
    (hov : Icc m₁ m₂ ⊆ SΨ ∩ SN) :
    ∃ Ψ' : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun p : ℝ × E => Ψ' p.1 p.2) ∧
      (∀ τ ∈ SΨ, τ ≤ m₁ → Good a τ (Ψ' τ)) ∧ (∀ τ ∈ SN, m₁ ≤ τ → Good a τ (Ψ' τ)) := by
  have hNinv : ContDiff ℝ ∞ (fun p : ℝ × E => (N p.1).symm p.2) :=
    SmoothDiffeomorphFamilyInverse.contDiff_inverse_family N hN
  have hret : ContDiff ℝ ∞ (fun p : ℝ × E => retract m₁ m₂ p.1) :=
    (contDiff_retract m₁ m₂).comp contDiff_fst
  refine ⟨fun τ => (Ψ (retract m₁ m₂ τ)).trans ((N (retract m₁ m₂ τ)).symm.trans (N τ)),?_,?_,?_⟩
  · change ContDiff ℝ ∞ (fun p : ℝ × E =>
      N p.1 ((N (retract m₁ m₂ p.1)).symm (Ψ (retract m₁ m₂ p.1) p.2)))
    exact hN.comp (contDiff_fst.prodMk (hNinv.comp (hret.prodMk (hΨ.comp (hret.prodMk contDiff_snd)))))
  · intro τ hτ hle
    have e : (Ψ (retract m₁ m₂ τ)).trans ((N (retract m₁ m₂ τ)).symm.trans (N τ)) = Ψ τ := by
      rw [retract_of_le hm hle]
      apply Diffeomorph.ext
      intro z
      exact (N τ).apply_symm_apply _
    change Good a τ ((Ψ (retract m₁ m₂ τ)).trans ((N (retract m₁ m₂ τ)).symm.trans (N τ)))
    rw [e]
    exact gΨ τ hτ
  · intro τ hτ hge
    obtain ⟨hσΨ,hσN⟩ := hov (retract_mem hm hge)
    exact G.trans (gΨ _ hσΨ) (G.trans (G.symm (gN _ hσN)) (gN τ hτ))

/-- **Chain of jointly smooth families for a transported relation.** -/
theorem Transport.exists_chain (G : Transport Good) {A B : ℝ} (hAB : A ≤ B)
    (hloc : ∀ τ₀ ∈ Icc A B, ∃ δ > 0, ∃ N : ℝ → E ≃ₘ[ℝ] E,
      ContDiff ℝ ∞ (fun p : ℝ × E => N p.1 p.2) ∧ ∀ τ, |τ - τ₀| < δ → Good τ₀ τ (N τ)) :
    ∃ Ψ : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun p : ℝ × E => Ψ p.1 p.2) ∧
      ∀ τ ∈ Icc A B, Good A τ (Ψ τ) := by
  choose δ hδ N hN hNg using hloc
  have hcover : Icc A B ⊆ ⋃ x : Icc A B, ball (x : ℝ) (δ x x.property) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hδ x hx)⟩
  obtain ⟨ℓ,hℓ,hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun x : Icc A B => isOpen_ball (x := (x : ℝ)) (ε := δ x x.property)) hcover
  have uniform : ∀ x ∈ Icc A B, ∃ y : ℝ, ∃ M : ℝ → E ≃ₘ[ℝ] E,
      ContDiff ℝ ∞ (fun p : ℝ × E => M p.1 p.2) ∧ ∀ τ, |τ - x| < ℓ → Good y τ (M τ) := by
    intro x hx
    obtain ⟨y,hy⟩ := hleb x hx
    refine ⟨y,N y y.property,hN y y.property,fun τ hτ => hNg y y.property τ ?_⟩
    have hmem : τ ∈ ball (y : ℝ) (δ y y.property) :=
      hy (by rwa [mem_ball,Real.dist_eq])
    rwa [mem_ball,Real.dist_eq] at hmem
  have step : ∀ k : ℕ, ∃ Ψ : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun p : ℝ × E => Ψ p.1 p.2) ∧
      ∀ τ ∈ Icc A B, τ ≤ A + ((k : ℝ) + 1)*(ℓ/2) → Good A τ (Ψ τ) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨y,M,hM,hMg⟩ := uniform A (left_mem_Icc.mpr hAB)
      have hyA : Good A y (M A).symm :=
        G.symm (hMg A (by rw [sub_self,abs_zero]; exact hℓ))
      refine ⟨fun τ => (M A).symm.trans (M τ),?_,?_⟩
      · change ContDiff ℝ ∞ (fun p : ℝ × E => M p.1 ((M A).symm p.2))
        exact hM.comp (contDiff_fst.prodMk ((M A).symm.contDiff.comp contDiff_snd))
      · intro τ hτ hle
        apply G.trans hyA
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
        obtain ⟨y,M,hM,hMg⟩ := uniform (A + ((k : ℝ) + 1)*(ℓ/2)) ⟨by linarith,hB.le⟩
        obtain ⟨Ψ',hΨ',hbefore,hafter⟩ := G.exists_extension (a := A) (y := y) hΨ hM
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
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutChain.Transport.exists_extension,
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutChain.Transport.exists_chain] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
