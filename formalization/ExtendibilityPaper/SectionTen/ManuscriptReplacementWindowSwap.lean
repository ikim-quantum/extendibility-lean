import ExtendibilityPaper.SectionTen.GroundPreparationReplacementExtendibility
import ExtendibilityPaper.SectionTen.GroundPreparationWindowSwap

/-! Exchange of the two hemispheres for the smooth replacement.

Theorem 10.16 tests LTQO on the upper collar `D̃Ẽ = Ba_a(f̃(S_+))` of the
replacement configuration. Ground-state growth retains the lower side of a
gate. The standard family is invariant under exchanging the hemispheres, so
the gate `λ(r₀, f)` is also served by a replacement `g̃` of the exchanged pair:
its configuration `λ(a, g̃)` with `B` and `D` exchanged is stronger than
`λ(r₀, f)`, has the same support and the same enclosed part `C`, and its
retained side is the upper collar of `g̃`. The scales are unchanged. -/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.MicroRecipe

namespace Configuration
variable {X : Type*}

/-- The configuration with the roles of `B` and `D` exchanged. -/
def exchange (q : Configuration X) : Configuration X where
  B := q.D
  C := q.C
  D := q.B
  E := q.E
  disjoint_BC := q.disjoint_CD.symm
  disjoint_BD := q.disjoint_BD.symm
  disjoint_BE := q.disjoint_DE
  disjoint_CD := q.disjoint_BC.symm
  disjoint_CE := q.disjoint_CE
  disjoint_DE := q.disjoint_BE

@[simp] theorem exchange_B (q : Configuration X) : q.exchange.B = q.D := rfl
@[simp] theorem exchange_C (q : Configuration X) : q.exchange.C = q.C := rfl
theorem exchange_input (q : Configuration X) : q.exchange.input = q.discardedSide := rfl
theorem exchange_discardedSide (q : Configuration X) : q.exchange.discardedSide = q.input := rfl

theorem exchange_support (q : Configuration X) : q.exchange.support = q.support := by
  ext x
  simp only [support, exchange, mem_union]
  tauto

end Configuration

namespace HalfLipschitzPair
variable {n : ℕ} {R : ℝ} (p : HalfLipschitzPair n R)

/-- The input of the exchanged pair is the discarded side of the original. -/
theorem swap_configuration_input (a : ℝ) :
    (p.swap.configuration a).input = (p.configuration a).discardedSide := by
  rw [configuration, configuration, Configuration.fromRegions_input,
    Configuration.fromRegions_discardedSide, swap_lowerSheet]

/-- Both pairs enclose the same region away from the two collars. -/
theorem swap_configuration_C (a : ℝ) :
    (p.swap.configuration a).C = (p.configuration a).C := by
  rw [configuration, configuration, Configuration.fromRegions_C, Configuration.fromRegions_C,
    swap_interior, swap_lowerSheet, swap_upperSheet, union_comm]

end HalfLipschitzPair
end ExtendibilityPaper.Geometry.MicroRecipe

namespace ExtendibilityPaper.SectionTen
open Geometry Geometry.MicroRecipe

variable {n : ℕ} {R : ℝ}

/-- A replacement of the exchanged pair, with `B` and `D` exchanged, is
stronger than the original gate at every admissible thickness. -/
theorem IsSmoothReplacement.exchange_stronger {G : SmoothDiskEmbedding (n+1)}
    {f : HalfLipschitzPair n R} {r₀ b : ℝ} (hG : IsSmoothReplacement G f.swap r₀)
    (hb : 0 < b) (hb' : b ≤ rawRecipeReplacementConstant n*r₀) :
    (G.configuration (Fin.last n) b).exchange.Stronger (f.configuration r₀) := by
  have h := hG.stronger b hb hb'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Configuration.exchange_input, ← f.swap_discardedSide r₀]
    exact h.discarded_subset
  · rw [Configuration.exchange_discardedSide, ← f.swap_configuration_input r₀]
    exact h.input_subset
  · rw [Configuration.exchange_C, ← f.swap_configuration_C r₀]
    exact h.interior_subset
  · rw [Configuration.exchange_support, ← f.swap_support r₀]
    exact h.support_subset

/-- The upper collar `D̃Ẽ = Ba_a(g̃(S_+))` of a replacement of the exchanged
pair, thickened by `ℓ`, lies in the input `BE` of the original gate. -/
theorem IsSmoothReplacement.upper_collar_subset_input {G : SmoothDiskEmbedding (n+1)}
    {f : HalfLipschitzPair n R} {r₀ a ℓ : ℝ} (hG : IsSmoothReplacement G f.swap r₀)
    (ha : 0 < a) (hℓ : 0 < ℓ) (hsize : a + ℓ ≤ rawRecipeReplacementConstant n*r₀) :
    thickening ℓ (G.configuration (Fin.last n) a).discardedSide ⊆
      (f.configuration r₀).input := by
  rw [← f.swap_discardedSide r₀]
  exact (G.thickening_discardedSide_subset _ a ℓ).trans
    (hG.stronger (a+ℓ) (by linarith) hsize).discarded_subset

/-- The LTQO region `D̃Ẽ = Ba_a(f̃(S_+))` of Theorem 10.16 and its collar are
topological balls whenever `a + ℓ` is below the tameness radius. -/
theorem IsSmoothReplacement.upper_windows_are_balls {F : SmoothDiskEmbedding (n+1)}
    {f : HalfLipschitzPair n R} {r₀ a ℓ : ℝ} (hF : IsSmoothReplacement F f r₀)
    (ha : 0 < a) (hℓ : 0 < ℓ) (hsize : a + ℓ < 2*rawRecipeReplacementConstant n*r₀) :
    Nonempty ((F.configuration (Fin.last n) a).discardedSide ≃ₜ ball (0 : Ambient (n+1)) 1) ∧
      Nonempty (thickening ℓ (F.configuration (Fin.last n) a).discardedSide ≃ₜ
        ball (0 : Ambient (n+1)) 1) := by
  constructor
  · rw [F.configuration_discardedSide]
    exact open_upper_neighborhood_ball F _ hF.tame hF.reach ha (by linarith)
  · rw [F.configuration_discardedSide, thickening_thickening hℓ ha]
    exact open_upper_neighborhood_ball F _ hF.tame hF.reach (by linarith) (by linarith)

/-- The range gap of the exchanged replacement configuration. -/
theorem exchange_configuration_gap (G : SmoothDiskEmbedding (n+1)) {a : ℝ} (ha : 0 < a)
    {x y : Ambient (n+1)} (hx : x ∈ (G.configuration (Fin.last n) a).exchange.C)
    (hxy : dist x y < a) : y ∈ (G.configuration (Fin.last n) a).exchange.support := by
  rw [Configuration.exchange_support]
  exact G.configuration_gap _ ha hx hxy

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionTen.IsSmoothReplacement.exchange_stronger,
      ``ExtendibilityPaper.SectionTen.IsSmoothReplacement.upper_collar_subset_input,
      ``ExtendibilityPaper.SectionTen.IsSmoothReplacement.upper_windows_are_balls,
      ``ExtendibilityPaper.SectionTen.exchange_configuration_gap] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
