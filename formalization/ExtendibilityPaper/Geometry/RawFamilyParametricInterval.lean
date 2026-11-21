import ExtendibilityPaper.Geometry.RawFamilyParametricNormalCollar
import Mathlib.Geometry.Manifold.Instances.Icc

/-! A raw smooth real-parameter deformation has one actual tame radius on
the full closed unit interval, including both endpoints. -/

noncomputable section
open Set Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
  [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- Restricting a genuinely jointly smooth real family to its actual closed
unit interval derives uniform tameness, without a supplied family radius. -/
theorem exists_uniform_isTame_unitInterval
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : ℝ → ImmersedRegion d M N) (hb : ∀ t, f.boundary = (g t).boundary)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun p : ℝ × M => (g p.1).map p.2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) 1, (g t).IsTame ε := by
  have hFs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun p : unitInterval × M => (g p.1.val).map p.2) :=
    hF.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨ε, hε, ht⟩ := u.exists_uniform_isTame_of_compact_source (IP := 𝓡∂ 1)
    hR (fun t : unitInterval => g t.val) (fun t => hb t.val) hFs
  exact ⟨ε, hε, fun t ht' => ht ⟨t, ht'⟩⟩

/-- The actual closed-interval deformation lifts continuously into one
fixed-radius tame parameter space, with its endpoint immersions unchanged. -/
theorem exists_uniform_tame_unitInterval
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : ℝ → ImmersedRegion d M N) (hb : ∀ t, f.boundary = (g t).boundary)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun p : ℝ × M => (g p.1).map p.2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ p : unitInterval → TameParameterSpace.Point f.boundary ε,
      Continuous p ∧ ∀ t, (p t).f = g t.val := by
  let : CompactSpace N := f.boundary.compactSpace
  let : T2Space N := f.boundary.embedding.t2Space
  apply u.exists_uniform_tame_family (IP := 𝓡∂ 1) hR
    (fun t : unitInterval => g t.val) (fun t => hb t.val)
  exact hF.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd)

end ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_isTame_unitInterval,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_tame_unitInterval] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
