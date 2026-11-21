import ExtendibilityPaper.Geometry.RawFamilyParametricInterval
import ExtendibilityPaper.Geometry.TameFamilyAmplification
import ExtendibilityPaper.Geometry.TameDilationPath
import ExtendibilityPaper.Geometry.TamePointMapExt
import ExtendibilityPaper.Geometry.TameParameterBuffer

/-!
# An embedded endpoint at a prescribed tame scale

A raw jointly smooth deformation supplies its own positive uniform tame
radius on the closed interval. One global dilation amplifies that radius to
the prescribed scale. An initial dilation path restores the exact original
parameter. The terminal physical embedding is retained under this dilation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
  [IsManifold (𝓡 (d - 1)) ∞ N]
variable {b : SmoothBoundary d M N} {Q : ℝ}

/-- A raw regular homotopy to an embedding produces an actual path at the
original prescribed scale, starting at the exact original tame point. -/
theorem exists_embedded_endpoint_path (p₀ : Point b Q)
    (g : ℝ → ImmersedRegion d M N) (hb : ∀ t, (g t).boundary = b)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun z : ℝ × M => (g z.1).map z.2))
    (hzero : g 0 = p₀.f) (hone : IsEmbedding (g 1).map) :
    ∃ s : ℝ, 1 ≤ s ∧ ∃ p₁ : Point b Q, ∃ _γ : Path p₀ p₁,
      (∀ x, p₁.f.map x = s • (g 1).map x) ∧ IsClosedEmbedding p₁.f.map := by
  have hex := p₀.collar.exists_uniform_tame_unitInterval p₀.positive g
    (fun t => p₀.boundary_eq.trans (hb t).symm) hF
  rw [p₀.boundary_eq] at hex
  obtain ⟨ε,hε,p,hp,hpf⟩ := hex
  let s := amplifyFactor ε Q
  have hs : 1 ≤ s := one_le_amplifyFactor ε Q
  let q : unitInterval → Point b Q := fun t => amplifyTo hε Q p₀.positive (p t)
  have hq : Continuous q := (continuous_amplifyTo hε Q p₀.positive).comp hp
  have hqmap (t : unitInterval) (x : M) : (q t).f.map x = s • (g t.val).map x := by
    rw [show (q t).f.map x = s • (p t).f.map x from amplifyTo_map hε Q p₀.positive (p t) x,
      hpf t]
  have hqzero : q 0 = p₀.dilationAt s hs := by
    apply eq_of_map_eq
    intro x
    rw [hqmap,dilationAt_map]
    exact congrArg (fun f : ImmersedRegion d M N => s • f.map x) hzero
  let middle : Path (p₀.dilationAt s hs) (q 1) := {
    toFun := q
    continuous_toFun := hq
    source' := hqzero
    target' := rfl }
  refine ⟨s,hs,q 1,(p₀.dilationPath s hs).trans middle,hqmap 1,?_⟩
  apply (q 1).f.map.contMDiff.continuous.isClosedEmbedding
  intro x y hxy
  apply hone.injective
  have he : s • (g 1).map x = s • (g 1).map y :=
    (hqmap 1 x).symm.trans (hxy.trans (hqmap 1 y))
  exact smul_right_injective (M := Ambient d) (zero_lt_one.trans_le hs).ne' he

/-- The same actual path fits in one finite physical data window, including
all radius-Q balls around every point of a prescribed working completion. -/
theorem exists_embedded_endpoint_path_with_dataGuard (p₀ : Point b Q)
    (g : ℝ → ImmersedRegion d M N) (hb : ∀ t, (g t).boundary = b)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun z : ℝ × M => (g z.1).map z.2))
    (hzero : g 0 = p₀.f) (hone : IsEmbedding (g 1).map)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ s : ℝ, 1 ≤ s ∧ ∃ p₁ : Point b Q, ∃ γ : Path p₀ p₁, ∃ G > 0,
      (∀ x, p₁.f.map x = s • (g 1).map x) ∧ IsClosedEmbedding p₁.f.map ∧
      ∀ t, (γ t).HasDataBuffer (closedBall 0 G) a := by
  obtain ⟨s,hs,p₁,γ,hmap,hemb⟩ := p₀.exists_embedded_endpoint_path g hb hF hzero hone
  obtain ⟨G,hG,hbuffer⟩ := exists_uniform_dataGuard γ γ.continuous ha
  exact ⟨s,hs,p₁,γ,G,hG,hmap,hemb,hbuffer⟩

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_embedded_endpoint_path,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_embedded_endpoint_path_with_dataGuard] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
