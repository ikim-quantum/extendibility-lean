import ExtendibilityPaper.MainRelativeFamilyGuard
import ExtendibilityPaper.MainAnnulusScales

/-! # Compact-family guards at exactly the common main scale

A fixed radius-R/2 working completion bounds the whole compact geometric
family. The existing main scale constants already place every eight-radius
completion inside it. Only the enclosing physical ball depends on the
family; its scale ceiling is exactly the common macroscopic constant times R.
-/
noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameRelativeFiniteSource
open Geometry Geometry.TameParameterSpace Geometry.TameRelative
universe v w uP
variable {d:ℕ} [NeZero d]
variable {M:Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N:Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b:SmoothBoundary d M N} {R:ℝ} {fixed:Set N}
variable {P:Type uP} [TopologicalSpace P] [CompactSpace P]
variable (F:Reference b R fixed) (f:P→Region F) (hf:Continuous f)
variable (support:Set (Ambient d)) (hsupport:Bornology.IsBounded support)

include hf hsupport in
/-- The exact common scale ceiling is attainable for every compact family,
including empty families or supports, without any additional scale premise. -/
theorem exists_uniformFamilyGuardAtScale :
    ∃G:UniformFamilyGuard F f support,
      G.ceiling=(MainScales.constants d).macroscopic*R := by
  have hR:0<R:=F.base.positive
  obtain ⟨G,hG,hbuffer⟩:=exists_uniform_family_guard F f hf (R/2) (by positivity)
  obtain ⟨L,_hL,hLbound⟩:=hsupport.exists_pos_norm_le
  refine ⟨{
    radius:=max G L
    ceiling:=(MainScales.constants d).macroscopic*R
    radius_pos:=hG.trans_le (le_max_left _ _)
    ceiling_pos:=mul_pos (MainScales.constants d).macroscopic_pos hR
    support_subset:=?_
    scale_bound:=le_rfl
    buffer:=?_ },rfl⟩
  · intro x hx
    simpa only [Metric.mem_closedBall,dist_zero_right] using
      (hLbound x hx).trans (le_max_right G L)
  · intro r hr hscale x
    have hbudget:=MainScales.constants_annulus_scale hr hscale
    exact (hbuffer (8*r) (by linarith) x).mono
      (Metric.closedBall_subset_closedBall (le_max_left G L))

/-- One geometry-only guard whose ceiling is the unchanged main scale. -/
def uniformFamilyGuardAtScale : UniformFamilyGuard F f support :=
  Classical.choose (exists_uniformFamilyGuardAtScale F f hf support hsupport)

@[simp] theorem uniformFamilyGuardAtScale_ceiling :
    (uniformFamilyGuardAtScale F f hf support hsupport).ceiling=
      (MainScales.constants d).macroscopic*R :=
  Classical.choose_spec (exists_uniformFamilyGuardAtScale F f hf support hsupport)

/-- The guard accepts precisely the original common macroscopic bound. -/
theorem le_uniformFamilyGuardAtScale_ceiling_iff (r:ℝ) :
    r≤(uniformFamilyGuardAtScale F f hf support hsupport).ceiling ↔
      r≤(MainScales.constants d).macroscopic*R := by
  rw [uniformFamilyGuardAtScale_ceiling]

end ExtendibilityPaper.TameRelativeFiniteSource
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TameRelativeFiniteSource.exists_uniformFamilyGuardAtScale,
      ``ExtendibilityPaper.TameRelativeFiniteSource.uniformFamilyGuardAtScale,
      ``ExtendibilityPaper.TameRelativeFiniteSource.uniformFamilyGuardAtScale_ceiling,
      ``ExtendibilityPaper.TameRelativeFiniteSource.le_uniformFamilyGuardAtScale_ceiling_iff] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
