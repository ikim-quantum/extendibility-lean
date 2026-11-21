import ExtendibilityPaper.Geometry.RawFamilyParametricNormalEmbedding
import ExtendibilityPaper.Geometry.RawFamilyParametricStripOpen
import ExtendibilityPaper.Geometry.OutwardNormalFamilyLift

/-! A compact jointly smooth family of raw immersions has one genuine
positive tame radius. Both curvature and all inward-collar fields are
constructed from the raw family and one reference source collar. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [T2Space M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
  [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
variable {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
variable {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [CompactSpace P] [T2Space P]

section BoundaryCompact
variable [CompactSpace N] [T2Space N]

/-- A single actual radius controls curvature and genuine inward collars
for every member of the compact raw smooth family. -/
theorem exists_uniform_inducedNormal_collars
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : P → ImmersedRegion d M N) (hb : ∀ p, f.boundary = (g p).boundary)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
      (fun p : P × M => (g p.1).map p.2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p,
      (g p).CurvatureBound (u.inducedNormal hR (g p) (hb p)) ε ∧
      Nonempty ((g p).InnerNormalCollar (u.inducedNormal hR (g p) (hb p)) ε) := by
  obtain ⟨a, L, ha, _, hLs, hE, hzero, hphys⟩ :=
    u.exists_uniform_parametric_closed_normal_embedding hR g hb hF
  obtain ⟨κ, hκ, hcurv⟩ := u.exists_uniform_inducedNormal_curvatureBound hR g hb hF
  let ε := min (a / 2) κ
  have hε : 0 < ε := lt_min (half_pos ha) hκ
  have hεa : ε < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  have hεκ : ε ≤ κ := min_le_right _ _
  have hsub : (univ : Set N) ×ˢ Ico 0 ε ⊆ univ ×ˢ Icc 0 a :=
    fun q hq => ⟨hq.1, hq.2.1, (hq.2.2.trans hεa).le⟩
  refine ⟨ε, hε, ?_⟩
  intro p
  have hopen := u.normalLift_isOpenEmbedding_of_curvature hR (g p) (hb p)
    ha hε hεa hεκ (hcurv p) (fun z : N × ℝ => L ((p, z.1), z.2))
    (hLs p) (hE p).isEmbedding (hzero p) (hphys p)
  exact ⟨(hcurv p).mono hεκ,
    ⟨u.normalCollarOfOpenLift ε (fun z : N × ℝ => L ((p, z.1), z.2)) hopen
      (g p) (u.inducedNormal hR (g p) (hb p)) (hcurv p) hκ hεκ
      ((hLs p).mono hsub) (hzero p)
      (fun n t ht => (hphys p n t ⟨ht.1, (ht.2.trans hεa).le⟩).2)⟩⟩

/-- Uniform tameness is a consequence of raw joint smoothness, compactness,
and a single reference source collar; it is not an additional family premise. -/
theorem exists_uniform_isTame
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : P → ImmersedRegion d M N) (hb : ∀ p, f.boundary = (g p).boundary)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
      (fun p : P × M => (g p.1).map p.2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p, (g p).IsTame ε := by
  obtain ⟨ε, hε, hc⟩ := u.exists_uniform_inducedNormal_collars hR g hb hF
  exact ⟨ε, hε, fun p => ⟨hε, u.inducedNormal hR (g p) (hb p), hc p⟩⟩

variable [IsManifold (𝓡∂ d) ∞ M]

/-- The same raw compact family lifts continuously to the genuine fixed
radius parameter space, with its original immersions unchanged. -/
theorem exists_uniform_tame_family
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : P → ImmersedRegion d M N) (hb : ∀ p, f.boundary = (g p).boundary)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
      (fun p : P × M => (g p.1).map p.2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ p : P → TameParameterSpace.Point f.boundary ε,
      Continuous p ∧ ∀ q, (p q).f = g q := by
  obtain ⟨ε, hε, ht⟩ := u.exists_uniform_isTame hR g hb hF
  exact ⟨ε, hε, (fun q => TameParameterSpace.Point.ofTame (g q) (hb q).symm (ht q)),
    TameParameterSpace.Point.continuous_ofTame_family g (fun q => (hb q).symm) ht hF,
    fun _ => rfl⟩

end BoundaryCompact

/-- Compactness and separation of the boundary follow from the genuine
boundary embedding of a compact Hausdorff source. -/
theorem exists_uniform_isTame_of_compact_source
    [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M]
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : P → ImmersedRegion d M N) (hb : ∀ p, f.boundary = (g p).boundary)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
      (fun p : P × M => (g p.1).map p.2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p, (g p).IsTame ε := by
  let : CompactSpace N := f.boundary.compactSpace
  let : T2Space N := f.boundary.embedding.t2Space
  exact u.exists_uniform_isTame hR g hb hF

end ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_inducedNormal_collars,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_isTame,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_tame_family,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_isTame_of_compact_source] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
