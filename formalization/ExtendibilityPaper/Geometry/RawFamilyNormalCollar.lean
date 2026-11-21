import ExtendibilityPaper.Geometry.RawFamilyNormalStripOpen

/-! A genuine positive inward collar and tameness for a raw immersion with
the same source boundary as one reference immersion. Every collar field,
including open image and smooth inverse, is derived. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar
variable {d:ℕ} [NeZero d]
variable {M:Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N:Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡 (d-1)) ∞ N]
variable {f:ImmersedRegion d M N} {normal:f.UnitNormal} {R:ℝ}

section BoundaryCompact
variable [CompactSpace N] [T2Space N] [T2Space M]

/-- One reference source collar suffices to construct a genuine inward
normal collar for every other raw immersion with the same source boundary. -/
theorem exists_inducedNormal_collar
    (u:f.InnerNormalCollar normal R) (hR:0<R)
    (g:ImmersedRegion d M N) (hb:f.boundary=g.boundary) :
    ∃ε:ℝ,0<ε ∧ g.CurvatureBound (u.inducedNormal hR g hb) ε ∧
      Nonempty (g.InnerNormalCollar (u.inducedNormal hR g hb) ε) := by
  obtain ⟨a,L,ha,hLs,hopen,hzero,hphys⟩ := u.exists_open_normal_lift hR g hb
  obtain ⟨κ,hκ,hcurv⟩ := u.exists_inducedNormal_curvatureBound hR g hb
  let ε := min a κ
  have hε : 0<ε := lt_min ha hκ
  have hεa : ε≤a := min_le_left _ _
  have hεκ : ε≤κ := min_le_right _ _
  have hsub : normalLiftSource (N:=N) ε ⊆ normalLiftSource a :=
    fun _ hp => hp.trans_le hεa
  have hinc : IsOpenEmbedding (Set.inclusion hsub) :=
    IsOpenEmbedding.inclusion hsub ((normalLiftSource_isOpen ε).preimage continuous_subtype_val)
  have hopenε : IsOpenEmbedding ((normalLiftSource ε).domRestrict (normalLiftForward L)) :=
    hopen.comp hinc
  have hstrip : (univ:Set N) ×ˢ Ico 0 ε ⊆ univ ×ˢ Ico 0 a :=
    fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans_le hεa⟩
  refine ⟨ε,hε,hcurv.mono hεκ,⟨u.normalCollarOfOpenLift ε L hopenε g
    (u.inducedNormal hR g hb) hcurv hκ hεκ (hLs.mono hstrip) hzero ?_⟩⟩
  intro n t ht
  exact (hphys n t ⟨ht.1,ht.2.trans_le hεa⟩).2

/-- Tameness at some actual positive radius is a consequence of the raw
immersion and the reference source collar, rather than a supplied premise. -/
theorem exists_isTame
    (u:f.InnerNormalCollar normal R) (hR:0<R)
    (g:ImmersedRegion d M N) (hb:f.boundary=g.boundary) :
    ∃ε:ℝ,g.IsTame ε := by
  obtain ⟨ε,hε,hc,hu⟩ := u.exists_inducedNormal_collar hR g hb
  exact ⟨ε,hε,u.inducedNormal hR g hb,hc,hu⟩

end BoundaryCompact

/-- For a compact Hausdorff source the required compact Hausdorff boundary
is itself derived from the actual closed boundary embedding. -/
theorem exists_isTame_of_compact_source [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
    (u:f.InnerNormalCollar normal R) (hR:0<R)
    (g:ImmersedRegion d M N) (hb:f.boundary=g.boundary) :
    ∃ε:ℝ,g.IsTame ε := by
  let : CompactSpace N := f.boundary.compactSpace
  let : T2Space N := f.boundary.embedding.t2Space
  exact u.exists_isTame hR g hb

end ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_inducedNormal_collar,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_isTame,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_isTame_of_compact_source] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
