import ExtendibilityPaper.SectionNine.ReverseActualArmMarks
import ExtendibilityPaper.SectionNine.ReversePhysicalUnmarkedProposition

/-! Proposition 9.12 on the doubled source of the actual completed arms.

The source, its smooth structure, the physical immersion, the support
disk, the marks of the two annuli and of the two readout arms, the tube
pieces and all set identities between them are those constructed from
`CompletedArms`. None of them is a hypothesis.

The remaining hypotheses are of three kinds. The source is tame: it has a
unit normal with a curvature bound and an inward collar at the working
radius. The round parametrizations of the three shells are tame, the two
readout arms have moving outer collars, and the round outer ball is tame.
The source has an unmarked presentation as a disk with two holes. These
are stated on the constructed objects and are not derived here.

The spin labels are any site configuration which is compatible with the
physical configuration: its support consists of the sites in the closed
support, its core of the sites in the core, and its two attaching sets lie
in the closures of `B` and of `D`. Sites on interfaces may be labeled
either way. When no site lies on the frontier of the support the ambient
configuration of `q` itself is compatible. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry WorkingCollar TameParameterSpace TameStateFamily SectionEight
open ImmersedConstraints TameRelative FiniteSystem LocalPurifiabilityEntropy Matrix ImmersedStateRecovery
open BridgeFrame BridgeSpine GeometricCollar ReverseActualArmSource ReverseCompletedArm
universe u
variable {n₀ : ℕ}

section Wiring
variable (F : SmoothDiskEmbedding (n₀+2)) (i : Fin (n₀+2)) {a δ : ℝ}
  {J Gu Gl : SmoothDiskEmbedding (n₀+2)}
  {q : MicroRecipe.Configuration (Geometry.Ambient (n₀+2))} (CA : CompletedArms F i a δ J q Gu Gl)
  (ha : 0<a) (hδ : 0<δ) (hJ : J.image=q.C) {c : Geometry.Ambient (n₀+2)} {L : ℝ} (hL : 0<L)
  (big : closure q.support ⊆ ball c L)

local notation "P" => armPair F i CA ha hδ hJ hL big

/-- Proposition 9.12 for the doubled source of the actual completed arms
and any compatible site labels. The hypotheses after the completed arms
are the tameness of the source, of the three round shell parametrizations
and of the outer ball, the unmarked presentation of the source, and the
microscopic extendibility of the state. -/
theorem reverse_extendible_of_actual_arm_source {R₀ : ℝ} (tameF : F.IsTameBoundary R₀)
    (h4 : 4*a≤R₀) (X : ArmAnnuli c L q Gu Gl) :
    letI := (P).atlas.chartedSpace
    letI := (P).atlas.boundaryChartedSpace
    ∀ {ν : (P).region.UnitNormal} {R r : ℝ} (w : (P).region.InnerNormalCollar ν R)
      (hc : (P).region.CurvatureBound ν R)
      (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))) (hR : 0<R) (hr : 0 < r)
      (hs : r≤(MainScales.constants (n₀+2)).macroscopic*(R/8))
      (_ : X.shell.IsTame R) (_ : ∀ k, (X.arm k).IsTame R)
      (_ : ∀ k, MovingOuterCollar (X.arm k) R (2*r))
      (_ : (SmoothDiskEmbedding.round c L hL).toImmersedRegion.IsTame R)
      (_ : PuncturedPresentation (n₀+2) (P).Source (P).atlas.Boundary)
      (p : FiniteLocalAxioms.Configuration H.Site)
      (_ : ∀ s, s∈p.support ↔ H.position s∈closure q.support)
      (_ : ∀ s∈p.B, H.position s∈closure q.B) (_ : ∀ s, s∈p.C ↔ H.position s∈q.C)
      (_ : ∀ s∈p.D, H.position s∈closure q.D)
      {micro : ℝ} (_ : 0 < micro) (_ : micro≤(MainScales.constants (n₀+2)).microscopic*r)
      (σ : GlobalState H.siteBasis) (_ : MicroExtendible H σ micro r)
      (_ : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
      (D : ℕ) (_ : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D),
      ReverseExtendible ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState
        (σ.state p.support)) := by
  letI := (P).atlas.chartedSpace
  letI := (P).atlas.boundaryChartedSpace
  intro ν R r w hc H hR hr hs tameA tb embedded tameO material p disksites bsite csite dsite
    micro hμ hmicro σ extendible step D dim
  obtain ⟨K,imageK,interiorK⟩ := exists_support_disk F i CA ha tameF h4
  haveI : IsManifold (𝓡∂ (n₀+2)) ∞ (P).Source := (P).isManifold
  haveI : IsManifold (𝓡 ((n₀+2)-1)) ∞ (P).atlas.Boundary := (P).atlas.boundary_isManifold
  haveI : CompactSpace (P).atlas.Boundary := (P).atlas.compactSpace_boundary
  have openS : IsOpen q.support := isOpen_support F i CA ha
  have frontierK : frontier K.image=frontier q.support := by
    rw [openS.frontier_eq,frontier,K.isClosed_image.closure_eq,interiorK,imageK]
  have imageO : (SmoothDiskEmbedding.round c L hL).image=closedBall c L :=
    SmoothDiskEmbedding.round_image c L hL
  have insideFace : range K.boundaryMap=
      range (fun n : RoundBall.Boundary (n₀+2) => X.shell.map (n,0)) := by
    rw [K.boundaryMap_range_eq_frontier,frontierK,X.shell_inner]
  have adjacent : Disjoint (interior K.image) (range X.shell.map) := by
    rw [interiorK,X.shell_range]
    exact disjoint_left.mpr fun _ hx hy => hy.2 hx
  have core : (P).region.map '' (lowerPiece F i CA ha hδ hJ hL big ∪
      corePiece F i CA ha hδ hJ hL big ∪ upperPiece F i CA ha hδ hJ hL big) ⊆ K.image := by
    rw [imageK]
    exact physical_tube_subset F i CA ha hδ hJ hL big
  have inside : range X.shell.map ⊆ (SmoothDiskEmbedding.round c L hL).image := by
    rw [X.shell_range,imageO]
    exact diff_subset
  have outer : range (SmoothDiskEmbedding.round c L hL).boundaryMap=
      range (fun z : RoundBall.Boundary (n₀+2) => X.shell.map (z,1)) := by
    rw [(SmoothDiskEmbedding.round c L hL).boundaryMap_range_eq_frontier,imageO,
      frontier_closedBall _ hL.ne',X.shell_outer]
  exact reverse_extendible_of_inward_arm_geometry w hc H hR hr hs K X.shell X.shell_boundary
    X.shell_injective tameA insideFace adjacent X.arm X.arm_boundary X.arm_injective tb embedded
    (annulusMark F i CA ha hδ hJ hL big X) (armMark F i CA ha hδ hJ hL big X)
    (fun _ _ => rfl) (fun _ _ => rfl) (rim_marks F i CA ha hδ hJ hL big X)
    (lowerPiece F i CA ha hδ hJ hL big) (corePiece F i CA ha hδ hJ hL big)
    (upperPiece F i CA ha hδ hJ hL big) core
    (left_marks F i CA ha hδ hJ hL big X) (right_marks F i CA ha hδ hJ hL big X)
    (lowerPiece_inter_upperPiece F i CA ha hδ hJ hL big)
    (glue_left F i CA ha hδ hJ hL big X) (glue_right F i CA ha hδ hJ hL big X) p
    (fun s => by rw [imageK]; exact disksites s)
    (fun s hs => (Set.ext_iff.mp (physical_lowerPiece F i CA ha hδ hJ hL big) _).mpr (bsite s hs))
    (fun s => (csite s).trans (Set.ext_iff.mp (physical_corePiece F i CA ha hδ hJ hL big) _).symm)
    (fun s hs => (Set.ext_iff.mp (physical_upperPiece F i CA ha hδ hJ hL big) _).mpr (dsite s hs))
    (marks_apart F i CA ha hδ hJ hL big X) hμ hmicro (SmoothDiskEmbedding.round c L hL) inside outer
    (isClosed_tube F i CA ha hδ hJ hL big) (marks_cover F i CA ha hδ hJ hL big X) tameO material
    σ extendible step D dim

/-- The same conclusion for the ambient site configuration of `q` itself,
when no site lies on the frontier of the support. -/
theorem reverse_extendible_of_actual_arm_source_ambient {R₀ : ℝ} (tameF : F.IsTameBoundary R₀)
    (h4 : 4*a≤R₀) (X : ArmAnnuli c L q Gu Gl) :
    letI := (P).atlas.chartedSpace
    letI := (P).atlas.boundaryChartedSpace
    ∀ {ν : (P).region.UnitNormal} {R r : ℝ} (w : (P).region.InnerNormalCollar ν R)
      (hc : (P).region.CurvatureBound ν R)
      (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))) (hR : 0<R) (hr : 0 < r)
      (hs : r≤(MainScales.constants (n₀+2)).macroscopic*(R/8))
      (_ : X.shell.IsTame R) (_ : ∀ k, (X.arm k).IsTame R)
      (_ : ∀ k, MovingOuterCollar (X.arm k) R (2*r))
      (_ : (SmoothDiskEmbedding.round c L hL).toImmersedRegion.IsTame R)
      (_ : PuncturedPresentation (n₀+2) (P).Source (P).atlas.Boundary)
      (_ : ∀ s : H.Site, H.position s∉frontier q.support)
      {micro : ℝ} (_ : 0 < micro) (_ : micro≤(MainScales.constants (n₀+2)).microscopic*r)
      (σ : GlobalState H.siteBasis) (_ : MicroExtendible H σ micro r)
      (_ : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
      (D : ℕ) (_ : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D),
      ReverseExtendible ((QChannel.reindex
        ((q.ambientConfiguration H (isBounded_ball.subset (subset_closure.trans big))).supportCoordinates
          H.siteBasis)).mapState
        (σ.state (q.ambientConfiguration H (isBounded_ball.subset (subset_closure.trans big))).support)) := by
  letI := (P).atlas.chartedSpace
  letI := (P).atlas.boundaryChartedSpace
  intro ν R r w hc H hR hr hs tameA tb embedded tameO material seamFree micro hμ hmicro σ
    extendible step D dim
  have hq : Bornology.IsBounded q.support := isBounded_ball.subset (subset_closure.trans big)
  have openS : IsOpen q.support := isOpen_support F i CA ha
  refine reverse_extendible_of_actual_arm_source F i CA ha hδ hJ hL big tameF h4 X w hc H hR hr hs
    tameA tb embedded tameO material (q.ambientConfiguration H hq) ?_ ?_ ?_ ?_ hμ hmicro σ extendible
    step D dim
  · intro s
    rw [MicroRecipe.Configuration.mem_ambientConfiguration_support]
    refine ⟨fun h => subset_closure h,fun h => ?_⟩
    by_contra out
    exact seamFree s (openS.frontier_eq ▸ ⟨h,out⟩)
  · intro s hs
    exact subset_closure ((MicroRecipe.Configuration.mem_ambientConfiguration_B q H hq s).mp hs)
  · intro s
    exact MicroRecipe.Configuration.mem_ambientConfiguration_C q H hq s
  · intro s hs
    exact subset_closure ((MicroRecipe.Configuration.mem_ambientConfiguration_D q H hq s).mp hs)

end Wiring
end ExtendibilityPaper.SectionNine.ReversePhysical

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_of_actual_arm_source,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_of_actual_arm_source_ambient] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_of_actual_arm_source_ambient
