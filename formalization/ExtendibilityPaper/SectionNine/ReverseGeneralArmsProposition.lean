import ExtendibilityPaper.SectionNine.ReverseGeneralArmsSource
import ExtendibilityPaper.SectionNine.ReversePhysicalUnmarkedProposition

/-! # Proposition 9.12 for arbitrary arm geometry

The hypotheses are those of the proposition as printed. The filling
`BCDE` is a smooth disk `K`, the outer ball `ABCDE` is a tame smooth disk `F`,
and the two arms `A₁BC`, `A₂CD` are `F` with an open
smooth disk removed, as recorded in `ArmData`. The annulus `A` and the two
arms are given by round parametrizations: `A` is an injective immersion of
the round annulus onto `F` with the open filling removed, with inner face
the boundary of the filling and outer face the boundary of `F`, and it is
tame; each arm is an injective immersion of the round annulus onto the
arm with outer face the boundary of `F`, it is tame and its hole face has
an embedded outer collar of width `2r`. The bridge `W` is the double of
the two arms along the core, constructed in `ReverseGeneralArmsSource`,
and it is tame: it has a unit normal with a curvature bound and an inward
collar at the same radius.

From these the theorem derives everything else that the reverse channel
uses: the two copies of the annulus and the two readout arms as marks on
the bridge, the tube pieces over the closures of `B` and `D` and over the
core, and all incidences between them. The spin labels are any site
configuration compatible with the regions: its support consists of the
sites in the closed filling, its core of the sites in `C`, and its two
attaching sets lie in the closures of `B` and of `D`.

One hypothesis is not geometric data of the proposition: an unmarked
presentation of the bridge as a disk with two holes. It is the input of
the nonemptiness of the separate sector of the bridge, where the
manuscript uses the deformation of an arbitrary standard tame bridge to
the distinguished one. It enters only through
`reverse_extendible_of_inward_arm_geometry`. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option linter.unusedVariables false
set_option maxHeartbeats 2300000
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry WorkingCollar TameParameterSpace TameStateFamily SectionEight
open ImmersedConstraints TameRelative FiniteSystem LocalPurifiabilityEntropy Matrix ImmersedStateRecovery
open BridgeFrame BridgeSpine GeometricCollar ReverseActualArmSource ReverseGeneralArms
universe u
variable {n₀ : ℕ}

section General
variable (F K : SmoothDiskEmbedding (n₀+2)) (G : Bool → SmoothDiskEmbedding (n₀+2))
  (q : MicroRecipe.Configuration (Geometry.Ambient (n₀+2))) (D : ArmData F K G q)
  (Ψ : Diffeomorph (𝓡 (n₀+2)) (𝓡 (n₀+2)) (Geometry.Ambient (n₀+2)) (Geometry.Ambient (n₀+2)) ∞)
  (hΨ : Ψ '' closedBall 0 1 = F.image)
  (A : Ann (n₀+2)) (hA : A.boundary = RoundAnnulus.boundary (n₀+2)) (injA : Injective A.map)
  (rangeA : range A.map = F.image \ interior K.image)
  (innerA : range (fun n : RoundBall.Boundary (n₀+2) => A.map (n,0)) = frontier K.image)
  (outerA : range (fun n : RoundBall.Boundary (n₀+2) => A.map (n,1)) = frontier F.image)
  (B : Bool → Ann (n₀+2)) (hB : ∀ k, (B k).boundary = RoundAnnulus.boundary (n₀+2))
  (injB : ∀ k, Injective (B k).map)
  (rangeB : ∀ k, range (B k).map = F.image \ interior (G k).image)
  (outerB : ∀ k, range (fun n : RoundBall.Boundary (n₀+2) => (B k).map (n,1)) = frontier F.image)

include hA injA rangeA innerA outerA hB injB rangeB outerB in
/-- Proposition 9.12 for arbitrary arms. For the arm data of the
proposition, round parametrizations of the annulus and of the two arms,
and the bridge constructed from them, the hypotheses are: the bridge is
tame at the radius `R`, the annulus and the two arms are tame at `R`, each
arm has an embedded outer collar of width `2r` at its hole face, the outer
ball is tame at `R`, the bridge has an unmarked presentation as a disk
with two holes, the site labels are compatible with the regions, and the
state is microscopically extendible. Then the marginal on `BCDE` is
reverse extendible. -/
theorem reverse_extendible_of_general_arms :
    letI := (pair Ψ hΨ D).atlas.chartedSpace
    letI := (pair Ψ hΨ D).atlas.boundaryChartedSpace
    ∀ {ν : (bridge Ψ hΨ D).UnitNormal} {R r : ℝ} (w : (bridge Ψ hΨ D).InnerNormalCollar ν R)
      (hc : (bridge Ψ hΨ D).CurvatureBound ν R)
      (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))) (hR : 0<R) (hr : 0 < r)
      (hs : r≤(MainScales.constants (n₀+2)).macroscopic*(R/8))
      (_ : A.IsTame R) (_ : ∀ k, (B k).IsTame R)
      (_ : ∀ k, MovingOuterCollar (B k) R (2*r))
      (_ : F.toImmersedRegion.IsTame R)
      (_ : PuncturedPresentation (n₀+2) (pair Ψ hΨ D).Source (pair Ψ hΨ D).atlas.Boundary)
      (p : FiniteLocalAxioms.Configuration H.Site)
      (_ : ∀ s, s∈p.support ↔ H.position s∈K.image)
      (_ : ∀ s∈p.B, H.position s∈closure q.B) (_ : ∀ s, s∈p.C ↔ H.position s∈q.C)
      (_ : ∀ s∈p.D, H.position s∈closure q.D)
      {micro : ℝ} (_ : 0 < micro) (_ : micro≤(MainScales.constants (n₀+2)).microscopic*r)
      (σ : GlobalState H.siteBasis) (_ : MicroExtendible H σ micro r)
      (_ : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
      (Dm : ℕ) (_ : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤Dm),
      ReverseExtendible ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState
        (σ.state p.support)) := by
  let := (pair Ψ hΨ D).atlas.chartedSpace
  let := (pair Ψ hΨ D).atlas.boundaryChartedSpace
  intro ν R r w hc H hR hr hs tameA tb embedded ft material p disksites bsite csite dsite
    micro hμ hmicro σ extendible step Dm dim
  have : IsManifold (𝓡∂ (n₀+2)) ∞ (pair Ψ hΨ D).Source := (pair Ψ hΨ D).isManifold
  have : IsManifold (𝓡 ((n₀+2)-1)) ∞ (pair Ψ hΨ D).atlas.Boundary :=
    (pair Ψ hΨ D).atlas.boundary_isManifold
  have : CompactSpace (pair Ψ hΨ D).atlas.Boundary := (pair Ψ hΨ D).atlas.compactSpace_boundary
  have Z := D.shape
  have rangeA' : range A.map = F.image \ q.support := by rw [rangeA, D.filling_interior]
  have subA (k : Bool) : range A.map ⊆ armSet F G k := by
    rw [rangeA']
    exact Z.annulus_sheet k
  have rangeB' (k : Bool) : range (B k).map = armSet F G k := rangeB k
  have rm (k : Bool) : range ((doubling Ψ hΨ D).mark k A (subA k)) =
      (doubling Ψ hΨ D).annulusPiece q.support k :=
    (doubling Ψ hΨ D).range_mark_annulus Z k A rangeA' (subA k)
  have rn (k : Bool) : range ((doubling Ψ hΨ D).mark k (B k) (rangeB' k).subset) =
      range ((doubling Ψ hΨ D).emb k) :=
    (doubling Ψ hΨ D).range_mark_arm k (B k) (rangeB' k)
  have face0 (k : Bool) : range (fun z : RoundBall.Boundary (n₀+2) =>
      (doubling Ψ hΨ D).mark k A (subA k) (z,0)) =
      (doubling Ψ hΨ D).emb k '' {x | x.val ∈ frontier q.support} := by
    rw [(doubling Ψ hΨ D).range_mark_face, innerA, D.frontier_filling]
  have insideFace : range K.boundaryMap=
      range (fun n : RoundBall.Boundary (n₀+2) => A.map (n,0)) := by
    rw [K.boundaryMap_range_eq_frontier, innerA]
  have adjacent : Disjoint (interior K.image) (range A.map) := by
    rw [rangeA]
    exact disjoint_left.mpr fun _ hx hy => hy.2 hx
  have rim (k : Bool) : range (fun z : RoundBall.Boundary (n₀+2) =>
      (doubling Ψ hΨ D).mark k A (subA k) (z,1)) =
      range (fun z : RoundBall.Boundary (n₀+2) =>
        (doubling Ψ hΨ D).mark k (B k) (rangeB' k).subset (z,1)) := by
    rw [(doubling Ψ hΨ D).range_mark_face, (doubling Ψ hΨ D).range_mark_face, outerA, outerB k]
  have core : (bridge Ψ hΨ D).map '' ((doubling Ψ hΨ D).lowerPiece (closure q.B) ∪
      (doubling Ψ hΨ D).corePiece ∪ (doubling Ψ hΨ D).upperPiece (closure q.D)) ⊆ K.image :=
    ((doubling Ψ hΨ D).phys_tube_subset (Bc := closure q.B) (Dc := closure q.D)).trans
      D.tube_filling
  have left : range ((doubling Ψ hΨ D).mark false (B false) (rangeB' false).subset) =
      range ((doubling Ψ hΨ D).mark false A (subA false)) ∪
        ((doubling Ψ hΨ D).lowerPiece (closure q.B) ∪ (doubling Ψ hΨ D).corePiece) := by
    rw [rn false, rm false]
    exact (doubling Ψ hΨ D).range_emb_false Z
  have right : range ((doubling Ψ hΨ D).mark true (B true) (rangeB' true).subset) =
      range ((doubling Ψ hΨ D).mark true A (subA true)) ∪
        ((doubling Ψ hΨ D).corePiece ∪ (doubling Ψ hΨ D).upperPiece (closure q.D)) := by
    rw [rn true, rm true]
    exact (doubling Ψ hΨ D).range_emb_true Z
  have glueL : range ((doubling Ψ hΨ D).mark false A (subA false)) ∩
      ((doubling Ψ hΨ D).lowerPiece (closure q.B) ∪ (doubling Ψ hΨ D).corePiece ∪
        (doubling Ψ hΨ D).upperPiece (closure q.D)) ⊆
      range (fun z : RoundBall.Boundary (n₀+2) => (doubling Ψ hΨ D).mark false A (subA false) (z,0)) ∩
        (doubling Ψ hΨ D).lowerPiece (closure q.B) := by
    rw [rm false, face0 false]
    exact (doubling Ψ hΨ D).annulusPiece_false_inter Z
  have glueR : range ((doubling Ψ hΨ D).mark true A (subA true)) ∩
      ((doubling Ψ hΨ D).lowerPiece (closure q.B) ∪ (doubling Ψ hΨ D).corePiece ∪
        (doubling Ψ hΨ D).upperPiece (closure q.D)) ⊆
      range (fun z : RoundBall.Boundary (n₀+2) => (doubling Ψ hΨ D).mark true A (subA true) (z,0)) ∩
        (doubling Ψ hΨ D).upperPiece (closure q.D) := by
    rw [rm true, face0 true]
    exact (doubling Ψ hΨ D).annulusPiece_true_inter Z
  have sep : Disjoint (range ((doubling Ψ hΨ D).mark false A (subA false)))
      (range ((doubling Ψ hΨ D).mark true A (subA true))) := by
    rw [rm false, rm true]
    exact (doubling Ψ hΨ D).annulusPiece_disjoint Z
  have inside : range A.map ⊆ F.image := by
    rw [rangeA]
    exact sdiff_subset
  have outer : range F.boundaryMap=
      range (fun z : RoundBall.Boundary (n₀+2) => A.map (z,1)) := by
    rw [F.boundaryMap_range_eq_frontier, outerA]
  have tubeClosed : IsClosed ((doubling Ψ hΨ D).lowerPiece (closure q.B) ∪
      (doubling Ψ hΨ D).corePiece ∪ (doubling Ψ hΨ D).upperPiece (closure q.D)) :=
    (doubling Ψ hΨ D).isClosed_tube Z
  have cover : ∀ x : (pair Ψ hΨ D).Source,
      x ∈ range ((doubling Ψ hΨ D).mark false A (subA false)) ∨
      x ∈ range ((doubling Ψ hΨ D).mark true A (subA true)) ∨
      x ∈ (doubling Ψ hΨ D).lowerPiece (closure q.B) ∪ (doubling Ψ hΨ D).corePiece ∪
        (doubling Ψ hΨ D).upperPiece (closure q.D) := by
    intro x
    rw [rm false, rm true]
    exact (doubling Ψ hΨ D).source_cover Z x
  exact reverse_extendible_of_inward_arm_geometry w hc H hR hr hs K A hA injA tameA insideFace
    adjacent B hB injB tb embedded
    (fun k => (doubling Ψ hΨ D).mark k A (subA k))
    (fun k => (doubling Ψ hΨ D).mark k (B k) (rangeB' k).subset)
    (fun k x => (doubling Ψ hΨ D).phys_mark k A (subA k) x)
    (fun k x => (doubling Ψ hΨ D).phys_mark k (B k) (rangeB' k).subset x) rim
    ((doubling Ψ hΨ D).lowerPiece (closure q.B)) (doubling Ψ hΨ D).corePiece
    ((doubling Ψ hΨ D).upperPiece (closure q.D)) core left right
    (doubling Ψ hΨ D).lowerPiece_inter_upperPiece glueL glueR p disksites
    (fun s hs => (Set.ext_iff.mp ((doubling Ψ hΨ D).phys_lowerPiece Z) _).mpr (bsite s hs))
    (fun s => (csite s).trans (Set.ext_iff.mp ((doubling Ψ hΨ D).phys_corePiece Z) _).symm)
    (fun s hs => (Set.ext_iff.mp ((doubling Ψ hΨ D).phys_upperPiece Z) _).mpr (dsite s hs))
    sep hμ hmicro F inside outer tubeClosed cover ft material σ extendible step Dm dim

include hA injA rangeA innerA outerA hB injB rangeB outerB in
/-- The same conclusion for the ambient site configuration of the regions
themselves, when no site lies on the frontier of the filling. -/
theorem reverse_extendible_of_general_arms_ambient :
    letI := (pair Ψ hΨ D).atlas.chartedSpace
    letI := (pair Ψ hΨ D).atlas.boundaryChartedSpace
    ∀ {ν : (bridge Ψ hΨ D).UnitNormal} {R r : ℝ} (w : (bridge Ψ hΨ D).InnerNormalCollar ν R)
      (hc : (bridge Ψ hΨ D).CurvatureBound ν R)
      (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))) (hR : 0<R) (hr : 0 < r)
      (hs : r≤(MainScales.constants (n₀+2)).macroscopic*(R/8))
      (_ : A.IsTame R) (_ : ∀ k, (B k).IsTame R)
      (_ : ∀ k, MovingOuterCollar (B k) R (2*r))
      (_ : F.toImmersedRegion.IsTame R)
      (_ : PuncturedPresentation (n₀+2) (pair Ψ hΨ D).Source (pair Ψ hΨ D).atlas.Boundary)
      (_ : ∀ s : H.Site, H.position s∉frontier K.image)
      {micro : ℝ} (_ : 0 < micro) (_ : micro≤(MainScales.constants (n₀+2)).microscopic*r)
      (σ : GlobalState H.siteBasis) (_ : MicroExtendible H σ micro r)
      (_ : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
      (Dm : ℕ) (_ : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤Dm),
      ReverseExtendible ((QChannel.reindex
        ((q.ambientConfiguration H (K.isCompact_image.isBounded.subset D.support_filling)).supportCoordinates
          H.siteBasis)).mapState
        (σ.state (q.ambientConfiguration H
          (K.isCompact_image.isBounded.subset D.support_filling)).support)) := by
  let := (pair Ψ hΨ D).atlas.chartedSpace
  let := (pair Ψ hΨ D).atlas.boundaryChartedSpace
  intro ν R r w hc H hR hr hs tameA tb embedded ft material seamFree micro hμ hmicro σ
    extendible step Dm dim
  have hq : Bornology.IsBounded q.support := K.isCompact_image.isBounded.subset D.support_filling
  refine reverse_extendible_of_general_arms F K G q D Ψ hΨ A hA injA rangeA innerA outerA B hB injB
    rangeB outerB w hc H hR hr hs tameA tb embedded ft material (q.ambientConfiguration H hq)
    ?_ ?_ ?_ ?_ hμ hmicro σ extendible step Dm dim
  · intro s
    rw [MicroRecipe.Configuration.mem_ambientConfiguration_support]
    refine ⟨fun h => D.support_filling h,fun h => ?_⟩
    by_contra out
    apply seamFree s
    rw [frontier, K.isClosed_image.closure_eq, D.filling_interior]
    exact ⟨h,out⟩
  · intro s hs
    exact subset_closure ((MicroRecipe.Configuration.mem_ambientConfiguration_B q H hq s).mp hs)
  · intro s
    exact MicroRecipe.Configuration.mem_ambientConfiguration_C q H hq s
  · intro s hs
    exact subset_closure ((MicroRecipe.Configuration.mem_ambientConfiguration_D q H hq s).mp hs)

end General
end ExtendibilityPaper.SectionNine.ReversePhysical

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_of_general_arms,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_of_general_arms_ambient] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_of_general_arms
