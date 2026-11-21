import ExtendibilityPaper.SectionNine.ReverseGeneralArmsProposition
import ExtendibilityPaper.SectionNine.ReverseEquatorMaterialInsideOut

/-! # Proposition 9.12 for arbitrary arms whose core has a polar chart

A polar chart of the core of the arm data is a diffeomorphism `Θ` of the
ambient space which maps the closed unit ball onto the core `C`, together
with a pole `e` and a depth `0 < ε ≤ 1/2`, such that the closure of `B`
meets the core only in the image of the open cap of the unit sphere of
height less than `-ε`, and the closure of `D` only in the image of the
open cap of height greater than `ε`. So the two attaching faces of the
core lie in two opposite caps of round coordinates of the core, separated
by an equatorial band.

For arm data with a polar chart, the hole of the first arm is the whole
exterior of the core near the cap about `e` of depth `ε`: a core point off
the closure of `B` has a neighbourhood in the open filling which misses
the closure of `B`, and by the arm identity every point of it off the core
lies in the open hole. In the same way the hole of the second arm is the
exterior of the core near the cap about `-e`. These are the hypotheses of
the inside-out presentation of the doubled source, which therefore applies
to the bridge of the arm data in the coordinates of its outer ball: the
bridge is embedded onto the core with two open smooth disks removed.

Hence Proposition 9.12 holds for arbitrary arms whose core has a polar
chart, with no hypothesis on the smooth type of the bridge. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
open Set Function Metric Topology
open scoped Manifold ContDiff InnerProductSpace

namespace ExtendibilityPaper.SectionNine.ReverseGeneralArms
open ExtendibilityPaper.Geometry MicroRecipe
open ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.SectionNine.ReverseArmSourceCut
open ExtendibilityPaper.SectionNine.ReverseActualArmSource
open ExtendibilityPaper.SectionNine.ReverseEquatorMaterial

section Polar
variable {d : ℕ} [NeZero d]

/-- A polar chart of the core: round coordinates `Θ` of the core in which
the closure of `B` meets the core below the height `-ε` and the closure of
`D` meets it above the height `ε`. -/
structure PolarCore (q : Configuration (Ambient d))
    (Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (e : Ambient d) (ε : ℝ) : Prop where
  core : Θ '' closedBall 0 1 = q.C
  pole : ‖e‖ = 1
  depth_pos : 0 < ε
  depth_le : ε ≤ 1 / 2
  lower : ∀ b : Ambient d, ‖b‖ = 1 → Θ b ∈ closure q.B → ⟪e,b⟫_ℝ < -ε
  upper : ∀ b : Ambient d, ‖b‖ = 1 → Θ b ∈ closure q.D → ε < ⟪e,b⟫_ℝ

variable {F K : SmoothDiskEmbedding d} {G : Bool → SmoothDiskEmbedding d}
  {q : Configuration (Ambient d)} {Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞}
  {e : Ambient d} {ε : ℝ}

/-- A hole of the arm data misses the open core. -/
theorem ArmData.hole_disjoint_core (D : ArmData F K G q) (core : Θ '' closedBall 0 1 = q.C)
    (k : Bool) : Disjoint (G k).image (Θ '' ball 0 1) := by
  have openBall : IsOpen (Θ '' ball (0 : Ambient d) 1) := Θ.toHomeomorph.isOpenMap _ isOpen_ball
  have sub : Θ '' ball (0 : Ambient d) 1 ⊆ q.C := by
    rw [← core]
    exact image_mono ball_subset_closedBall
  apply disjoint_left.mpr
  intro g hg hb
  rw [← (G k).closure_interior_image] at hg
  obtain ⟨z,zb,zG⟩ := mem_closure_iff.mp hg _ openBall hb
  exact (D.core_armSet k (sub zb)).2 zG

/-- Near a core point off the closure of `B` the hole of the first arm is
the exterior of the core, and near a core point off the closure of `D` the
hole of the second arm is. -/
theorem ArmData.exterior_near_core (D : ArmData F K G q) :
    (q.support ∩ (closure q.B)ᶜ) \ q.C ⊆ (G false).image ∧
      (q.support ∩ (closure q.D)ᶜ) \ q.C ⊆ (G true).image := by
  constructor
  · rintro y ⟨⟨ys,yB⟩,yC⟩
    by_contra out
    have arm : y ∈ armSet F G false :=
      ⟨D.filling_outer (D.support_filling ys),fun h => out (interior_subset h)⟩
    rw [D.armSet_false] at arm
    rcases arm with (h | h) | h
    · exact h.2 ys
    · exact yB h
    · exact yC h
  · rintro y ⟨⟨ys,yD⟩,yC⟩
    by_contra out
    have arm : y ∈ armSet F G true :=
      ⟨D.filling_outer (D.support_filling ys),fun h => out (interior_subset h)⟩
    rw [D.armSet_true] at arm
    rcases arm with (h | h) | h
    · exact h.2 ys
    · exact yD h
    · exact yC h

/-- The hole of the first arm is the exterior of the core near the cap
about the pole. -/
theorem ArmData.capExterior_first (D : ArmData F K G q) (X : PolarCore q Θ e ε) :
    CapExterior (G false) Θ e ε := by
  refine ⟨D.hole_disjoint_core X.core false,q.support ∩ (closure q.B)ᶜ,
    D.open_support.inter isClosed_closure.isOpen_compl,?_,?_⟩
  · intro u hu high
    have inC : Θ u ∈ q.C := by
      rw [← X.core]
      exact ⟨u,mem_closedBall_zero_iff.mpr hu.le,rfl⟩
    refine ⟨ArmData.core_support q inC,fun hB => ?_⟩
    have := X.lower u hu hB
    linarith
  · rw [X.core]
    exact D.exterior_near_core.1

/-- The hole of the second arm is the exterior of the core near the cap
about the opposite pole. -/
theorem ArmData.capExterior_second (D : ArmData F K G q) (X : PolarCore q Θ e ε) :
    CapExterior (G true) Θ (-e) ε := by
  refine ⟨D.hole_disjoint_core X.core true,q.support ∩ (closure q.D)ᶜ,
    D.open_support.inter isClosed_closure.isOpen_compl,?_,?_⟩
  · intro u hu high
    have inC : Θ u ∈ q.C := by
      rw [← X.core]
      exact ⟨u,mem_closedBall_zero_iff.mpr hu.le,rfl⟩
    refine ⟨ArmData.core_support q inC,fun hD => ?_⟩
    have := X.upper u hu hD
    rw [inner_neg_left] at high
    linarith
  · rw [X.core]
    exact D.exterior_near_core.2

/-- A cap exterior in other ambient coordinates. -/
theorem capExterior_postcompose {H : SmoothDiskEmbedding d} {n : Ambient d}
    (X : CapExterior H Θ n ε) (Φ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) :
    CapExterior (H.postcompose Φ) (Θ.trans Φ) n ε := by
  obtain ⟨U,openU,cap,ext⟩ := X.exterior
  have image : (H.postcompose Φ).image = Φ '' H.image := SmoothDiskEmbedding.postcompose_image _ _
  refine ⟨?_,Φ.symm ⁻¹' U,openU.preimage Φ.symm.continuous,?_,?_⟩
  · rw [image]
    apply disjoint_left.mpr
    rintro _ ⟨g,hg,rfl⟩ ⟨b,hb,eq⟩
    have same : Θ b = g := Φ.injective eq
    exact disjoint_left.mp X.disjoint hg ⟨b,hb,same⟩
  · intro u hu high
    change Φ.symm (Φ (Θ u)) ∈ U
    rw [Φ.symm_apply_apply]
    exact cap u hu high
  · rintro y ⟨yU,out⟩
    rw [image]
    refine ⟨Φ.symm y,ext ⟨yU,?_⟩,Φ.apply_symm_apply y⟩
    rintro ⟨b,hb,eq⟩
    apply out
    refine ⟨b,hb,?_⟩
    change Φ (Θ b) = y
    rw [eq, Φ.apply_symm_apply]

end Polar

section Presentation
variable {m : ℕ} [NeZero m] {F K : SmoothDiskEmbedding (m+1)}
  {G : Bool → SmoothDiskEmbedding (m+1)} {q : Configuration (Ambient (m+1))}
  (Ψ : Diffeomorph (𝓡 (m+1)) (𝓡 (m+1)) (Ambient (m+1)) (Ambient (m+1)) ∞)
  (hΨ : Ψ '' closedBall 0 1 = F.image) (D : ArmData F K G q)
  {Θ : Diffeomorph (𝓡 (m+1)) (𝓡 (m+1)) (Ambient (m+1)) (Ambient (m+1)) ∞}
  {e : Ambient (m+1)} {ε : ℝ}

/-- The bridge of arm data whose core has a polar chart is a disk with two
holes: its source is embedded, by a smooth immersion for its halfspace
atlas, onto the core in the coordinates of the outer ball with two open
smooth disks removed. -/
theorem exists_puncturedPresentation_of_polarCore (X : PolarCore q Θ e ε) :
    letI := (pair Ψ hΨ D).atlas.chartedSpace
    letI := (pair Ψ hΨ D).atlas.boundaryChartedSpace
    Nonempty (PuncturedPresentation (m+1) (pair Ψ hΨ D).Source (pair Ψ hΨ D).atlas.Boundary) := by
  have coreEq : (Θ.trans Ψ.symm) '' closedBall 0 1 = (pair Ψ hΨ D).core := by
    rw [pair_core]
    ext x
    constructor
    · rintro ⟨b,hb,rfl⟩
      change Ψ (Ψ.symm (Θ b)) ∈ q.C
      rw [Ψ.apply_symm_apply, ← X.core]
      exact ⟨b,hb,rfl⟩
    · intro hx
      have mem : Ψ x ∈ Θ '' closedBall 0 1 := by
        rw [X.core]
        exact hx
      obtain ⟨b,hb,eq⟩ := mem
      refine ⟨b,hb,?_⟩
      change Ψ.symm (Θ b) = x
      rw [eq, Ψ.symm_apply_apply]
  have coreInside : (pair Ψ hΨ D).core ⊆ ball (pair Ψ hΨ D).center (pair Ψ hΨ D).radius := by
    intro x hx
    have inC : Ψ x ∈ q.C := hx
    have inK : Ψ x ∈ interior K.image := by
      rw [D.filling_interior]
      exact ArmData.core_support q inC
    exact (mem_outer_interior_iff Ψ hΨ x).mp (interior_mono D.filling_outer inK)
  have holeInside : ∀ k, (modelHole Ψ G k).image ⊆
      ball (pair Ψ hΨ D).center (pair Ψ hΨ D).radius := by
    intro k x hx
    have inG := (mem_modelHole_iff Ψ k x).mp hx
    exact (mem_outer_interior_iff Ψ hΨ x).mp (D.nested (D.hole k inG))
  obtain ⟨Q,_⟩ := exists_puncturedPresentation_of_caps (pair Ψ hΨ D) (modelHole Ψ G)
    (Θ.trans Ψ.symm) e X.pole X.depth_pos X.depth_le (fun k => pair_sheet Ψ hΨ D k) coreEq
    coreInside holeInside (capExterior_postcompose (D.capExterior_first X) Ψ.symm)
    (capExterior_postcompose (D.capExterior_second X) Ψ.symm)
  exact ⟨Q⟩

end Presentation
end ExtendibilityPaper.SectionNine.ReverseGeneralArms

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
/-- Proposition 9.12 for arbitrary arms whose core has a polar chart. The
hypotheses are those of `reverse_extendible_of_general_arms` without the
unmarked presentation of the bridge, which is constructed from the polar
chart of the core. -/
theorem reverse_extendible_of_polar_arms
    {Θ : Diffeomorph (𝓡 (n₀+2)) (𝓡 (n₀+2)) (Geometry.Ambient (n₀+2)) (Geometry.Ambient (n₀+2)) ∞}
    {e : Geometry.Ambient (n₀+2)} {ε : ℝ} (X : PolarCore q Θ e ε) :
    letI := (pair Ψ hΨ D).atlas.chartedSpace
    letI := (pair Ψ hΨ D).atlas.boundaryChartedSpace
    ∀ {ν : (bridge Ψ hΨ D).UnitNormal} {R r : ℝ} (w : (bridge Ψ hΨ D).InnerNormalCollar ν R)
      (hc : (bridge Ψ hΨ D).CurvatureBound ν R)
      (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))) (hR : 0<R) (hr : 0 < r)
      (hs : r≤(MainScales.constants (n₀+2)).macroscopic*(R/8))
      (_ : A.IsTame R) (_ : ∀ k, (B k).IsTame R)
      (_ : ∀ k, MovingOuterCollar (B k) R (2*r))
      (_ : F.toImmersedRegion.IsTame R)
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
  intro ν R r w hc H hR hr hs tameA tb embedded ft p disksites bsite csite dsite
    micro hμ hmicro σ extendible step Dm dim
  obtain ⟨material⟩ := exists_puncturedPresentation_of_polarCore (m := n₀+1) Ψ hΨ D X
  exact reverse_extendible_of_general_arms F K G q D Ψ hΨ A hA injA rangeA innerA outerA B hB injB
    rangeB outerB w hc H hR hr hs tameA tb embedded ft material p disksites bsite csite dsite
    hμ hmicro σ extendible step Dm dim

end General
end ExtendibilityPaper.SectionNine.ReversePhysical

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseGeneralArms.ArmData.capExterior_first,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.ArmData.capExterior_second,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.capExterior_postcompose,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.exists_puncturedPresentation_of_polarCore,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_of_polar_arms] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_of_polar_arms
