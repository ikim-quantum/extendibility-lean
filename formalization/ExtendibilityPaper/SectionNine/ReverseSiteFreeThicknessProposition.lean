import ExtendibilityPaper.SectionNine.ReverseActualArmMarksProposition
import ExtendibilityPaper.SectionNine.ReverseSiteFreeThicknessRecipe
import ExtendibilityPaper.SectionNine.MixedReverse

/-! Proposition 9.12 on the actual completed arms without a condition on
the frontier of the support.

The first theorem is Proposition 9.12 for the ambient site configuration of
the completed arms, followed by reverse geometric monotonicity for the mixed
global state. Its conclusion is reverse extendibility of the ambient
reference of any configuration `p₀` that the arm configuration is stronger
than. The site condition is stated for the support of the configuration of
the disk `F` at the thickness `a`.

The second theorem selects the thickness. For a standard configuration `p`
the replacement disk `F` is fixed. For every spin system there is a
thickness `a` strictly between `m*r₀` and `2*m*r₀` with the completed arms
over `F` in all three forms, such that every completed-arm configuration at
this thickness that is stronger than `p.configuration` gives reverse
extendibility of the ambient reference of `p.configuration` itself. No
condition on the positions of the sites remains.

The hypotheses on the source, on the three round shell parametrizations and
on the outer ball are those of Proposition 9.12. They are stated at the
selected thickness and are not used in the selection. -/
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

/-- Reverse geometric monotonicity between the ambient references of two
configurations in the same mixed global state. -/
theorem reverseExtendible_ambient_of_stronger
    (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))) (σ : GlobalState H.siteBasis)
    {q p₀ : MicroRecipe.Configuration (Geometry.Ambient (n₀+2))} (hstrong : q.Stronger p₀)
    (hq : Bornology.IsBounded q.support) (hp₀ : Bornology.IsBounded p₀.support)
    (base : ReverseExtendible ((QChannel.reindex
      ((q.ambientConfiguration H hq).supportCoordinates H.siteBasis)).mapState
        (σ.state (q.ambientConfiguration H hq).support))) :
    ReverseExtendible ((QChannel.reindex
      ((p₀.ambientConfiguration H hp₀).supportCoordinates H.siteBasis)).mapState
        (σ.state (p₀.ambientConfiguration H hp₀).support)) := by
  have hS := hstrong.ambientConfiguration H hq hp₀
  have sub : (q.ambientConfiguration H hq).support ⊆ (p₀.ambientConfiguration H hp₀).support :=
    hS.support_subset.trans (Finset.Subset.refl _)
  have e₁ : physicalBCDE H.siteBasis (q.ambientConfiguration H hq) sub
      (σ.state (p₀.ambientConfiguration H hp₀).support) =
      (QChannel.reindex ((q.ambientConfiguration H hq).supportCoordinates H.siteBasis)).mapState
        (σ.state (q.ambientConfiguration H hq).support) := by
    change MarkovTensor.relabel _ (restrictState sub _) = _
    rw [σ.consistent sub]
    rfl
  have e₂ : physicalBCDE H.siteBasis (p₀.ambientConfiguration H hp₀) (Finset.Subset.refl _)
      (σ.state (p₀.ambientConfiguration H hp₀).support) =
      (QChannel.reindex ((p₀.ambientConfiguration H hp₀).supportCoordinates H.siteBasis)).mapState
        (σ.state (p₀.ambientConfiguration H hp₀).support) := by
    change MarkovTensor.relabel _ (restrictState (Finset.Subset.refl _) _) = _
    rw [σ.consistent (Finset.Subset.refl _)]
    rfl
  rw [← e₂]
  exact reverse_geometric_monotonicity_mixed H.siteBasis (Finset.Subset.refl _) hS _
    (by rw [e₁]; exact base)

section Wiring
variable (F : SmoothDiskEmbedding (n₀+2)) (i : Fin (n₀+2)) {a δ : ℝ}
  {J Gu Gl : SmoothDiskEmbedding (n₀+2)}
  {q : MicroRecipe.Configuration (Geometry.Ambient (n₀+2))} (CA : CompletedArms F i a δ J q Gu Gl)
  (ha : 0<a) (hδ : 0<δ) (hJ : J.image=q.C) {c : Geometry.Ambient (n₀+2)} {L : ℝ} (hL : 0<L)
  (big : closure q.support ⊆ ball c L)

local notation "P" => armPair F i CA ha hδ hJ hL big

/-- Proposition 9.12 for the doubled source of the actual completed arms,
with the conclusion transported to any configuration `p₀` that the arm
configuration is stronger than. The site condition is that no site lies on
the frontier of the support of the configuration of `F` at thickness
`a`. -/
theorem reverse_extendible_of_actual_arm_source_weaker {R₀ : ℝ} (tameF : F.IsTameBoundary R₀)
    (h4 : 4*a≤R₀) (X : ArmAnnuli c L q Gu Gl) :
    letI := (P).atlas.chartedSpace
    letI := (P).atlas.boundaryChartedSpace
    ∀ {ν : (P).region.UnitNormal} {R r : ℝ} (_ : (P).region.InnerNormalCollar ν R)
      (_ : (P).region.CurvatureBound ν R)
      (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))) (_ : 0<R) (_ : 0 < r)
      (_ : r≤(MainScales.constants (n₀+2)).macroscopic*(R/8))
      (_ : X.shell.IsTame R) (_ : ∀ k, (X.arm k).IsTame R)
      (_ : ∀ k, MovingOuterCollar (X.arm k) R (2*r))
      (_ : (SmoothDiskEmbedding.round c L hL).toImmersedRegion.IsTame R)
      (_ : PuncturedPresentation (n₀+2) (P).Source (P).atlas.Boundary)
      (_ : ∀ s : H.Site, H.position s∉frontier (F.configuration i a).support)
      (p₀ : MicroRecipe.Configuration (Geometry.Ambient (n₀+2))) (_ : q.Stronger p₀)
      (hp₀ : Bornology.IsBounded p₀.support)
      {micro : ℝ} (_ : 0 < micro) (_ : micro≤(MainScales.constants (n₀+2)).microscopic*r)
      (σ : GlobalState H.siteBasis) (_ : MicroExtendible H σ micro r)
      (_ : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
      (D : ℕ) (_ : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D),
      ReverseExtendible ((QChannel.reindex
        ((p₀.ambientConfiguration H hp₀).supportCoordinates H.siteBasis)).mapState
        (σ.state (p₀.ambientConfiguration H hp₀).support)) := by
  let _ := (P).atlas.chartedSpace
  let _ := (P).atlas.boundaryChartedSpace
  intro ν R r w hc H hR hr hs tameA tb embedded tameO material free p₀ hstrong hp₀ micro hμ hmicro
    σ extendible step D dim
  have hq : Bornology.IsBounded q.support := isBounded_ball.subset (subset_closure.trans big)
  have seamFree : ∀ s : H.Site, H.position s∉frontier q.support := completedArms_site_free CA free
  exact reverseExtendible_ambient_of_stronger H σ hstrong hq hp₀
    (reverse_extendible_of_actual_arm_source_ambient F i CA ha hδ hJ hL big tameF h4 X w hc H hR hr
      hs tameA tb embedded tameO material seamFree hμ hmicro σ extendible step D dim)

end Wiring

/-- Proposition 9.12 for the standard configurations at a site-free
thickness. The replacement disk `F` depends only on the configuration. For
every spin system there are a thickness `a` strictly between `m*r₀` and
`2*m*r₀` and a core disk `J` with the completed arms over `F` in all three
forms. Every completed-arm configuration `q` over `F` and `J` at this
thickness that is stronger than `p.configuration` gives, under the tameness
hypotheses of Proposition 9.12 and microscopic extendibility of the state,
reverse extendibility of the ambient reference of `p.configuration`. -/
theorem exists_site_free_reverse_extendible {m r₀ b R' : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀)
    (p : MicroRecipe.StandardNearIdentityRecipe (Geometry.Ambient (n₀+1))
      (Geometry.Ambient (n₀+2)) b R')
    (hlarge : rawRecipeSmoothThreshold (n₀+1) (4*m) 4*r₀ ≤ b) :
    let hp : Bornology.IsBounded p.configuration.support := isBounded_ball.subset p.support_subset_ball
    ∃ F : SmoothDiskEmbedding (n₀+2),
      F.IsTameBoundary (16*(m*r₀)) ∧ HasReach (F.equator (Fin.last (n₀+1))) (16*(m*r₀)) ∧
      ∀ H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2)),
        ∃ a ∈ Ioo (m*r₀) (2*(m*r₀)), ∃ J : SmoothDiskEmbedding (n₀+2),
          ArmFrameAt (n := n₀+1) F J p.configuration a ∧
          (∀ s : H.Site, H.position s ∉ frontier (F.configuration (Fin.last (n₀+1)) a).support) ∧
          ∀ {δ : ℝ} {Gu Gl : SmoothDiskEmbedding (n₀+2)}
            {q : MicroRecipe.Configuration (Geometry.Ambient (n₀+2))}
            (CA : CompletedArms F (Fin.last (n₀+1)) a δ J q Gu Gl) (_ : q.Stronger p.configuration)
            (ha : 0 < a) (hδ : 0 < δ) {c : Geometry.Ambient (n₀+2)} {L : ℝ} (hL : 0 < L)
            (big : closure q.support ⊆ ball c L) (X : ArmAnnuli c L q Gu Gl),
            letI := (armPair F (Fin.last (n₀+1)) CA ha hδ CA.occupied.image hL big).atlas.chartedSpace
            letI := (armPair F (Fin.last (n₀+1)) CA ha hδ CA.occupied.image hL
              big).atlas.boundaryChartedSpace
            ∀ {ν : (armPair F (Fin.last (n₀+1)) CA ha hδ CA.occupied.image hL
                big).region.UnitNormal} {R r : ℝ}
              (_ : (armPair F (Fin.last (n₀+1)) CA ha hδ CA.occupied.image hL
                big).region.InnerNormalCollar ν R)
              (_ : (armPair F (Fin.last (n₀+1)) CA ha hδ CA.occupied.image hL
                big).region.CurvatureBound ν R)
              (_ : 0 < R) (_ : 0 < r)
              (_ : r≤(MainScales.constants (n₀+2)).macroscopic*(R/8))
              (_ : X.shell.IsTame R) (_ : ∀ k, (X.arm k).IsTame R)
              (_ : ∀ k, MovingOuterCollar (X.arm k) R (2*r))
              (_ : (SmoothDiskEmbedding.round c L hL).toImmersedRegion.IsTame R)
              (_ : PuncturedPresentation (n₀+2)
                (armPair F (Fin.last (n₀+1)) CA ha hδ CA.occupied.image hL big).Source
                (armPair F (Fin.last (n₀+1)) CA ha hδ CA.occupied.image hL big).atlas.Boundary)
              {micro : ℝ} (_ : 0 < micro)
              (_ : micro≤(MainScales.constants (n₀+2)).microscopic*r)
              (σ : GlobalState H.siteBasis) (_ : MicroExtendible H σ micro r)
              (_ : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
              (D : ℕ) (_ : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D),
              ReverseExtendible ((QChannel.reindex
                ((p.configuration.ambientConfiguration H hp).supportCoordinates
                  H.siteBasis)).mapState
                (σ.state (p.configuration.ambientConfiguration H hp).support)) := by
  dsimp only
  have hp := isBounded_ball.subset p.support_subset_ball
  obtain ⟨F,hT,hreach,sel⟩ := exists_site_free_arm_frame.{u} (n := n₀+1) hm hr₀ p hlarge
  refine ⟨F,hT,hreach,?_⟩
  intro H
  obtain ⟨a,ha,free,J,A⟩ := sel H
  refine ⟨a,ha,J,A,free,?_⟩
  intro δ Gu Gl q CA hstrong ha0 hδ c L hL big X
  let _ := (armPair F (Fin.last (n₀+1)) CA ha0 hδ CA.occupied.image hL big).atlas.chartedSpace
  let _ := (armPair F (Fin.last (n₀+1)) CA ha0 hδ CA.occupied.image hL
    big).atlas.boundaryChartedSpace
  intro ν R r w hc hR hr hs tameA tb embedded tameO material micro hμ hmicro σ extendible step D
    dim
  exact reverse_extendible_of_actual_arm_source_weaker F (Fin.last (n₀+1)) CA ha0 hδ
    CA.occupied.image hL big hT (by linarith [ha.2]) X w hc H hR hr hs tameA tb embedded tameO
    material free p.configuration hstrong hp hμ hmicro σ extendible step D dim

end ExtendibilityPaper.SectionNine.ReversePhysical

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.reverseExtendible_ambient_of_stronger,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_of_actual_arm_source_weaker,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_site_free_reverse_extendible] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.exists_site_free_reverse_extendible
