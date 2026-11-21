import ExtendibilityPaper.SectionNine.ReverseRecipePhysicalConclusion

/-! The physical conclusion of Theorem 9.13 for the original configuration.

Let `p` be a standard configuration of thickness `b` and let `r` be the
microscopic radius, with
`rawRecipeSmoothThreshold (n₀+1) (6*recipeMultiplier n₀) 4*r≤b`. The
multiplier depends only on the dimension. For every spin system the
certified completed arms over the replacement disk `F` exist at a
thickness `a` strictly between `recipeMultiplier n₀*r` and twice this
value, with no site on the frontier of the support, with the default
holes tame at radius `holeRadiusFactor (n₀+2)*a`, and with the arm
configuration `q` stronger than `p.configuration`.

The only hypothesis on the geometry that is not derived is the unmarked
presentation of the doubled source of these arms, in one outer ball, as a
disk with two holes. Given it, every state that is microscopically
extendible at the radius `r` has a reverse-extendible ambient reference on
`p.configuration` itself. The remaining hypotheses are those of the
manuscript on the state: the step bound on `micro` and the uniform bound
on the local dimension. The bound `micro≤microscopic*r` follows from the
step bound and is not a hypothesis.

The reduction: the certified arms are completed arms of separation `a/20`;
Proposition 9.12 on their doubled source gives the reference of the closed
support of `q`; without sites on the frontier this is the ambient
reference of `q`; reverse geometric monotonicity gives the ambient
reference of `p.configuration`.

`reverse_extendible_of_certified_arms` is the reduction at one thickness.
`exists_raw_recipe_reverse_extendible` selects the thickness and one outer
ball about the origin and exposes the presentation of that one source as
the only premise. `raw_recipe_reverse_extendible` is the same statement
when a presentation is available, in some outer ball with clearance, for
every certified pair of arms of `p.configuration`. -/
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

section Thickness
variable {F J Gu Gl : SmoothDiskEmbedding (n₀+2)}
  {q p₀ : MicroRecipe.Configuration (Geometry.Ambient (n₀+2))} {a τ : ℝ} {ha : 0 < a}

/-- Proposition 9.12 on the doubled source of the certified arms, with
the conclusion on the ambient reference of the configuration `p₀` that
the arm configuration is stronger than. -/
theorem reverse_extendible_of_certified_arms
    (Z : CertifiedArmsAt (n:=n₀+1) F J Gu Gl q p₀ a ha τ) (hτ : τ≤a/160)
    {c : Geometry.Ambient (n₀+2)} {L : ℝ} (hL : 0 < L) (big : closure q.support ⊆ ball c L)
    (clear : closure q.support ⊆ closedBall c (L-2*τ))
    (present : CertifiedSourcePresentation Z hL big)
    (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2)))
    (free : ∀ s : H.Site, H.position s∉frontier q.support)
    (hp₀ : Bornology.IsBounded p₀.support) {r : ℝ} (hr : 0 < r)
    (hs : r≤(MainScales.constants (n₀+2)).macroscopic*(τ/16))
    {micro : ℝ} (hμ : 0 < micro) (σ : GlobalState H.siteBasis)
    (extendible : MicroExtendible H σ micro r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    ReverseExtendible ((QChannel.reindex
      ((p₀.ambientConfiguration H hp₀).supportCoordinates H.siteBasis)).mapState
      (σ.state (p₀.ambientConfiguration H hp₀).support)) := by
  have CA := certified_arms_twentieth Z
  have hq := isBounded_support F (Fin.last (n₀+1)) CA ha
  have openS := isOpen_support F (Fin.last (n₀+1)) CA ha
  have base := reverse_extendible_of_tame_holes_closed F (Fin.last (n₀+1)) CA ha Z.core hL big
    Z.tame (by linarith) Z.upper_tame Z.lower_tame hτ clear H hr hs present hμ
    (microscopic_of_step hr step) σ extendible step D dim
  rw [closedConfiguration_eq_ambient q H hq openS free] at base
  exact reverseExtendible_ambient_of_stronger H σ Z.stronger hq hp₀ base

end Thickness

/-- Theorem 9.13 for the original configuration, conditional on one
presentation. The replacement disk `F` depends only on `p`. For every
spin system there are a thickness `a`, the certified arms at this
thickness and one outer ball about the origin such that an unmarked
presentation of the doubled source in this ball gives reverse
extendibility of the ambient reference of `p.configuration` for every
microscopically extendible state. -/
theorem exists_raw_recipe_reverse_extendible {r b R' : ℝ} (hr : 0 < r)
    (p : MicroRecipe.StandardNearIdentityRecipe (Geometry.Ambient (n₀+1))
      (Geometry.Ambient (n₀+2)) b R')
    (hlarge : rawRecipeSmoothThreshold (n₀+1) (6*recipeMultiplier n₀) 4*r≤b) :
    ∃ F : SmoothDiskEmbedding (n₀+2),
      F.IsTameBoundary (24*(recipeMultiplier n₀*r)) ∧
      HasReach (F.equator (Fin.last (n₀+1))) (24*(recipeMultiplier n₀*r)) ∧
      ∀ H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2)),
        ∃ (a : ℝ) (ha : 0 < a) (J Gu Gl : SmoothDiskEmbedding (n₀+2))
          (q : MicroRecipe.Configuration (Geometry.Ambient (n₀+2)))
          (Z : CertifiedArmsAt (n:=n₀+1) F J Gu Gl q p.configuration a ha
            (holeRadiusFactor (n₀+2)*a))
          (L : ℝ) (hL : 0 < L) (big : closure q.support ⊆ ball 0 L),
          a∈Ioo (recipeMultiplier n₀*r) (2*(recipeMultiplier n₀*r)) ∧
          (∀ s : H.Site, H.position s∉frontier q.support) ∧
          (CertifiedSourcePresentation Z hL big →
            ∀ {micro : ℝ} (_ : 0 < micro) (σ : GlobalState H.siteBasis)
              (_ : MicroExtendible H σ micro r)
              (_ : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
              (D : ℕ) (_ : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D),
              ReverseExtendible ((QChannel.reindex
                ((p.configuration.ambientConfiguration H
                  (isBounded_ball.subset p.support_subset_ball)).supportCoordinates
                    H.siteBasis)).mapState
                (σ.state (p.configuration.ambientConfiguration H
                  (isBounded_ball.subset p.support_subset_ball)).support))) := by
  obtain ⟨F,hT,hreach,sel⟩ := exists_site_free_certified_arms.{u} (n:=n₀+1)
    (holeTameCallback (n₀+2)) (recipeMultiplier_pos n₀) hr p hlarge
  refine ⟨F,hT,hreach,fun H => ?_⟩
  obtain ⟨a,ha,window,-,J,Gu,Gl,q,Z₀,free⟩ := sel H
  have τpos : 0 < holeRadiusFactor (n₀+2)*a := mul_pos (holeRadiusFactor_pos (n₀+2)) ha
  have Z : CertifiedArmsAt (n:=n₀+1) F J Gu Gl q p.configuration a ha
      (holeRadiusFactor (n₀+2)*a) :=
    Z₀.mono τpos (mul_le_mul_of_nonneg_right (holeRadiusFactor_le_tame (n₀+2)) ha.le)
  obtain ⟨L,hL,big,clear⟩ := exists_enclosure F (Fin.last (n₀+1)) (certified_arms_twentieth Z) ha
    (0 : Geometry.Ambient (n₀+2)) τpos
  refine ⟨a,ha,J,Gu,Gl,q,Z,L,hL,big,window,free,?_⟩
  intro present micro hμ σ extendible step D dim
  have hs : r≤(MainScales.constants (n₀+2)).macroscopic*(holeRadiusFactor (n₀+2)*a/16) :=
    working_scale window.1
  exact reverse_extendible_of_certified_arms Z (holeRadiusFactor_mul_le ha (n₀+2)) hL big clear
    present H free (isBounded_ball.subset p.support_subset_ball) hr hs hμ σ extendible step D dim

/-- Theorem 9.13 for the original configuration. If the doubled source of
every certified pair of arms of `p.configuration` has an unmarked
presentation in some outer ball with clearance, then every state that is
microscopically extendible at the radius `r` has a reverse-extendible
ambient reference on `p.configuration`. -/
theorem raw_recipe_reverse_extendible {r b R' : ℝ} (hr : 0 < r)
    (p : MicroRecipe.StandardNearIdentityRecipe (Geometry.Ambient (n₀+1))
      (Geometry.Ambient (n₀+2)) b R')
    (hlarge : rawRecipeSmoothThreshold (n₀+1) (6*recipeMultiplier n₀) 4*r≤b)
    (present : ∀ {F J Gu Gl : SmoothDiskEmbedding (n₀+2)}
      {q : MicroRecipe.Configuration (Geometry.Ambient (n₀+2))} {a : ℝ} {ha : 0 < a}
      (Z : CertifiedArmsAt (n:=n₀+1) F J Gu Gl q p.configuration a ha
        (holeRadiusFactor (n₀+2)*a)),
      ∃ (c : Geometry.Ambient (n₀+2)) (L : ℝ) (hL : 0 < L) (big : closure q.support ⊆ ball c L),
        closure q.support ⊆ closedBall c (L-2*(holeRadiusFactor (n₀+2)*a)) ∧
        Nonempty (CertifiedSourcePresentation Z hL big))
    (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2)))
    {micro : ℝ} (hμ : 0 < micro) (σ : GlobalState H.siteBasis)
    (extendible : MicroExtendible H σ micro r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    ReverseExtendible ((QChannel.reindex
      ((p.configuration.ambientConfiguration H
        (isBounded_ball.subset p.support_subset_ball)).supportCoordinates H.siteBasis)).mapState
      (σ.state (p.configuration.ambientConfiguration H
        (isBounded_ball.subset p.support_subset_ball)).support)) := by
  obtain ⟨F,-,-,sel⟩ := exists_site_free_certified_arms.{u} (n:=n₀+1)
    (holeTameCallback (n₀+2)) (recipeMultiplier_pos n₀) hr p hlarge
  obtain ⟨a,ha,window,-,J,Gu,Gl,q,Z₀,free⟩ := sel H
  have τpos : 0 < holeRadiusFactor (n₀+2)*a := mul_pos (holeRadiusFactor_pos (n₀+2)) ha
  have Z : CertifiedArmsAt (n:=n₀+1) F J Gu Gl q p.configuration a ha
      (holeRadiusFactor (n₀+2)*a) :=
    Z₀.mono τpos (mul_le_mul_of_nonneg_right (holeRadiusFactor_le_tame (n₀+2)) ha.le)
  obtain ⟨c,L,hL,big,clear,⟨presentation⟩⟩ := present Z
  have hs : r≤(MainScales.constants (n₀+2)).macroscopic*(holeRadiusFactor (n₀+2)*a/16) :=
    working_scale window.1
  exact reverse_extendible_of_certified_arms Z (holeRadiusFactor_mul_le ha (n₀+2)) hL big clear
    presentation H free (isBounded_ball.subset p.support_subset_ball) hr hs hμ σ extendible step D
    dim

end ExtendibilityPaper.SectionNine.ReversePhysical

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_of_certified_arms,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_raw_recipe_reverse_extendible,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.raw_recipe_reverse_extendible] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.raw_recipe_reverse_extendible
