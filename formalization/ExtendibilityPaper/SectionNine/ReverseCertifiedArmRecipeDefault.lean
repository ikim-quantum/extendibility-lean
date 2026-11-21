import ExtendibilityPaper.SectionNine.ReverseCertifiedArmRecipeProposition
import ExtendibilityPaper.SectionNine.ReverseDefaultHoleTame

/-! Theorem 9.13 for the certified completed arms with the proved tame
radius of the default holes.

The hole-tameness callback of `ReverseCertifiedArmRecipe` is
`defaultHole_isTame` with the factor `holeTameFactor d`, which depends only
on the dimension. The statements below are those of the certified recipe
and of its proposition with this factor and without a callback.

For a standard configuration `p` with
`rawRecipeSmoothThreshold n (6*m) 4*r ≤ b` the replacement disk `F` is tame
with radius `24*m*r`. For every spin system there is a thickness `a`
strictly between `m*r` and `2*m*r` with no site on the frontier of the
support, and at this thickness the two default holes are images of smooth
disks that are tame at radius `holeTameFactor (n+1) * a`, with completed
arms of separation `a/4`.

The only remaining hypothesis of the final statement besides microscopic
extendibility is the unmarked presentation of the doubled source as a disk
with two holes. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SectionNine
open _root_.ExtendibilityPaper.Geometry _root_.ExtendibilityPaper.Geometry.MicroRecipe
  ReverseParallelCore ReverseCompletedArm ReverseArmMetricDisk
universe u

/-- The default holes are tame with the factor `holeTameFactor d`. -/
theorem holeTameCallback_default (d : ℕ) [NeZero d] : HoleTameCallback d (holeTameFactor d) :=
  fun F n hn normal _ hTube hc hreach _ ha hR G hG =>
    defaultHole_isTame F n hn normal hTube hc hreach ha hR G hG

/-- The certified completed arms of a standard configuration at every
thickness up to `2*m*r`, over one replacement disk tame with radius
`24*m*r`. The holes are tame at radius `holeTameFactor (n+1) * a`. -/
theorem exists_thickness_family_default_certified_arms {n : ℕ} {m r b R : ℝ}
    (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (6*m) 4*r ≤ b) :
    ∃ F : SmoothDiskEmbedding (n+1),
      F.IsTameBoundary (24*(m*r)) ∧ HasReach (F.equator (Fin.last n)) (24*(m*r)) ∧
      ∀ a (ha : 0 < a), a ≤ 2*(m*r) →
        ∃ (J Gu Gl : SmoothDiskEmbedding (n+1)) (q : Configuration (Ambient (n+1))),
          CertifiedArmsAt F J Gu Gl q p.configuration a ha (holeTameFactor (n+1)*a) :=
  exists_thickness_family_certified_arms (holeTameCallback_default (n+1)) hm hr p hlarge

/-- The certified completed arms of Theorem 9.13 at a site-free thickness.
The replacement disk `F` is fixed by the standard configuration. For every
spin system there is a thickness `a` strictly between `m*r` and `2*m*r`
with no site on the frontier of the support, and smooth disks `Gu` and `Gl`
whose images are the default holes at this thickness. They are tame at
radius `holeTameFactor (n+1) * a` and the completed arms hold on them with
separation `a/4`. -/
theorem exists_site_free_default_certified_arms {n : ℕ} {m r b R : ℝ}
    (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (6*m) 4*r ≤ b) :
    ∃ F : SmoothDiskEmbedding (n+1),
      F.IsTameBoundary (24*(m*r)) ∧ HasReach (F.equator (Fin.last n)) (24*(m*r)) ∧
      ∀ H : AmbientSpinSystem.{0,u} (Ambient (n+1)),
        ∃ (a : ℝ) (ha : 0 < a), a ∈ Ioo (m*r) (2*(m*r)) ∧
          (∀ s : H.Site, H.position s ∉ frontier (F.configuration (Fin.last n) a).support) ∧
          ∃ (J Gu Gl : SmoothDiskEmbedding (n+1)) (q : Configuration (Ambient (n+1))),
            CertifiedArmsAt F J Gu Gl q p.configuration a ha (holeTameFactor (n+1)*a) ∧
            ∀ s : H.Site, H.position s ∉ frontier q.support :=
  exists_site_free_certified_arms (holeTameCallback_default (n+1)) hm hr p hlarge

end ExtendibilityPaper.SectionNine

namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry WorkingCollar TameParameterSpace TameStateFamily SectionEight
open ImmersedConstraints TameRelative FiniteSystem LocalPurifiabilityEntropy Matrix ImmersedStateRecovery
open BridgeFrame BridgeSpine GeometricCollar ReverseActualArmSource ReverseCompletedArm
  ReverseArmMetricDisk
universe u
variable {n₀ : ℕ}

/-- The working tame radius of the default holes at the scale `s` in
ambient dimension `d`. It is a positive multiple of `s` that depends only
on the dimension. -/
def defaultHoleRadius (d : ℕ) (s : ℝ) : ℝ := certifiedRadius (holeTameFactor d) s

theorem defaultHoleRadius_pos (d : ℕ) {s : ℝ} (hs : 0 < s) : 0 < defaultHoleRadius d s :=
  certifiedRadius_pos (holeTameFactor_pos d) hs

/-- Proposition 9.12 for the certified completed arms of a standard
configuration at the site-free thickness, with the proved tame radius of
the default holes. For every outer ball that contains the closed support
with clearance twice `defaultHoleRadius (n₀+2) (m*r₀)`, an unmarked
presentation of the doubled source and microscopic extendibility of the
state give reverse extendibility of the ambient reference of
`p.configuration`. -/
theorem exists_default_certified_reverse_extendible {m r₀ b R' : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀)
    (p : MicroRecipe.StandardNearIdentityRecipe (Geometry.Ambient (n₀+1))
      (Geometry.Ambient (n₀+2)) b R')
    (hlarge : rawRecipeSmoothThreshold (n₀+1) (6*m) 4*r₀ ≤ b) :
    ∃ F : SmoothDiskEmbedding (n₀+2),
      F.IsTameBoundary (24*(m*r₀)) ∧ HasReach (F.equator (Fin.last (n₀+1))) (24*(m*r₀)) ∧
      ∀ H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2)),
        ∃ (a : ℝ) (ha : 0 < a), a ∈ Ioo (m*r₀) (2*(m*r₀)) ∧
          ∃ (J Gu Gl : SmoothDiskEmbedding (n₀+2))
            (q : MicroRecipe.Configuration (Geometry.Ambient (n₀+2)))
            (Z : CertifiedArmsAt (n := n₀+1) F J Gu Gl q p.configuration a ha
              (holeTameFactor (n₀+2)*a)),
            (∀ s : H.Site, H.position s ∉ frontier q.support) ∧
            ∀ {c₀ : Geometry.Ambient (n₀+2)} {L : ℝ} (hL : 0 < L)
              (big : closure q.support ⊆ ball c₀ L)
              (_ : closure q.support ⊆ closedBall c₀ (L-2*defaultHoleRadius (n₀+2) (m*r₀))),
              letI := (armPair F (Fin.last (n₀+1)) Z.arms ha (quarter_pos ha) Z.core hL
                big).atlas.chartedSpace
              letI := (armPair F (Fin.last (n₀+1)) Z.arms ha (quarter_pos ha) Z.core hL
                big).atlas.boundaryChartedSpace
              ∀ (_ : PuncturedPresentation (n₀+2)
                  (armPair F (Fin.last (n₀+1)) Z.arms ha (quarter_pos ha) Z.core hL
                    big).Source
                  (armPair F (Fin.last (n₀+1)) Z.arms ha (quarter_pos ha) Z.core hL
                    big).atlas.Boundary)
                {r micro : ℝ} (_ : 0 < r)
                (_ : r≤(MainScales.constants (n₀+2)).macroscopic*
                  (defaultHoleRadius (n₀+2) (m*r₀)/16))
                (_ : 0 < micro) (_ : micro≤(MainScales.constants (n₀+2)).microscopic*r)
                (σ : GlobalState H.siteBasis) (_ : MicroExtendible H σ micro r)
                (_ : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
                (D : ℕ) (_ : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D),
                ReverseExtendible ((QChannel.reindex
                  ((p.configuration.ambientConfiguration H
                    (isBounded_ball.subset p.support_subset_ball)).supportCoordinates
                    H.siteBasis)).mapState
                  (σ.state (p.configuration.ambientConfiguration H
                    (isBounded_ball.subset p.support_subset_ball)).support)) :=
  exists_certified_reverse_extendible (holeTameCallback_default (n₀+2)) hm hr₀ p hlarge

/-- Theorem 9.13 for a standard configuration from the unmarked
presentation of the doubled source, with the proved tame radius of the
default holes. If the doubled source of every pair of certified completed
arms has an unmarked presentation as a disk with two holes, then for every
spin system and every state that is microscopically extendible at the
scales below, the ambient reference of `p.configuration` is reverse
extendible. No condition on the positions of the sites is used. -/
theorem default_certified_reverse_extendible {m r₀ b R' : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀)
    (p : MicroRecipe.StandardNearIdentityRecipe (Geometry.Ambient (n₀+1))
      (Geometry.Ambient (n₀+2)) b R')
    (hlarge : rawRecipeSmoothThreshold (n₀+1) (6*m) 4*r₀ ≤ b)
    (twoHole : ∀ (F J Gu Gl : SmoothDiskEmbedding (n₀+2))
      (q : MicroRecipe.Configuration (Geometry.Ambient (n₀+2))) (a : ℝ) (ha : 0 < a)
      (Z : CertifiedArmsAt (n := n₀+1) F J Gu Gl q p.configuration a ha
        (holeTameFactor (n₀+2)*a))
      (c₀ : Geometry.Ambient (n₀+2)) (L : ℝ) (hL : 0 < L) (big : closure q.support ⊆ ball c₀ L),
      letI := (armPair F (Fin.last (n₀+1)) Z.arms ha (quarter_pos ha) Z.core hL
        big).atlas.chartedSpace
      letI := (armPair F (Fin.last (n₀+1)) Z.arms ha (quarter_pos ha) Z.core hL
        big).atlas.boundaryChartedSpace
      PuncturedPresentation (n₀+2)
        (armPair F (Fin.last (n₀+1)) Z.arms ha (quarter_pos ha) Z.core hL big).Source
        (armPair F (Fin.last (n₀+1)) Z.arms ha (quarter_pos ha) Z.core hL
          big).atlas.Boundary)
    (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))) {r micro : ℝ} (hr : 0 < r)
    (hs : r≤(MainScales.constants (n₀+2)).macroscopic*(defaultHoleRadius (n₀+2) (m*r₀)/16))
    (hμ : 0 < micro) (hmicro : micro≤(MainScales.constants (n₀+2)).microscopic*r)
    (σ : GlobalState H.siteBasis) (extendible : MicroExtendible H σ micro r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    ReverseExtendible ((QChannel.reindex
      ((p.configuration.ambientConfiguration H
        (isBounded_ball.subset p.support_subset_ball)).supportCoordinates H.siteBasis)).mapState
      (σ.state (p.configuration.ambientConfiguration H
        (isBounded_ball.subset p.support_subset_ball)).support)) :=
  certified_reverse_extendible (holeTameCallback_default (n₀+2)) hm hr₀ p hlarge twoHole H hr hs
    hμ hmicro σ extendible step D dim

end ExtendibilityPaper.SectionNine.ReversePhysical

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.holeTameCallback_default,
      ``ExtendibilityPaper.SectionNine.exists_thickness_family_default_certified_arms,
      ``ExtendibilityPaper.SectionNine.exists_site_free_default_certified_arms,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_default_certified_reverse_extendible,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.default_certified_reverse_extendible] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.exists_site_free_default_certified_arms
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.default_certified_reverse_extendible
