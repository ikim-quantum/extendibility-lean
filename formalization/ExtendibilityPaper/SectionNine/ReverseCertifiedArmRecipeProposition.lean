import ExtendibilityPaper.SectionNine.ReverseSiteFreeThicknessProposition
import ExtendibilityPaper.SectionNine.ReverseCertifiedArmRecipe
import ExtendibilityPaper.SectionNine.ReverseActualArmReductionAnnulus
import ExtendibilityPaper.SectionNine.ReverseArmSourceTameArms
import ExtendibilityPaper.Geometry.SmoothDiskParallelTameness

/-! Proposition 9.12 for the certified completed arms.

The first theorem is Proposition 9.12 on the doubled source of completed
arms with any separation `δ`, from holes tame at a radius `τ` with
`8*τ ≤ δ` and `4*τ ≤ a`, at a thickness with no site on the frontier of the
support. The tameness of the source, of the three round shell
parametrizations and of the outer ball is derived, at the working radius
`τ/2`. The conclusion is reverse extendibility of the ambient reference of
any configuration that the arm configuration is stronger than.

The second theorem applies it to the certified arms of a standard
configuration `p` at the site-free thickness. The separation is `a/4` and
the holes are tame at radius `c*a`, where `c` is the factor of the
hole-tameness callback. The working radius of the holes is
`certifiedRadius c (m*r₀) = min c (1/32) * (m*r₀)`, which does not depend
on the selected thickness.
What remains is the unmarked presentation of the doubled source as a disk
with two holes, for the outer ball in use, and the microscopic
extendibility of the state.

The third theorem takes the presentation for all certified arms as a
hypothesis and chooses the outer ball. Its conclusion is reverse
extendibility of the ambient reference of `p.configuration` for every spin
system and every microscopically extendible state. No condition on the
positions of the sites remains. -/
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

theorem quarter_pos {a : ℝ} (ha : 0 < a) : 0 < a/4 := by positivity

/-- The working tame radius of the certified holes at the scale `s`, for
the factor `c` of the hole-tameness callback. -/
def certifiedRadius (c s : ℝ) : ℝ := min c (1/32)*s

theorem certifiedRadius_pos {c s : ℝ} (hc : 0 < c) (hs : 0 < s) : 0 < certifiedRadius c s :=
  mul_pos (lt_min hc (by norm_num)) hs

/-- At every thickness above the scale the working radius is at most the
tame radius `c*a` of the holes and at most `a/32`. -/
theorem certifiedRadius_le {c s a : ℝ} (hc : 0 < c) (hs : 0 < s) (hsa : s ≤ a) :
    certifiedRadius c s ≤ c*a ∧ certifiedRadius c s ≤ a/32 := by
  constructor
  · exact mul_le_mul (min_le_left _ _) hsa hs.le hc.le
  · have h1 : certifiedRadius c s ≤ 1/32*s := mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le
    linarith

section Wiring
variable (F : SmoothDiskEmbedding (n₀+2)) (i : Fin (n₀+2)) {a δ : ℝ}
  {J Gu Gl : SmoothDiskEmbedding (n₀+2)}
  {q : MicroRecipe.Configuration (Geometry.Ambient (n₀+2))} (CA : CompletedArms F i a δ J q Gu Gl)
  (ha : 0<a) (hδ : 0<δ) (hJ : J.image=q.C) {c : Geometry.Ambient (n₀+2)} {L : ℝ} (hL : 0<L)
  (big : closure q.support ⊆ ball c L)

local notation "P" => armPair F i CA ha hδ hJ hL big

include CA ha in
/-- The closed support of completed arms with any separation is the image
of a smooth disk whose interior is the support and which is tame at radius
`R₀-a`. -/
theorem exists_tame_support_disk_of_completedArms {R₀ : ℝ} (tame : F.IsTameBoundary R₀)
    (h4 : 4*a≤R₀) :
    ∃ K : SmoothDiskEmbedding (n₀+2), K.image=closure q.support ∧ interior K.image=q.support ∧
      K.IsTameBoundary (R₀-a) := by
  obtain ⟨hR₀,normal,curv,tube⟩ := tame
  have abs4 : |a|≤R₀/4 := by rw [abs_of_pos ha]; linarith
  have supp : q.support=thickening a F.image := by
    rw [CA.support,F.configuration_support_eq_thickening i ha]
  have image := F.smoothOuterDisk_image normal hR₀ tube a abs4 curv ha.le
  refine ⟨F.smoothOuterDisk normal hR₀ tube a abs4 curv,?_,?_,?_⟩
  · rw [image,supp,closure_thickening ha]
  · rw [image,supp]
    exact F.interior_cthickening_image normal tube ha (by linarith)
  · have h := F.smoothOuterDisk_isTameBoundary normal hR₀ tube a abs4 curv
    rw [abs_of_pos ha] at h
    exact h

/-- Proposition 9.12 on the doubled source of completed arms with any
separation, from the tameness of the reference disk and of the two holes,
at a thickness with no site on the frontier of the support. The conclusion
is transported to any configuration `p₀` that the arm configuration is
stronger than. -/
theorem reverse_extendible_of_site_free_tame_holes {R₀ τ : ℝ} (tameF : F.IsTameBoundary R₀)
    (h4 : 4*a≤R₀) (tameU : Gu.IsTameBoundary τ) (tameL : Gl.IsTameBoundary τ)
    (hτδ : 8*τ≤δ) (hτa : 4*τ≤a) (clear : closure q.support ⊆ closedBall c (L-2*τ)) :
    letI := (P).atlas.chartedSpace
    letI := (P).atlas.boundaryChartedSpace
    ∀ {r : ℝ} (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))) (_ : 0 < r)
      (_ : r≤(MainScales.constants (n₀+2)).macroscopic*(τ/16))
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
  intro r H hr hs material free p₀ hstrong hp₀ micro hμ hmicro σ extendible step D dim
  have τpos : 0 < τ := tameU.1
  -- The radius exceeds the clearance.
  have L2 : 2*τ≤L := by
    obtain ⟨y,hy⟩ : Gu.image.Nonempty := range_nonempty _
    have yc := clear (CA.upper_hole hy)
    rw [mem_closedBall] at yc
    linarith [dist_nonneg (x:=y) (y:=c)]
  have margin : thickening (2*τ) q.support ⊆ closedBall c L := by
    intro x hx
    obtain ⟨z,hz,hxz⟩ := mem_thickening_iff.mp hx
    have zc := clear (subset_closure hz)
    rw [mem_closedBall] at zc ⊢
    linarith [dist_triangle x z c]
  have shrink : closedBall c (L-2*τ) ⊆ closedBall c (L-2*(τ/2)) :=
    closedBall_subset_closedBall (by linarith)
  -- The source.
  obtain ⟨hR,ν,curv,⟨collar⟩⟩ :=
    armPair_isTame_at F i CA ha hδ hJ hL big tameU tameL margin (half_pos τpos) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  -- The shells.
  obtain ⟨X⟩ := exists_armAnnuli F i CA ha hL big tameF h4
  obtain ⟨K,imageK,interiorK,tameK⟩ := exists_tame_support_disk_of_completedArms F i CA ha tameF h4
  have tameA : X.shell.IsTame (τ/2) :=
    holed_annulus_isTame K X.shell X.shell_boundary X.shell_injective tameK hL hR
      (by linarith) (by linarith) (by rw [imageK]; exact clear.trans shrink)
      (by rw [interiorK]; exact X.shell_range) X.shell_outer
  have tameH (k : Bool) : (cond k Gl Gu).IsTameBoundary τ := by
    cases k
    · exact tameU
    · exact tameL
  have insideH (k : Bool) : (cond k Gl Gu).image ⊆ closedBall c (L-2*(τ/2)) := by
    cases k
    · exact (CA.upper_hole.trans clear).trans shrink
    · exact (CA.lower_hole.trans clear).trans shrink
  have tameB (k : Bool) : (X.arm k).IsTame (τ/2) :=
    holed_annulus_isTame _ (X.arm k) (X.arm_boundary k) (X.arm_injective k) (tameH k) hL hR
      (by linarith) (by linarith) (insideH k) (X.arm_range k) (X.arm_outer k)
  have hs' : r≤(MainScales.constants (n₀+2)).macroscopic*(τ/2/8) := by
    rw [show τ/2/8=τ/16 by ring]
    exact hs
  have width := MainScales.constants_working_width_lt hr hs'
  have moving (k : Bool) : MovingOuterCollar (X.arm k) (τ/2) (2*r) :=
    holed_annulus_movingOuterCollar _ (X.arm k) (X.arm_boundary k) (X.arm_injective k) (tameH k)
      hL hR (by linarith) (by linarith) (by linarith) (insideH k) (X.arm_range k) (X.arm_outer k)
  -- The outer ball.
  have tameO : (SmoothDiskEmbedding.round c L hL).toImmersedRegion.IsTame (τ/2) := by
    obtain ⟨h0,n,cv,tb⟩ := (round_isTameBoundary c hL).mono hR (by linarith)
    exact (SmoothDiskEmbedding.round c L hL).isTame_of_normalTube n h0 cv tb
  exact reverse_extendible_of_actual_arm_source_weaker F i CA ha hδ hJ hL big tameF h4 X collar
    curv H hR hr hs' tameA tameB moving tameO material free p₀ hstrong hp₀ hμ hmicro σ extendible
    step D dim

end Wiring

/-- Proposition 9.12 for the certified completed arms of a standard
configuration at the site-free thickness. The replacement disk `F` depends
only on the configuration. For every spin system there are a thickness `a`
strictly between `m*r₀` and `2*m*r₀` and certified completed arms over `F`
at this thickness, with holes tame at radius `c*a` and with no site on the
frontier of the support. For every outer ball that contains the closed
support with clearance `2*τ`, where `τ = certifiedRadius c (m*r₀)`, an unmarked
presentation of the doubled source and microscopic extendibility of the
state give reverse extendibility of the ambient reference of
`p.configuration`. -/
theorem exists_certified_reverse_extendible {c m r₀ b R' : ℝ}
    (cb : HoleTameCallback (n₀+2) c) (hm : 0 < m) (hr₀ : 0 < r₀)
    (p : MicroRecipe.StandardNearIdentityRecipe (Geometry.Ambient (n₀+1))
      (Geometry.Ambient (n₀+2)) b R')
    (hlarge : rawRecipeSmoothThreshold (n₀+1) (6*m) 4*r₀ ≤ b) :
    ∃ F : SmoothDiskEmbedding (n₀+2),
      F.IsTameBoundary (24*(m*r₀)) ∧ HasReach (F.equator (Fin.last (n₀+1))) (24*(m*r₀)) ∧
      ∀ H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2)),
        ∃ (a : ℝ) (ha : 0 < a), a ∈ Ioo (m*r₀) (2*(m*r₀)) ∧
          ∃ (J Gu Gl : SmoothDiskEmbedding (n₀+2))
            (q : MicroRecipe.Configuration (Geometry.Ambient (n₀+2)))
            (Z : CertifiedArmsAt (n := n₀+1) F J Gu Gl q p.configuration a ha (c*a)),
            (∀ s : H.Site, H.position s ∉ frontier q.support) ∧
            ∀ {c₀ : Geometry.Ambient (n₀+2)} {L : ℝ} (hL : 0 < L)
              (big : closure q.support ⊆ ball c₀ L)
              (_ : closure q.support ⊆ closedBall c₀ (L-2*certifiedRadius c (m*r₀))),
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
                (_ : r≤(MainScales.constants (n₀+2)).macroscopic*(certifiedRadius c (m*r₀)/16))
                (_ : 0 < micro) (_ : micro≤(MainScales.constants (n₀+2)).microscopic*r)
                (σ : GlobalState H.siteBasis) (_ : MicroExtendible H σ micro r)
                (_ : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
                (D : ℕ) (_ : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D),
                ReverseExtendible ((QChannel.reindex
                  ((p.configuration.ambientConfiguration H
                    (isBounded_ball.subset p.support_subset_ball)).supportCoordinates
                    H.siteBasis)).mapState
                  (σ.state (p.configuration.ambientConfiguration H
                    (isBounded_ball.subset p.support_subset_ball)).support)) := by
  have hp : Bornology.IsBounded p.configuration.support :=
    isBounded_ball.subset p.support_subset_ball
  have hmr := mul_pos hm hr₀
  obtain ⟨F,hT,hreach,sel⟩ := exists_site_free_certified_arms.{u} (n := n₀+1) cb hm hr₀ p hlarge
  refine ⟨F,hT,hreach,?_⟩
  intro H
  obtain ⟨a,ha,hwin,free,J,Gu,Gl,q,Z,freeq⟩ := sel H
  refine ⟨a,ha,hwin,J,Gu,Gl,q,Z,freeq,?_⟩
  intro c₀ L hL big clear
  let _ := (armPair F (Fin.last (n₀+1)) Z.arms ha (quarter_pos ha) Z.core hL
    big).atlas.chartedSpace
  let _ := (armPair F (Fin.last (n₀+1)) Z.arms ha (quarter_pos ha) Z.core hL
    big).atlas.boundaryChartedSpace
  intro material r micro hr hs hμ hmicro σ extendible step D dim
  have hcpos : 0 < c := pos_of_mul_pos_left Z.tau_pos ha.le
  have τpos := certifiedRadius_pos hcpos hmr
  obtain ⟨τle,τa⟩ := certifiedRadius_le hcpos hmr hwin.1.le
  exact reverse_extendible_of_site_free_tame_holes F (Fin.last (n₀+1)) Z.arms ha
    (quarter_pos ha) Z.core hL big hT (by linarith [hwin.2])
    (Z.upper_tame.mono τpos τle) (Z.lower_tame.mono τpos τle) (by linarith) (by linarith) clear H
    hr hs material free p.configuration Z.stronger hp hμ hmicro σ extendible step D dim

/-- Theorem 9.13 for a standard configuration from the unmarked
presentation of the doubled source. If the doubled source of every pair of
certified completed arms has an unmarked presentation as a disk with two
holes, then for every spin system and every state that is microscopically
extendible at the scales below, the ambient reference of `p.configuration`
is reverse extendible. The working radius `τ = certifiedRadius c (m*r₀)` of
the holes depends only on the factor `c` of the hole-tameness callback and
on the scale. No condition on the positions of the sites is used. -/
theorem certified_reverse_extendible {c m r₀ b R' : ℝ}
    (cb : HoleTameCallback (n₀+2) c) (hm : 0 < m) (hr₀ : 0 < r₀)
    (p : MicroRecipe.StandardNearIdentityRecipe (Geometry.Ambient (n₀+1))
      (Geometry.Ambient (n₀+2)) b R')
    (hlarge : rawRecipeSmoothThreshold (n₀+1) (6*m) 4*r₀ ≤ b)
    (twoHole : ∀ (F J Gu Gl : SmoothDiskEmbedding (n₀+2))
      (q : MicroRecipe.Configuration (Geometry.Ambient (n₀+2))) (a : ℝ) (ha : 0 < a)
      (Z : CertifiedArmsAt (n := n₀+1) F J Gu Gl q p.configuration a ha (c*a))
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
    (hs : r≤(MainScales.constants (n₀+2)).macroscopic*(certifiedRadius c (m*r₀)/16))
    (hμ : 0 < micro) (hmicro : micro≤(MainScales.constants (n₀+2)).microscopic*r)
    (σ : GlobalState H.siteBasis) (extendible : MicroExtendible H σ micro r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    ReverseExtendible ((QChannel.reindex
      ((p.configuration.ambientConfiguration H
        (isBounded_ball.subset p.support_subset_ball)).supportCoordinates H.siteBasis)).mapState
      (σ.state (p.configuration.ambientConfiguration H
        (isBounded_ball.subset p.support_subset_ball)).support)) := by
  have hp : Bornology.IsBounded p.configuration.support :=
    isBounded_ball.subset p.support_subset_ball
  obtain ⟨F,-,-,sel⟩ := exists_certified_reverse_extendible.{u} cb hm hr₀ p hlarge
  obtain ⟨a,ha,-,J,Gu,Gl,q,Z,-,final⟩ := sel H
  -- An outer ball about the origin with the clearance.
  have hq : Bornology.IsBounded q.support := hp.subset Z.stronger.support_subset
  obtain ⟨ρ,hρ⟩ := hq.closure.subset_closedBall (0 : Geometry.Ambient (n₀+2))
  have hcpos : 0 < c := pos_of_mul_pos_left Z.tau_pos ha.le
  have τpos := certifiedRadius_pos hcpos (mul_pos hm hr₀)
  have hL : 0 < |ρ|+1+2*(certifiedRadius c (m*r₀)) := by positivity
  have clear : closure q.support ⊆
      closedBall (0 : Geometry.Ambient (n₀+2))
        (|ρ|+1+2*(certifiedRadius c (m*r₀))-2*(certifiedRadius c (m*r₀))) :=
    hρ.trans (closedBall_subset_closedBall (by linarith [le_abs_self ρ]))
  have big : closure q.support ⊆
      ball (0 : Geometry.Ambient (n₀+2)) (|ρ|+1+2*(certifiedRadius c (m*r₀))) :=
    hρ.trans (closedBall_subset_ball (by linarith [le_abs_self ρ]))
  exact final hL big clear (twoHole F J Gu Gl q a ha Z 0 _ hL big) hr hs hμ hmicro σ extendible
    step D dim

end ExtendibilityPaper.SectionNine.ReversePhysical

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_tame_support_disk_of_completedArms,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_of_site_free_tame_holes,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_certified_reverse_extendible,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.certified_reverse_extendible] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.certified_reverse_extendible
