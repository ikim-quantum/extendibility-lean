import ExtendibilityPaper.SectionNine.ReverseEquatorMaterialInsideOut
import ExtendibilityPaper.SectionNine.ReverseMetricArmSourceCut
import ExtendibilityPaper.SectionNine.ReverseRecipePhysicalConclusion

/-! # The doubled source of the completed arms is a disk with two holes

For two holes bounded by metric cap tubes about the two poles, the doubled
source of the completed arms in a round outer ball is embedded onto the
inward core with two open smooth disks removed. The round coordinates of
the core are the marked chart of the disk followed by its inward parallel
motion, as in the cut of the same source. Each hole is the exterior of the
core near a cap which passes the equator, so the two sheets have
inside-out charts which fix the cap sides of the core, and the gluing
across the equatorial slab applies.

For the certified arms of the selected recipe this is an unmarked
presentation of the doubled source `certifiedPair` in every enclosure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Function Topology
open scoped Manifold InnerProductSpace ContDiff

namespace ExtendibilityPaper.SectionNine.ReverseEquatorMaterial
open ExtendibilityPaper.Geometry RoundBall MicroRecipe ReverseParallelCore ReverseCompletedArm
  ReverseArmHeightWall ReverseActualArmSource
open ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.SectionNine.ReverseArmSourceCut
open ExtendibilityPaper.SectionNine.ReverseCompletedArmTameness

variable {m : ℕ} [NeZero m] (F : SmoothDiskEmbedding (m+1))
  (ν : F.toImmersedRegion.UnitNormal) {R : ℝ}
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-R) R))
  (curv : F.toImmersedRegion.CurvatureBound ν R)
variable (i : Fin (m+1)) {a c₁ c₂ : ℝ}

local notation "e" => (EuclideanSpace.single i (1:ℝ) : Ambient (m+1))

include tube curv in
/-- The unmarked presentation of the doubled source of the completed arms
for two holes which satisfy the metric wall estimates. In every round ball
containing the closed support the doubled source `armPair` is embedded, by
a smooth immersion for its halfspace atlas, onto the core `C` with two
open smooth disks removed. -/
theorem exists_metric_arm_puncturedPresentation (hR : 0 < R) (ha : 0 < a) (haR : a ≤ R/4)
    {δ : ℝ} (hδ : 0 < δ) (hc₁ : a < c₁)
    {J Gu Gl : SmoothDiskEmbedding (m+1)} {q : Configuration (Ambient (m+1))}
    (CA : CompletedArms F i a δ J q Gu Gl)
    (Su : MetricSandwich F e a c₁ c₂ Gu.image)
    (Sl : MetricSandwich F (-e) a c₁ c₂ Gl.image)
    {center : Ambient (m+1)} {L : ℝ} (hL : 0 < L) (big : closure q.support ⊆ ball center L) :
    letI := (armPair F i CA ha hδ CA.occupied.image hL big).atlas.chartedSpace
    letI := (armPair F i CA ha hδ CA.occupied.image hL big).atlas.boundaryChartedSpace
    ∃ Q : PuncturedPresentation (m+1) (armPair F i CA ha hδ CA.occupied.image hL big).Source
      (armPair F i CA ha hδ CA.occupied.image hL big).atlas.Boundary, Q.body.image = q.C := by
  obtain ⟨Ψ,ballEq,sphereEq,upper,lower⟩ := BridgeMarkedDiskAmbient.exists_marked_chart F i
  have hab : |-a| ≤ R/4 := by rwa [abs_neg,abs_of_pos ha]
  let Θ := Ψ.trans (F.smoothOutwardDiffeomorph ν hR tube (-a) hab curv)
  have core : Θ '' closedBall 0 1 = q.C := by
    rw [CA.core,F.configuration_C_eq_innerCore i ha,← F.smoothInnerDisk_image ν hR tube ha haR curv]
    exact core_chart_image F ν tube curv hR ha haR hab Ψ ballEq
  rw [← nearPatch_pole F i] at upper
  rw [← nearPatch_neg_pole F i] at lower
  obtain ⟨εu,posU,boundU,Xu⟩ := capExterior_of_metricSandwich F ν tube curv e (norm_pole i)
    hR ha haR hc₁ Gu Su Ψ ballEq sphereEq upper hab
  obtain ⟨εl,posL,_,Xl⟩ := capExterior_of_metricSandwich F ν tube curv (-e) (norm_neg_pole i)
    hR ha haR hc₁ Gl Sl Ψ ballEq sphereEq lower hab
  obtain ⟨ε,hεdef⟩ : ∃ ε : ℝ, ε = min εu εl := ⟨_,rfl⟩
  have pos : 0 < ε := hεdef ▸ lt_min posU posL
  have leU : ε ≤ εu := hεdef ▸ min_le_left _ _
  have leL : ε ≤ εl := hεdef ▸ min_le_right _ _
  have bound : ε ≤ 1/2 := leU.trans boundU
  exact exists_puncturedPresentation_of_caps (armPair F i CA ha hδ CA.occupied.image hL big)
    (fun k => cond k Gl Gu) Θ e (norm_pole i) pos bound
    (fun k => by
      cases k
      · exact (armPair_sheet_false F i CA ha hδ CA.occupied.image hL big).1
      · exact (armPair_sheet_true F i CA ha hδ CA.occupied.image hL big).1)
    core (fun _ hx => big (subset_closure (core_subset_support q hx)))
    (fun k => by
      cases k
      · exact CA.upper_hole.trans big
      · exact CA.lower_hole.trans big)
    (Xu.mono leU) (Xl.mono leL)

end ExtendibilityPaper.SectionNine.ReverseEquatorMaterial

namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry MicroRecipe ReverseArmSourceCut ReverseCompletedArm
open ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.SectionNine.ReverseEquatorMaterial

variable {n : ℕ} {F J Gu Gl : SmoothDiskEmbedding (n+2)}
  {q p : Configuration (Geometry.Ambient (n+2))} {a τ : ℝ} {ha : 0 < a}

/-- The doubled source of the certified arms has an unmarked presentation
as a disk with two holes in every enclosure: it is embedded onto the core
`C` with two open smooth disks removed. -/
theorem certifiedPair_puncturedPresentation (Z : CertifiedArmsAt F J Gu Gl q p a ha τ)
    {center : Geometry.Ambient (n+2)} {L : ℝ} (hL : 0 < L)
    (big : closure q.support ⊆ ball center L) :
    Nonempty (CertifiedSourcePresentation Z hL big) := by
  obtain ⟨hR,ν,curv,inj⟩ := Z.tame
  obtain ⟨Q,_⟩ := exists_metric_arm_puncturedPresentation (m := n+1) F ν inj curv (Fin.last (n+1))
    hR ha (by linarith) (show 0 < a/20 by positivity) (show a < 5*a/4 by linarith)
    (certified_arms_twentieth Z) Z.upper_sandwich Z.lower_sandwich hL big
  exact ⟨Q⟩

end ExtendibilityPaper.SectionNine.ReversePhysical

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.exists_metric_arm_puncturedPresentation,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.certifiedPair_puncturedPresentation] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.certifiedPair_puncturedPresentation
