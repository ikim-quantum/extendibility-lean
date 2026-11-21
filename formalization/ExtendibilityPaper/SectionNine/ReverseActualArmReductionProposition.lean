import ExtendibilityPaper.SectionNine.ReverseActualArmReductionAnnulus
import ExtendibilityPaper.SectionNine.ReverseActualArmMarksProposition
import ExtendibilityPaper.SectionNine.ReverseArmSourceTameArms
import ExtendibilityPaper.Geometry.SmoothDiskParallelTameness

/-! Proposition 9.12 on the doubled source from the tameness of the two holes.

The completed arms are taken at the manuscript thickness `δ=a/20`. The
hypotheses are: the reference disk `F` is tame as an embedded hypersurface
at a radius `R₀≥4a`, the two hole disks are tame at a common radius
`τ≤a/160`, the doubled source has an unmarked presentation as a disk
with two holes, and the state is microscopically extendible at the
manuscript scales for the working radius `τ/2`.

Everything else is derived. The source is tame at radius `τ/2` by
`armPair_isTame_recipe`. The support disk is the outward parallel disk of
`F` at distance `a`, tame at radius `R₀-a`. The three round shell
parametrizations are tame at radius `τ/2`, and the hole faces of the two
arms have outer collars of depth `τ`, by `holed_annulus_tame`. The round
outer ball is tame at its own radius.

The outer ball has center `c` and radius `L`. The only condition on it is
`closure q.support ⊆ closedBall c (L-2τ)`, which holds for every center
and every large radius. The conclusion does not depend on the ball.

Site labels. The first theorem admits any labels compatible with the
physical configuration. The second uses the labels of the closed support:
a site in an open region has the label of that region and a site on the
frontier of the support is assigned to `E`. No hypothesis on the
positions of the sites is used. -/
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

section Sites
variable (q : MicroRecipe.Configuration (Geometry.Ambient (n₀+2)))
  (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))) (hq : Bornology.IsBounded q.support)
  (openS : IsOpen q.support)

/-- The sites on the frontier of the support. -/
def seamSites : Finset H.Site :=
  H.regionSites (frontier q.support) (hq.closure.subset frontier_subset_closure)

include openS in
theorem seamSites_off {s : H.Site} (hs : s ∈ seamSites q H hq) : H.position s ∉ q.support := by
  have h : H.position s ∈ frontier q.support := (H.mem_regionSites _ _ s).mp hs
  rw [openS.frontier_eq] at h
  exact h.2

/-- The site labels of the closed support. A site in an open region has
the label of that region; a site on the frontier of the support is
assigned to `E`. -/
def closedConfiguration : FiniteLocalAxioms.Configuration H.Site where
  B := (q.ambientConfiguration H hq).B
  C := (q.ambientConfiguration H hq).C
  D := (q.ambientConfiguration H hq).D
  E := (q.ambientConfiguration H hq).E ∪ seamSites q H hq
  disjoint_BC := (q.ambientConfiguration H hq).disjoint_BC
  disjoint_BD := (q.ambientConfiguration H hq).disjoint_BD
  disjoint_BE := Finset.disjoint_union_right.mpr ⟨(q.ambientConfiguration H hq).disjoint_BE,
    Finset.disjoint_left.mpr fun s hs seam => seamSites_off q H hq openS seam
      (q.B_subset_support ((MicroRecipe.Configuration.mem_ambientConfiguration_B q H hq s).mp hs))⟩
  disjoint_CD := (q.ambientConfiguration H hq).disjoint_CD
  disjoint_CE := Finset.disjoint_union_right.mpr ⟨(q.ambientConfiguration H hq).disjoint_CE,
    Finset.disjoint_left.mpr fun s hs seam => seamSites_off q H hq openS seam
      (q.C_subset_support ((MicroRecipe.Configuration.mem_ambientConfiguration_C q H hq s).mp hs))⟩
  disjoint_DE := Finset.disjoint_union_right.mpr ⟨(q.ambientConfiguration H hq).disjoint_DE,
    Finset.disjoint_left.mpr fun s hs seam => seamSites_off q H hq openS seam
      (q.D_subset_support ((MicroRecipe.Configuration.mem_ambientConfiguration_D q H hq s).mp hs))⟩

theorem mem_closedConfiguration_support (s : H.Site) :
    s ∈ (closedConfiguration q H hq openS).support ↔ H.position s ∈ closure q.support := by
  have amb := MicroRecipe.Configuration.mem_ambientConfiguration_support q H hq s
  have seam : s ∈ seamSites q H hq ↔ H.position s ∈ frontier q.support := H.mem_regionSites _ _ s
  change s ∈ (q.ambientConfiguration H hq).B ∪ ((q.ambientConfiguration H hq).C ∪
    ((q.ambientConfiguration H hq).D ∪ ((q.ambientConfiguration H hq).E ∪ seamSites q H hq))) ↔ _
  have split : s ∈ (q.ambientConfiguration H hq).B ∪ ((q.ambientConfiguration H hq).C ∪
      ((q.ambientConfiguration H hq).D ∪ ((q.ambientConfiguration H hq).E ∪ seamSites q H hq))) ↔
      s ∈ (q.ambientConfiguration H hq).support ∨ s ∈ seamSites q H hq := by
    change _ ↔ s ∈ (q.ambientConfiguration H hq).B ∪ ((q.ambientConfiguration H hq).C ∪
      ((q.ambientConfiguration H hq).D ∪ (q.ambientConfiguration H hq).E)) ∨ _
    simp only [Finset.mem_union]
    tauto
  rw [split,amb,seam,closure_eq_self_union_frontier]
  rfl

/-- Without sites on the frontier of the support the labels of the closed
support are the labels of the physical configuration. -/
theorem closedConfiguration_eq_ambient (free : ∀ s : H.Site, H.position s ∉ frontier q.support) :
    closedConfiguration q H hq openS=q.ambientConfiguration H hq := by
  have empty : seamSites q H hq=∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro s hs
    exact free s ((H.mem_regionSites _ _ s).mp hs)
  have E : (q.ambientConfiguration H hq).E ∪ seamSites q H hq=(q.ambientConfiguration H hq).E := by
    rw [empty,Finset.union_empty]
  cases h : q.ambientConfiguration H hq
  simp only [closedConfiguration,h] at E ⊢
  simp only [E]

end Sites

section Wiring
variable (F : SmoothDiskEmbedding (n₀+2)) (i : Fin (n₀+2)) {a : ℝ}
  {J Gu Gl : SmoothDiskEmbedding (n₀+2)}
  {q : MicroRecipe.Configuration (Geometry.Ambient (n₀+2))}
  (CA : CompletedArms F i a (a/20) J q Gu Gl) (ha : 0<a) (hJ : J.image=q.C)

local notation "Q[" h "," b "]" => armPair F i CA ha (div_pos ha (by norm_num)) hJ h b

include CA ha in
/-- The closed support is the image of a smooth disk whose interior is the
support and which is tame at radius `R₀-a`. -/
theorem exists_tame_support_disk {R₀ : ℝ} (tame : F.IsTameBoundary R₀) (h4 : 4*a≤R₀) :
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

include CA ha in
/-- The support is bounded. -/
theorem isBounded_support : Bornology.IsBounded q.support := by
  rw [CA.support,F.configuration_support_eq_thickening i ha]
  exact F.isCompact_image.isBounded.thickening

include CA ha in
/-- Every center admits all large radii. -/
theorem exists_outer_radius (c : Geometry.Ambient (n₀+2)) (τ : ℝ) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀≤L → closure q.support ⊆ closedBall c (L-2*τ) := by
  obtain ⟨ρ,hρ⟩ := (isBounded_support F i CA ha).closure.subset_closedBall c
  exact ⟨ρ+2*τ,fun L hL => hρ.trans (closedBall_subset_closedBall (by linarith))⟩

section Fixed
variable {c : Geometry.Ambient (n₀+2)} {L : ℝ} (hL : 0<L) (big : closure q.support ⊆ ball c L)

/-- Proposition 9.12 on the doubled source of the actual completed arms,
for any compatible site labels, from the tameness of the reference disk
and of the two holes, the unmarked presentation of the source, and the
microscopic extendibility of the state. -/
theorem reverse_extendible_of_tame_holes {R₀ τ : ℝ} (tameF : F.IsTameBoundary R₀)
    (h4 : 4*a≤R₀) (tameU : Gu.IsTameBoundary τ) (tameL : Gl.IsTameBoundary τ) (hτ : τ≤a/160)
    (clear : closure q.support ⊆ closedBall c (L-2*τ)) :
    letI := (Q[hL,big]).atlas.chartedSpace
    letI := (Q[hL,big]).atlas.boundaryChartedSpace
    ∀ {r : ℝ} (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))) (hr : 0 < r)
      (_ : r≤(MainScales.constants (n₀+2)).macroscopic*(τ/16))
      (_ : PuncturedPresentation (n₀+2) (Q[hL,big]).Source (Q[hL,big]).atlas.Boundary)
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
  letI := (Q[hL,big]).atlas.chartedSpace
  letI := (Q[hL,big]).atlas.boundaryChartedSpace
  intro r H hr hs material p hsupp hB hC hD micro hμ hmicro σ extendible step D dim
  have τpos : 0 < τ := tameU.1
  -- The radius exceeds the clearance.
  have L2 : 2*τ≤L := by
    have y : Gu.image.Nonempty := range_nonempty _
    obtain ⟨y,hy⟩ := y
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
    armPair_isTame_recipe F i CA ha hJ hL big tameU tameL margin hτ (by linarith) le_rfl
  -- The shells.
  obtain ⟨X⟩ := exists_armAnnuli F i CA ha hL big tameF h4
  obtain ⟨K,imageK,interiorK,tameK⟩ := exists_tame_support_disk F i CA ha tameF h4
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
  exact reverse_extendible_of_actual_arm_source F i CA ha (div_pos ha (by norm_num)) hJ hL big
    tameF h4 X collar curv H hR hr hs' tameA tameB moving tameO material p hsupp hB hC hD hμ
    hmicro σ extendible step D dim

/-- Proposition 9.12 on the doubled source of the actual completed arms
for the site labels of the closed support. -/
theorem reverse_extendible_of_tame_holes_closed {R₀ τ : ℝ} (tameF : F.IsTameBoundary R₀)
    (h4 : 4*a≤R₀) (tameU : Gu.IsTameBoundary τ) (tameL : Gl.IsTameBoundary τ) (hτ : τ≤a/160)
    (clear : closure q.support ⊆ closedBall c (L-2*τ)) :
    letI := (Q[hL,big]).atlas.chartedSpace
    letI := (Q[hL,big]).atlas.boundaryChartedSpace
    ∀ {r : ℝ} (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))) (hr : 0 < r)
      (_ : r≤(MainScales.constants (n₀+2)).macroscopic*(τ/16))
      (_ : PuncturedPresentation (n₀+2) (Q[hL,big]).Source (Q[hL,big]).atlas.Boundary)
      {micro : ℝ} (_ : 0 < micro) (_ : micro≤(MainScales.constants (n₀+2)).microscopic*r)
      (σ : GlobalState H.siteBasis) (_ : MicroExtendible H σ micro r)
      (_ : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
      (D : ℕ) (_ : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D),
      ReverseExtendible ((QChannel.reindex
        ((closedConfiguration q H (isBounded_support F i CA ha)
          (isOpen_support F i CA ha)).supportCoordinates H.siteBasis)).mapState
        (σ.state (closedConfiguration q H (isBounded_support F i CA ha)
          (isOpen_support F i CA ha)).support)) := by
  letI := (Q[hL,big]).atlas.chartedSpace
  letI := (Q[hL,big]).atlas.boundaryChartedSpace
  intro r H hr hs material micro hμ hmicro σ extendible step D dim
  have hq := isBounded_support F i CA ha
  refine reverse_extendible_of_tame_holes F i CA ha hJ hL big tameF h4 tameU tameL hτ clear H hr hs
    material (closedConfiguration q H hq (isOpen_support F i CA ha)) ?_ ?_ ?_ ?_ hμ hmicro σ
    extendible step D dim
  · exact mem_closedConfiguration_support q H hq (isOpen_support F i CA ha)
  · intro s hs
    exact subset_closure ((MicroRecipe.Configuration.mem_ambientConfiguration_B q H hq s).mp hs)
  · intro s
    exact MicroRecipe.Configuration.mem_ambientConfiguration_C q H hq s
  · intro s hs
    exact subset_closure ((MicroRecipe.Configuration.mem_ambientConfiguration_D q H hq s).mp hs)

end Fixed

/-- Proposition 9.12 on the doubled source of the actual completed arms
with no condition on the outer ball: for every center, every large radius
is admitted. -/
theorem reverse_extendible_recipe {R₀ τ : ℝ} (tameF : F.IsTameBoundary R₀)
    (h4 : 4*a≤R₀) (tameU : Gu.IsTameBoundary τ) (tameL : Gl.IsTameBoundary τ) (hτ : τ≤a/160)
    (c : Geometry.Ambient (n₀+2)) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ closure q.support ⊆ ball c L₀ ∧
      ∀ (L : ℝ) (hL : 0 < L) (big : closure q.support ⊆ ball c L), L₀≤L →
      letI := (Q[hL,big]).atlas.chartedSpace
      letI := (Q[hL,big]).atlas.boundaryChartedSpace
      ∀ {r : ℝ} (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))) (hr : 0 < r)
        (_ : r≤(MainScales.constants (n₀+2)).macroscopic*(τ/16))
        (_ : PuncturedPresentation (n₀+2) (Q[hL,big]).Source (Q[hL,big]).atlas.Boundary)
        {micro : ℝ} (_ : 0 < micro) (_ : micro≤(MainScales.constants (n₀+2)).microscopic*r)
        (σ : GlobalState H.siteBasis) (_ : MicroExtendible H σ micro r)
        (_ : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
        (D : ℕ) (_ : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D),
        ReverseExtendible ((QChannel.reindex
          ((closedConfiguration q H (isBounded_support F i CA ha)
            (isOpen_support F i CA ha)).supportCoordinates H.siteBasis)).mapState
          (σ.state (closedConfiguration q H (isBounded_support F i CA ha)
            (isOpen_support F i CA ha)).support)) := by
  have τpos : 0 < τ := tameU.1
  obtain ⟨L₁,hL₁⟩ := exists_outer_radius F i CA ha c τ
  have point : (closure q.support).Nonempty := by
    obtain ⟨y,hy⟩ : Gu.image.Nonempty := range_nonempty _
    exact ⟨y,CA.upper_hole hy⟩
  obtain ⟨y,hy⟩ := point
  have base : 2*τ≤L₁ := by
    have yc := hL₁ L₁ le_rfl hy
    rw [mem_closedBall] at yc
    linarith [dist_nonneg (x:=y) (y:=c)]
  refine ⟨L₁,by linarith,?_,?_⟩
  · intro z hz
    have zc := hL₁ L₁ le_rfl hz
    rw [mem_closedBall] at zc
    rw [mem_ball]
    linarith
  · intro L hL big large
    exact reverse_extendible_of_tame_holes_closed F i CA ha hJ hL big tameF h4 tameU tameL hτ
      (hL₁ L large)

end Wiring
end ExtendibilityPaper.SectionNine.ReversePhysical

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.closedConfiguration_eq_ambient,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_tame_support_disk,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_of_tame_holes,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_of_tame_holes_closed,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_recipe] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_recipe
