import ExtendibilityPaper.SectionNine.ReverseArmSourceTameShell
import ExtendibilityPaper.SectionNine.ReverseActualArmSourceCompleted
import ExtendibilityPaper.Geometry.RoundBallFixedScale

/-! Tameness of the actual doubled source of the reverse bridge.

The source is the doubling of the two completed arms along the core `C`,
as constructed from `CompletedArms`. Its two sheets are a round ball with
the open hole `Gu`, respectively `Gl`, removed.

Dominance is quantitative. The core lies in the smooth disk `F` and the
support is the open `a`-neighborhood of `F`, so the ball of radius `a`
about a core point lies in the support. The attaching regions `B` and `D`
are farther apart than `δ`, so a ball of radius `δ/2` misses the closure of
one of them. Inside the ball of radius `min (δ/2) a` about a core point the
first sheet, which is the annulus outside the support with the closure of
`B` and the core, is therefore the core when the ball misses the closure
of `B`, and likewise the second sheet when it misses the closure of `D`.

The two holes lie in the closed support. If the `g`-neighborhood of the
support lies in the outer ball and both holes are tame at radius `τ` as
embedded hypersurfaces, then the immersion of the doubled source is tame
at radius `min (min τ L) (min (g/2) (min (δ/2) a/4))/2`. For the recipe
separation `δ = a/20` and `τ ≤ a/160`, with `τ ≤ L` and `2*τ ≤ g`, this is
`τ/2`. The tame radius of the holes is a hypothesis here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReverseActualArmSource
open ExtendibilityPaper.Geometry SmoothHoledBall MicroRecipe ReverseCompletedArm
variable {d : ℕ} [NeZero d]

section Arms
variable (F : SmoothDiskEmbedding d) (i : Fin d) {a δ : ℝ} {J Gu Gl : SmoothDiskEmbedding d}
  {q : Configuration (Ambient d)} (CA : CompletedArms F i a δ J q Gu Gl)
  (ha : 0 < a) (hδ : 0 < δ) (hJ : J.image=q.C) {c : Ambient d} {L : ℝ} (hL : 0 < L)
  (big : closure q.support ⊆ ball c L)

include CA ha in
/-- The core has distance at least `a` from the complement of the
support. -/
theorem ball_core_subset_support {x : Ambient d} (hx : x ∈ q.C) : ball x a ⊆ q.support := by
  rw [CA.support,F.configuration_support_eq_thickening i ha]
  have inF : x ∈ F.image := by
    rw [CA.core,F.configuration_C i a] at hx
    exact interior_subset hx.1
  intro y hy
  exact mem_thickening_iff.mpr ⟨x,inF,mem_ball.mp hy⟩

include CA in
/-- A ball of radius `δ/2` misses the closure of one of the two attaching
regions. -/
theorem ball_misses_closure (x : Ambient d) :
    Disjoint (ball x (δ/2)) (closure q.B) ∨ Disjoint (ball x (δ/2)) (closure q.D) := by
  by_contra h
  obtain ⟨hB,hD⟩ := not_or.mp h
  obtain ⟨y,yb,yB⟩ := not_disjoint_iff.mp hB
  obtain ⟨z,zb,zD⟩ := not_disjoint_iff.mp hD
  rw [mem_ball] at yb zb
  have close : dist y z < δ := by
    have tri := dist_triangle y x z
    rw [dist_comm x z] at tri
    linarith
  obtain ⟨b,hb,db⟩ := Metric.mem_closure_iff.mp yB ((δ-dist y z)/2) (half_pos (sub_pos.mpr close))
  obtain ⟨e,he,de⟩ := Metric.mem_closure_iff.mp zD ((δ-dist y z)/2) (half_pos (sub_pos.mpr close))
  have far := CA.separated b hb e he
  have t₁ := dist_triangle b y e
  have t₂ := dist_triangle y z e
  rw [dist_comm b y] at t₁
  linarith

local notation "P" => armPair F i CA ha hδ hJ hL big

/-- **Quantitative dominance of the actual source.** The ball of radius
`min (δ/2) a` about a core point meets one of the two arms only in the
core. -/
theorem armPair_dominant : (P).Dominant (min (δ/2) a) := by
  intro x hx
  have hxC : x ∈ q.C := hx
  have supp := ball_core_subset_support F i CA ha hxC
  rcases ball_misses_closure F i CA x with missB|missD
  · refine ⟨false,?_⟩
    rintro y ⟨yb,ys⟩
    have y₁ : y ∈ ball x (δ/2) := ball_subset_ball (min_le_left _ _) yb
    have y₂ : y ∈ ball x a := ball_subset_ball (min_le_right _ _) yb
    rw [(armPair_sheet_false F i CA ha hδ hJ hL big).2] at ys
    rcases ys with (out|inB)|inC
    · exact absurd (supp y₂) out.2
    · exact absurd inB (disjoint_left.mp missB y₁)
    · exact inC
  · refine ⟨true,?_⟩
    rintro y ⟨yb,ys⟩
    have y₁ : y ∈ ball x (δ/2) := ball_subset_ball (min_le_left _ _) yb
    have y₂ : y ∈ ball x a := ball_subset_ball (min_le_right _ _) yb
    rw [(armPair_sheet_true F i CA ha hδ hJ hL big).2] at ys
    rcases ys with (out|inD)|inC
    · exact absurd (supp y₂) out.2
    · exact absurd inD (disjoint_left.mp missD y₁)
    · exact inC

include CA in
/-- A margin of the support inside the outer ball is a buffer of both
holes. -/
theorem hole_buffer {g : ℝ} (margin : thickening g q.support ⊆ closedBall c L) (k : Bool) :
    thickening g (cond k Gl Gu).image ⊆ closedBall c L := by
  have inSupp : (cond k Gl Gu).image ⊆ closure q.support := by
    cases k
    · exact CA.upper_hole
    · exact CA.lower_hole
  have step := thickening_subset_of_subset g inSupp
  rw [thickening_closure] at step
  exact step.trans margin

/-- **Tameness of the actual doubled source.** If both holes are tame at
radius `τ` and the `g`-neighborhood of the support lies in the outer ball
of radius `L`, the doubled immersion has a unit normal with curvature
bound and an inward normal collar at the stated radius. -/
theorem armPair_isTame {τ g : ℝ} (tameU : Gu.IsTameBoundary τ) (tameL : Gl.IsTameBoundary τ)
    (hg : 0 < g) (margin : thickening g q.support ⊆ closedBall c L) :
    letI := (P).atlas.chartedSpace
    letI := (P).atlas.boundaryChartedSpace
    (P).region.IsTame (min (min τ L) (min (g/2) (min (δ/2) a/4))/2) := by
  have hs (k : Bool) : (P).sheet k=
      closedBall (P).center (P).radius \ interior (cond k Gl Gu).image := by
    cases k
    · exact (armPair_sheet_false F i CA ha hδ hJ hL big).1
    · exact (armPair_sheet_true F i CA ha hδ hJ hL big).1
  have tame (k : Bool) : (cond k Gl Gu).IsTameBoundary τ := by
    cases k
    · exact tameU
    · exact tameL
  exact (P).isTame_of_tame_holes (fun k => cond k Gl Gu) hs tame hg
    (hole_buffer F i CA margin) (lt_min (by positivity) ha)
    (armPair_dominant F i CA ha hδ hJ hL big)

/-- Tameness of the actual doubled source at any radius `κ` below the
five scales: `2*κ ≤ τ`, `2*κ ≤ L`, `4*κ ≤ g`, `16*κ ≤ δ` and `8*κ ≤ a`. -/
theorem armPair_isTame_at {τ g κ : ℝ} (tameU : Gu.IsTameBoundary τ) (tameL : Gl.IsTameBoundary τ)
    (margin : thickening g q.support ⊆ closedBall c L) (hκ : 0 < κ) (κτ : 2*κ ≤ τ)
    (κL : 2*κ ≤ L) (κg : 4*κ ≤ g) (κδ : 16*κ ≤ δ) (κa : 8*κ ≤ a) :
    letI := (P).atlas.chartedSpace
    letI := (P).atlas.boundaryChartedSpace
    (P).region.IsTame κ := by
  letI := (P).atlas.chartedSpace
  letI := (P).atlas.boundaryChartedSpace
  have le : κ ≤ min (min τ L) (min (g/2) (min (δ/2) a/4))/2 := by
    rw [le_div_iff₀ two_pos]
    refine le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) ?_)
    rw [le_div_iff₀ four_pos]
    exact le_min (by linarith) (by linarith)
  have tame := armPair_isTame F i CA ha hδ hJ hL big tameU tameL (by linarith) margin
  obtain ⟨_,normal,curv,⟨u⟩⟩ := tame
  exact ⟨hκ,normal,curv.mono le,⟨u.restrictScale le⟩⟩

end Arms

/-- At the recipe separation `a/20`, holes tame at radius `τ ≤ a/160` give
a doubled immersion tame at radius `τ/2`, once `τ ≤ L` and the support has
margin `2*τ` inside the outer ball. -/
theorem armPair_isTame_recipe (F : SmoothDiskEmbedding d) (i : Fin d) {a : ℝ}
    {J Gu Gl : SmoothDiskEmbedding d} {q : Configuration (Ambient d)}
    (CA : CompletedArms F i a (a/20) J q Gu Gl) (ha : 0 < a) (hJ : J.image=q.C)
    {c : Ambient d} {L : ℝ} (hL : 0 < L) (big : closure q.support ⊆ ball c L) {τ g : ℝ}
    (tameU : Gu.IsTameBoundary τ) (tameL : Gl.IsTameBoundary τ)
    (margin : thickening g q.support ⊆ closedBall c L) (hτ : τ ≤ a/160) (τL : τ ≤ L)
    (τg : 2*τ ≤ g) :
    letI := (armPair F i CA ha (div_pos ha (by norm_num)) hJ hL big).atlas.chartedSpace
    letI := (armPair F i CA ha (div_pos ha (by norm_num)) hJ hL big).atlas.boundaryChartedSpace
    (armPair F i CA ha (div_pos ha (by norm_num)) hJ hL big).region.IsTame (τ/2) := by
  have τpos : 0 < τ := tameU.1
  exact armPair_isTame_at F i CA ha (div_pos ha (by norm_num)) hJ hL big tameU tameL margin
    (by positivity) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- The tame source of the reverse bridge in the selected physical recipe
of Theorem 9.13. For the completed arms of the recipe, every round ball
containing the support with a margin, and every tame radius `τ ≤ a/160` of
the two holes below the radius of the ball and half the margin, the
doubled source of the two arms is dominant at radius `a/40` and its
immersion is tame at radius `τ/2`. -/
theorem exists_recipe_arm_source_tame {n : ℕ} {m r b R : ℝ} (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (2*m) 4*r ≤ b) :
    ∃ (F J Gu Gl : SmoothDiskEmbedding (n+1)) (q : Configuration (Ambient (n+1))),
      Configuration.Stronger q p.configuration ∧ J.image=q.C ∧
      CompletedArms F (Fin.last n) (m*r) (m*r/20) J q Gu Gl ∧
      ∀ (c : Ambient (n+1)) (L g τ : ℝ), 0 < L → closure q.support ⊆ ball c L →
        thickening g q.support ⊆ closedBall c L → Gu.IsTameBoundary τ → Gl.IsTameBoundary τ →
        τ ≤ m*r/160 → τ ≤ L → 2*τ ≤ g →
        ∃ P : SheetPair (n+1), P.core=q.C ∧
          P.sheet false=closedBall c L \ interior Gu.image ∧
          P.sheet true=closedBall c L \ interior Gl.image ∧ P.Dominant (m*r/40) ∧
          (letI := P.atlas.chartedSpace
           letI := P.atlas.boundaryChartedSpace
           P.region.IsTame (τ/2)) := by
  obtain ⟨F,J,Gu,Gl,q,_,_,strong,hJ,_,CA⟩ := exists_uniform_completed_arm_disks hm hr p hlarge
  have ha : 0 < m*r := mul_pos hm hr
  refine ⟨F,J,Gu,Gl,q,strong,hJ,CA,fun c L g τ hL big margin tameU tameL hτ τL τg => ?_⟩
  have hδ : 0 < m*r/20 := div_pos ha (by norm_num)
  refine ⟨armPair F (Fin.last n) CA ha hδ hJ hL big,rfl,
    (armPair_sheet_false F (Fin.last n) CA ha hδ hJ hL big).1,
    (armPair_sheet_true F (Fin.last n) CA ha hδ hJ hL big).1,
    (armPair_dominant F (Fin.last n) CA ha hδ hJ hL big).mono
      (le_min (by linarith) (by linarith)),
    armPair_isTame_recipe F (Fin.last n) CA ha hJ hL big tameU tameL margin hτ τL τg⟩

end ExtendibilityPaper.SectionNine.ReverseActualArmSource

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseActualArmSource.ball_core_subset_support,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.ball_misses_closure,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.armPair_dominant,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.hole_buffer,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.armPair_isTame,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.armPair_isTame_at,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.armPair_isTame_recipe,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.exists_recipe_arm_source_tame] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseActualArmSource.exists_recipe_arm_source_tame
