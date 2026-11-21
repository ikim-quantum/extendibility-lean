import ExtendibilityPaper.Geometry.NearIdentityGraphCoordinates
import ExtendibilityPaper.Geometry.GluedDiskSphere
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-! # Ordering the two actual microscopic graph sheets

Disjoint open sheet images, as supplied by the original sphere embedding,
force distinct heights over the common base. Connectedness then proves the
single global choice of upper and lower sheet in manuscript `hmp_prop`.
No linking-number or strict ordering hypothesis is used for the dichotomy.
-/
noncomputable section
open Set Metric
open scoped NNReal

namespace ExtendibilityPaper.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f g : E → E × ℝ}

theorem diskSheetGraphHeight_ne_of_disjoint
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : E) 1))
    (hg : LipschitzOnWith (1 / 2) (fun x => g x - (x, 0)) (closedBall (0 : E) 1))
    (hfg : EqOn f g (sphere (0 : E) 1))
    (hdisj : ∀ x ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1, f x ≠ g y)
    {z : E} (hz : z ∈ diskSheetBaseHomeomorph f hf '' ball (0 : E) 1) :
    diskSheetGraphHeight f hf z ≠ diskSheetGraphHeight g hg z := by
  have hz' : z ∈ diskSheetBaseHomeomorph g hg '' ball (0 : E) 1 := by
    rwa [← diskSheetBaseHomeomorph_image_ball_eq hf hg hfg]
  obtain ⟨x, hx, hfx⟩ := hz
  obtain ⟨y, hy, hgy⟩ := hz'
  intro he
  apply hdisj x hx y hy
  rw [← diskSheetExtension_agrees f (ball_subset_closedBall hx),
    ← diskSheetExtension_agrees g (ball_subset_closedBall hy),
    diskSheetExtension_eq_graph f hf x, diskSheetExtension_eq_graph g hg y,
    hfx, hgy, he]

theorem diskSheetGraphHeight_lt_everywhere
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : E) 1))
    (hg : LipschitzOnWith (1 / 2) (fun x => g x - (x, 0)) (closedBall (0 : E) 1))
    (hfg : EqOn f g (sphere (0 : E) 1))
    (hdisj : ∀ x ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1, f x ≠ g y)
    {z₀ : E} (hz₀ : z₀ ∈ diskSheetBaseHomeomorph f hf '' ball (0 : E) 1)
    (horder : diskSheetGraphHeight f hf z₀ < diskSheetGraphHeight g hg z₀) :
    ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0 : E) 1,
      diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z := by
  intro z hz
  by_contra hn
  have hc := (convex_ball (0 : E) 1).isPreconnected.image
    (diskSheetBaseHomeomorph f hf) (diskSheetBaseHomeomorph f hf).continuous.continuousOn
  obtain ⟨w, hw, heq⟩ := hc.intermediate_value₂ hz₀ hz
    (diskSheetGraphHeight_lipschitz f hf).continuous.continuousOn
    (diskSheetGraphHeight_lipschitz g hg).continuous.continuousOn horder.le (le_of_not_gt hn)
  exact diskSheetGraphHeight_ne_of_disjoint hf hg hfg hdisj hw heq

/-- Exactly one orientation can be chosen for the whole connected base. -/
theorem diskSheetGraphHeight_order_dichotomy
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : E) 1))
    (hg : LipschitzOnWith (1 / 2) (fun x => g x - (x, 0)) (closedBall (0 : E) 1))
    (hfg : EqOn f g (sphere (0 : E) 1))
    (hdisj : ∀ x ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1, f x ≠ g y) :
    (∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0 : E) 1,
      diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z) ∨
    (∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0 : E) 1,
      diskSheetGraphHeight g hg z < diskSheetGraphHeight f hf z) := by
  let z₀ := diskSheetBaseHomeomorph f hf 0
  have hz₀ : z₀ ∈ diskSheetBaseHomeomorph f hf '' ball (0 : E) 1 :=
    ⟨0, mem_ball_self (by norm_num), rfl⟩
  rcases lt_or_gt_of_ne (diskSheetGraphHeight_ne_of_disjoint hf hg hfg hdisj hz₀) with hlt | hgt
  · exact Or.inl (diskSheetGraphHeight_lt_everywhere hf hg hfg hdisj hz₀ hlt)
  · right
    have hcommon := diskSheetBaseHomeomorph_image_ball_eq hf hg hfg
    rw [hcommon]
    apply diskSheetGraphHeight_lt_everywhere hg hf hfg.symm
      (fun x hx y hy => (hdisj y hy x hx).symm) _ hgt
    rwa [← hcommon]

/-- The ordering dichotomy for an actual injective glued sphere; disjoint
sheet images are derived rather than imposed as a further geometric premise. -/
theorem diskSheetGraphHeight_order_of_sphere_injective
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : E) 1))
    (hg : LipschitzOnWith (1 / 2) (fun x => g x - (x, 0)) (closedBall (0 : E) 1))
    (hfg : EqOn f g (sphere (0 : E) 1))
    (hinj : Function.Injective (MicroRecipe.gluedDiskSphereMap f g)) :
    (∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0 : E) 1,
      diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z) ∨
    (∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0 : E) 1,
      diskSheetGraphHeight g hg z < diskSheetGraphHeight f hf z) := by
  apply diskSheetGraphHeight_order_dichotomy hf hg hfg
  have hdisj := MicroRecipe.disjoint_openDiskImages_of_gluedDiskSphereMap_injective f g hinj
  intro x hx y hy he
  exact Set.disjoint_left.mp hdisj ⟨x, hx, he⟩ ⟨y, hy, rfl⟩

/-- Once an orientation has been selected, the ordered heights are weakly
ordered on all of space, because they coincide off the open base. -/
theorem diskSheetGraphHeight_le_everywhere
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : E) 1))
    (hg : LipschitzOnWith (1 / 2) (fun x => g x - (x, 0)) (closedBall (0 : E) 1))
    (hfg : EqOn f g (sphere (0 : E) 1))
    (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0 : E) 1,
      diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z) :
    ∀ z, diskSheetGraphHeight f hf z ≤ diskSheetGraphHeight g hg z := by
  intro z
  by_cases hz : z ∈ diskSheetBaseHomeomorph f hf '' ball (0 : E) 1
  · exact (horder z hz).le
  · exact (diskSheetGraphHeight_eq_outside hf hg hfg hz).le

/-- The common equator has exactly equal heights, with its boundary included. -/
theorem diskSheetGraphHeight_eq_on_baseSphere
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : E) 1))
    (hg : LipschitzOnWith (1 / 2) (fun x => g x - (x, 0)) (closedBall (0 : E) 1))
    (hfg : EqOn f g (sphere (0 : E) 1)) {x : E} (hx : ‖x‖ = 1) :
    diskSheetGraphHeight f hf (diskSheetBaseHomeomorph f hf x) =
      diskSheetGraphHeight g hg (diskSheetBaseHomeomorph f hf x) := by
  apply diskSheetGraphHeight_eq_outside hf hg hfg
  rintro ⟨y, hy, he⟩
  have hyx := (diskSheetBaseHomeomorph f hf).injective he
  subst y
  have := mem_ball_zero_iff.mp hy
  linarith

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.diskSheetGraphHeight_ne_of_disjoint,
      ``ExtendibilityPaper.Geometry.diskSheetGraphHeight_lt_everywhere,
      ``ExtendibilityPaper.Geometry.diskSheetGraphHeight_order_dichotomy,
      ``ExtendibilityPaper.Geometry.diskSheetGraphHeight_order_of_sphere_injective,
      ``ExtendibilityPaper.Geometry.diskSheetGraphHeight_le_everywhere,
      ``ExtendibilityPaper.Geometry.diskSheetGraphHeight_eq_on_baseSphere] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
