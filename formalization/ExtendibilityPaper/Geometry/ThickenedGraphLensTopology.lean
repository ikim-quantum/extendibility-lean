import ExtendibilityPaper.Geometry.SmoothGraphLensData
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Convex.GaugeRescale

/-! Exact product coordinates on a graph lens with positive vertical gap.
The specialization is the manuscript's literal thickened smoothed body K₀,
before rounding. No smooth boundary or reach conclusion is asserted. -/

noncomputable section
open Set Metric Topology
open scoped NNReal

namespace ExtendibilityPaper.Geometry

section VerticalIntervals
variable {X : Type*} [TopologicalSpace X]

/-- The literal closed vertical intervals over a specified base set. -/
def verticalIntervalRegion (S : Set X) (lower upper : X → ℝ) : Set (X × ℝ) :=
  {p | p.1 ∈ S ∧ lower p.1 ≤ p.2 ∧ p.2 ≤ upper p.1}

/-- Positive continuously varying intervals are parametrized by their
actual affine height coordinate, including both endpoint faces. -/
def verticalIntervalHomeomorph (S : Set X) (lower upper : X → ℝ)
    (hl : Continuous lower) (hu : Continuous upper)
    (hgap : ∀ x ∈ S, lower x < upper x) :
    (S × Icc (0 : ℝ) 1) ≃ₜ verticalIntervalRegion S lower upper where
  toFun p := ⟨(p.1.val, lower p.1.val + p.2.val * (upper p.1.val - lower p.1.val)),
    p.1.property, by
      have hg := hgap p.1.val p.1.property
      have ht := p.2.property
      constructor <;> dsimp only <;> nlinarith [ht.1, ht.2]⟩
  invFun p := (⟨p.val.1, p.property.1⟩,
    ⟨(p.val.2 - lower p.val.1) / (upper p.val.1 - lower p.val.1), by
      have hg := sub_pos.mpr (hgap p.val.1 p.property.1)
      exact ⟨div_nonneg (sub_nonneg.mpr p.property.2.1) hg.le,
        (div_le_one hg).mpr (by linarith [p.property.2.2])⟩⟩)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    change (lower p.1.val + p.2.val * (upper p.1.val - lower p.1.val) - lower p.1.val) /
      (upper p.1.val - lower p.1.val) = p.2.val
    have hg := (sub_pos.mpr (hgap p.1.val p.1.property)).ne'
    field_simp
    ring
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    change lower p.val.1 + (p.val.2 - lower p.val.1) /
      (upper p.val.1 - lower p.val.1) * (upper p.val.1 - lower p.val.1) = p.val.2
    rw [div_mul_cancel₀ _ (sub_pos.mpr (hgap p.val.1 p.property.1)).ne']
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have hx : Continuous (fun p : verticalIntervalRegion S lower upper => p.val.1) :=
      continuous_fst.comp continuous_subtype_val
    have hy : Continuous (fun p : verticalIntervalRegion S lower upper => p.val.2) :=
      continuous_snd.comp continuous_subtype_val
    exact (hx.subtype_mk _).prodMk
      (((hy.sub (hl.comp hx)).div ((hu.comp hx).sub (hl.comp hx))
        (fun p => (sub_pos.mpr (hgap p.val.1 p.property.1)).ne')).subtype_mk _)

@[simp] theorem verticalIntervalHomeomorph_apply (S : Set X) (lower upper : X → ℝ)
    (hl : Continuous lower) (hu : Continuous upper)
    (hgap : ∀ x ∈ S, lower x < upper x) (p : S × Icc (0 : ℝ) 1) :
    (verticalIntervalHomeomorph S lower upper hl hu hgap p).val =
      (p.1.val, (1 - p.2.val) * lower p.1.val + p.2.val * upper p.1.val) := by
  change (p.1.val, lower p.1.val + p.2.val * (upper p.1.val - lower p.1.val)) = _
  refine Prod.ext ?_ ?_
  · rfl
  ring

variable {Y : Type*} [TopologicalSpace Y]

/-- The same interval coordinates, preceded by an arbitrary actual
homeomorphism of the base. -/
def verticalIntervalHomeomorphOver (e : X ≃ₜ Y) (S : Set X) (lower upper : Y → ℝ)
    (hl : Continuous lower) (hu : Continuous upper)
    (hgap : ∀ x ∈ e '' S, lower x < upper x) :
    (S × Icc (0 : ℝ) 1) ≃ₜ verticalIntervalRegion (e '' S) lower upper :=
  ((e.isEmbedding.homeomorphImage S).prodCongr (Homeomorph.refl _)).trans
    (verticalIntervalHomeomorph (e '' S) lower upper hl hu hgap)

@[simp] theorem verticalIntervalHomeomorphOver_apply (e : X ≃ₜ Y) (S : Set X)
    (lower upper : Y → ℝ) (hl : Continuous lower) (hu : Continuous upper)
    (hgap : ∀ x ∈ e '' S, lower x < upper x) (p : S × Icc (0 : ℝ) 1) :
    (verticalIntervalHomeomorphOver e S lower upper hl hu hgap p).val =
      (e p.1.val, (1 - p.2.val) * lower (e p.1.val) + p.2.val * upper (e p.1.val)) := by
  exact verticalIntervalHomeomorph_apply (e '' S) lower upper hl hu hgap _

theorem isCompact_verticalIntervalRegion (S : Set X) (hS : IsCompact S)
    (lower upper : X → ℝ) (hl : Continuous lower) (hu : Continuous upper)
    (hgap : ∀ x ∈ S, lower x < upper x) :
    IsCompact (verticalIntervalRegion S lower upper) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace (verticalIntervalRegion S lower upper) :=
    (verticalIntervalHomeomorph S lower upper hl hu hgap).compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

end VerticalIntervals

section CylinderBall
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A closed cylinder is homeomorphic to the Euclidean closed unit ball
in any chosen linearly equivalent ambient space. This is purely topological:
the proved radial gauge map does not smooth the cylinder's corners. -/
def closedCylinderBallHomeomorph (e : (E × ℝ) ≃L[ℝ] F) :
    (closedBall (0 : E) 1 × Icc (0 : ℝ) 1) ≃ₜ closedBall (0 : F) 1 := by
  let S : Set (E × ℝ) := closedBall (0 : E) 1 ×ˢ Icc (0 : ℝ) 1
  have hScompact : IsCompact S := (isCompact_closedBall (0 : E) 1).prod isCompact_Icc
  have hSconvex : Convex ℝ S := (convex_closedBall (0 : E) 1).prod (convex_Icc 0 1)
  have hSne : (interior S).Nonempty := by
    refine ⟨(0, 1 / 2), mem_interior.mpr
      ⟨ball (0 : E) 1 ×ˢ Ioo (0 : ℝ) 1, ?_, isOpen_ball.prod isOpen_Ioo, ?_⟩⟩
    · exact Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self
    · constructor <;> norm_num
  have hc : IsCompact (e '' S) := hScompact.image e.continuous
  have hconvex : Convex ℝ (e '' S) := hSconvex.linear_image e.toLinearMap
  have hne : (interior (e '' S)).Nonempty := by
    change (interior (e.toHomeomorph '' S)).Nonempty
    rw [← e.toHomeomorph.image_interior]
    exact hSne.image e
  have hex :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconvex hne hc.isBounded
  let h := hex.choose
  have himage : h '' (e '' S) = closedBall (0 : F) 1 :=
    (congrArg (fun T : Set F => h '' T) hc.isClosed.closure_eq.symm).trans
      hex.choose_spec.2.1
  exact (Homeomorph.Set.prod (closedBall (0 : E) 1) (Icc (0 : ℝ) 1)).symm.trans
    ((e.toHomeomorph.isEmbedding.homeomorphImage S).trans
      ((h.isEmbedding.homeomorphImage (e '' S)).trans (Homeomorph.setCongr himage)))

/-- In particular the d-dimensional disk times an interval is a genuine
closed (d+1)-ball, also for d=0. -/
def euclideanClosedCylinderBallHomeomorph (d : ℕ) :
    (closedBall (0 : Ambient d) 1 × Icc (0 : ℝ) 1) ≃ₜ
      closedBall (0 : Ambient (d + 1)) 1 :=
  closedCylinderBallHomeomorph
    (LinearEquiv.ofFinrankEq (R := ℝ) (Ambient d × ℝ) (Ambient (d + 1))
      (by simp [Ambient, Module.finrank_prod])).toContinuousLinearEquiv

end CylinderBall

section SmoothedLens
variable {d : ℕ} {ρ b : ℝ} (hρ : 0 < ρ) (hb : 0 < b)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : Ambient d) 1))
variable (hg : LipschitzOnWith (1 / 2) (fun x => g x - (x, 0)) (closedBall (0 : Ambient d) 1))
variable (hfg : EqOn f g (sphere (0 : Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0 : Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)

/-- The actual base diffeomorphism and affine vertical coordinate give an
explicit homeomorphism onto the entire closed smoothed lens with corners. -/
def thickenedSmoothedGraphHomeomorph :
    (closedBall (0 : Ambient d) 1 × Icc (0 : ℝ) 1) ≃ₜ
      thickenedSmoothedGraph ρ b f g hf hg :=
  verticalIntervalHomeomorphOver
    (smoothNearIdentityAtScaleDiffeomorph d ρ (diskSheetBase f) hρ
      (diskSheetBase_lipschitz_deviation hf)).toHomeomorph
    (closedBall (0 : Ambient d) 1)
    (fun z => smoothedSheetHeight d ρ f hf z - b)
    (fun z => smoothedSheetHeight d ρ g hg z + b)
    ((smoothedSheetHeight_spec d hρ f hf).1.continuous.sub continuous_const)
    ((smoothedSheetHeight_spec d hρ g hg).1.continuous.add continuous_const)
    (fun z _ => by
      have ht := thickenedSmoothedGraph_vertical_gap ρ b hf hg hfg horder z
      linarith)

@[simp] theorem thickenedSmoothedGraphHomeomorph_apply
    (p : closedBall (0 : Ambient d) 1 × Icc (0 : ℝ) 1) :
    (thickenedSmoothedGraphHomeomorph hρ hb f g hf hg hfg horder p).val =
      (smoothedSheetBase d ρ f p.1.val,
        (1 - p.2.val) * (smoothedSheetHeight d ρ f hf (smoothedSheetBase d ρ f p.1.val) - b) +
        p.2.val * (smoothedSheetHeight d ρ g hg (smoothedSheetBase d ρ f p.1.val) + b)) :=
  verticalIntervalHomeomorphOver_apply _ _ _ _ _ _ _ p

include hρ hb hfg horder in
theorem isCompact_thickenedSmoothedGraph : IsCompact (thickenedSmoothedGraph ρ b f g hf hg) := by
  let : CompactSpace (thickenedSmoothedGraph ρ b f g hf hg) :=
    (thickenedSmoothedGraphHomeomorph hρ hb f g hf hg hfg horder).compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

/-- The unrounded thickened smoothed region has the topology of a literal
Euclidean closed ball. This asserts no smoothness at its two corner edges. -/
def thickenedSmoothedGraphClosedBallHomeomorph :
    closedBall (0 : Ambient (d + 1)) 1 ≃ₜ thickenedSmoothedGraph ρ b f g hf hg :=
  (euclideanClosedCylinderBallHomeomorph d).symm.trans
    (thickenedSmoothedGraphHomeomorph hρ hb f g hf hg hfg horder)

end SmoothedLens
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.verticalIntervalHomeomorph,
      ``ExtendibilityPaper.Geometry.verticalIntervalHomeomorphOver,
      ``ExtendibilityPaper.Geometry.isCompact_verticalIntervalRegion,
      ``ExtendibilityPaper.Geometry.closedCylinderBallHomeomorph,
      ``ExtendibilityPaper.Geometry.euclideanClosedCylinderBallHomeomorph,
      ``ExtendibilityPaper.Geometry.thickenedSmoothedGraphHomeomorph,
      ``ExtendibilityPaper.Geometry.thickenedSmoothedGraphHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.isCompact_thickenedSmoothedGraph,
      ``ExtendibilityPaper.Geometry.thickenedSmoothedGraphClosedBallHomeomorph] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
