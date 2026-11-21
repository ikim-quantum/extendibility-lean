import ExtendibilityPaper.Geometry.TameGrowthMacroGeometry
import ExtendibilityPaper.Geometry.TameGrowthBranchRealization
import ExtendibilityPaper.Geometry.WorkingCollarCircuit

/-!
# Complete physical-ball admission in the attached working collar

The whole source branch, rather than just the gate support, is placed in
the completion. Its interior-band bound gives an open embedding across
the old seam. Physical evaluation and all three gate sets are preserved.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff ENNReal NNReal

namespace ExtendibilityPaper.Geometry.WorkingCollar

open TameGrowth MicroRecipe

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- The open inward signed band expressed in outward real coordinates. -/
def openOutwardCoordinates (a b : ℝ) :
    {p : N × Icc (-a) b // p.2.val < b} ≃ₜ {p : N × ℝ // p.2 ∈ Ioc (-b) a} where
  toFun p := ⟨(p.val.1,-p.val.2.val), by constructor <;> linarith [p.property, p.val.2.property.1]⟩
  invFun p := ⟨(p.val.1,⟨-p.val.2,by constructor <;> linarith [p.property.1,p.property.2]⟩),
    by linarith [p.property.1]⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl (Subtype.ext (neg_neg _))
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl (neg_neg _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Place a complete source branch, with no clipping, in the actual
attached source. -/
def completeSourceBranch (u : f.InnerNormalCollar normal R) (a b : ℝ)
    {V : Set (Ambient d)} (branch : V → N × ℝ)
    (hband : ∀ z, (branch z).2 ∈ Icc (-b) a) : V → Completion f.boundary a :=
  fun z => outwardPlacement u a b ((branch z).1,⟨(branch z).2,hband z⟩)

theorem completeSourceBranch_rightInverse (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R)
    {V : Set (Ambient d)} (branch : V → N × ℝ)
    (hband : ∀ z, (branch z).2 ∈ Icc (-b) a)
    (hright : ∀ z, f.sourceOffsetMap normal (branch z) = z.val) (z : V) :
    extendedMap f normal a (completeSourceBranch u a b branch hband z) = z.val := by
  rw [completeSourceBranch, extendedMap_outwardPlacement u a b hb hbR]
  exact hright z

theorem completeSourceBranch_isOpenEmbedding [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M] (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hbR : b < R)
    {V : Set (Ambient d)} (branch : V → N × ℝ)
    (hband : ∀ z, (branch z).2 ∈ Icc (-b) a)
    (hstrip : ∀ z, -b < (branch z).2)
    (hopen : IsOpenEmbedding branch) :
    IsOpenEmbedding (completeSourceBranch u a b branch hband) := by
  let S : Set (N × ℝ) := {p | p.2 ∈ Ioc (-b) a}
  have hS (z : V) : branch z ∈ S := ⟨hstrip z,(hband z).2⟩
  have he : IsOpenEmbedding (S.codRestrict branch hS) :=
    IsOpenEmbedding.of_isEmbedding_isOpenMap
      (hopen.isEmbedding.codRestrict S hS) (hopen.isOpenMap.codRestrict hS)
  have h := (openSignedChart_isOpenEmbedding u a b b ha hb le_rfl hbR).comp
    ((openOutwardCoordinates (N := N) a b).symm.isOpenEmbedding.comp he)
  exact h

/-- A source gate contained in a full branch stays inside the completed
branch after the literal restriction-and-placement transfer. -/
theorem transferGate_support_subset_completeBranch (u : f.InnerNormalCollar normal R)
    (a b : ℝ) {V : Set (Ambient d)} (branch : V → N × ℝ)
    (hband : ∀ z, (branch z).2 ∈ Icc (-b) a)
    {gate : Gate (N × ℝ)} (hsupport : gate.support ⊆ Set.range branch) :
    (transferGate u a b gate).support ⊆ Set.range (completeSourceBranch u a b branch hband) := by
  rintro p ⟨q,hq,rfl⟩
  obtain ⟨z,hz⟩ := hsupport hq
  refine ⟨z,?_⟩
  apply congrArg (outwardPlacement u a b)
  apply bandProjection_injective a b
  exact hz

/-- Restriction and placement preserve the full physical gate, not merely
its support, when that gate is contained in the working band. -/
theorem transferGate_physical_image_unclipped (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) (gate : Gate (N × ℝ))
    (hband : gate.support ⊆ sourceBand a b) :
    (transferGate u a b gate).image (extendedMap f normal a) =
      gate.image (f.sourceOffsetMap normal) := by
  have himage (S : Set (N × ℝ)) (hS : S ⊆ sourceBand a b) :
      extendedMap f normal a '' (outwardPlacement u a b '' (bandProjection a b ⁻¹' S)) =
        f.sourceOffsetMap normal '' S := by
    rw [Set.image_image]
    calc
      _ = f.sourceOffsetMap normal '' (bandProjection a b '' (bandProjection a b ⁻¹' S)) := by
        rw [Set.image_image]
        apply Set.image_congr
        intro z _
        exact extendedMap_outwardPlacement u a b hb hbR z
      _ = _ := by rw [bandProjection_image_preimage_of_subset a b hS]
  have hs := himage gate.support hband
  have hi := himage gate.input (gate.input_subset.trans hband)
  have ho := himage gate.output (gate.output_subset.trans hband)
  cases gate
  unfold transferGate Gate.image Gate.pullback
  congr 1

/-- Canonical microscopic data on a completion, including an actual open
embedded branch over the entire admissible reference ball. -/
def CompletedBallRealization (f : ImmersedRegion d M N) (normal : f.UnitNormal)
    (a micro r₁ : ℝ) (gate : Gate (Completion f.boundary a)) : Prop :=
  ∃ cfg ∈ standardScheduledConfigurations d micro r₁,
    gate.image (extendedMap f normal a) = cfg.toGate ∧
    Set.InjOn (extendedMap f normal a) gate.support ∧
    ∃ c ∈ cfg.support, cfg.support ⊆ ball c r₁ ∧
    ∃ branch : ball c r₁ → Completion f.boundary a,
      IsOpenEmbedding branch ∧
      (∀ z, extendedMap f normal a (branch z) = z.val) ∧
      gate.support ⊆ Set.range branch

/-- A complete source-ball realization survives transfer to any working
band wider than eight physical radii in both directions. -/
theorem transferGate_standardBallRealization [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M] (u : f.InnerNormalCollar normal R)
    (a b : ℝ) {r₁ micro : ℝ} (hr : 0 < r₁)
    (ha : 8*r₁ ≤ a) (hb : 8*r₁ ≤ b) (hbR : b < R)
    {gate : Gate (N × ℝ)} (hgate : f.StandardBallRealization normal micro r₁ gate) :
    CompletedBallRealization f normal a micro r₁ (transferGate u a b gate) := by
  obtain ⟨cfg,hcfg,himage,hinj,c,hcenter,hsupport,branch,hopen,hright,hcontain,hvertical⟩ := hgate
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 < b := by linarith
  have hband (z : ball c r₁) : (branch z).2 ∈ Icc (-b) a := by
    obtain ⟨hl,hu⟩ := abs_lt.mp (hvertical z)
    constructor <;> linarith
  have hstrip (z : ball c r₁) : -b < (branch z).2 := by
    linarith [(abs_lt.mp (hvertical z)).1]
  have hgateBand : gate.support ⊆ sourceBand a b := by
    rintro p hp
    obtain ⟨z,rfl⟩ := hcontain hp
    exact hband z
  have hphysical := (transferGate_physical_image_unclipped u a b hb0.le hbR gate hgateBand).trans himage
  exact ⟨cfg,hcfg,hphysical,transferGate_physical_injOn u a b hb0.le hbR gate hinj,
    c,hcenter,hsupport,completeSourceBranch u a b branch hband,
    completeSourceBranch_isOpenEmbedding u a b ha0 hb0 hbR branch hband hstrip hopen,
    completeSourceBranch_rightInverse u a b hb0.le hbR branch hband hright,
    transferGate_support_subset_completeBranch u a b branch hband hcontain⟩

/-- The complete branch recovers the gate's support, input, and output
as exact branch-restricted physical preimages. -/
theorem CompletedBallRealization.exists_exact_branch
    {a micro r₁ : ℝ} {gate : Gate (Completion f.boundary a)}
    (h : CompletedBallRealization f normal a micro r₁ gate) :
    ∃ cfg ∈ standardScheduledConfigurations d micro r₁,
    ∃ c ∈ cfg.support, cfg.support ⊆ ball c r₁ ∧
    ∃ branch : ball c r₁ → Completion f.boundary a,
      IsOpenEmbedding branch ∧
      (∀ z, extendedMap f normal a (branch z) = z.val) ∧
      gate.support = Set.range branch ∩ extendedMap f normal a ⁻¹' cfg.support ∧
      gate.input = Set.range branch ∩ extendedMap f normal a ⁻¹' cfg.input ∧
      gate.output = Set.range branch ∩ extendedMap f normal a ⁻¹' cfg.output := by
  obtain ⟨cfg,hcfg,himage,_,c,hcenter,hsupport,branch,hopen,hright,hcontain⟩ := h
  have hsets := Gate.sets_eq_branch_preimage (extendedMap f normal a) branch hright hcontain himage
  exact ⟨cfg,hcfg,c,hcenter,hsupport,branch,hopen,hright,hsets⟩

end ExtendibilityPaper.Geometry.WorkingCollar

namespace ExtendibilityPaper.Geometry.ImmersedRegion

open TameGrowth WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N] [CompactSpace N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- The completed buffered circuit at width eight, with every complete
reference ball admitted on its actual source branch. -/
theorem CurvatureBound.exists_admitted_completion_circuit_eight
    (hc : f.CurvatureBound normal R) (u : f.InnerNormalCollar normal R)
    {r₁ micro : ℝ} (hr : 0 < r₁) (hscale : 256*r₁ ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r₁/(294912*(packingBound d 32 : ℝ)^2)) :
    ∃ C : Circuit (Completion f.boundary (8*r₁)),
      C.length = 61440*(packingBound d 32)^2 ∧
      C.Transforms (cutRegion u (8*r₁) (8*r₁) (-2*r₁))
        (cutRegion u (8*r₁) (8*r₁) (3*r₁)) ∧
      ∀ L ∈ C, ∀ j,
        CompletedBallRealization f normal (8*r₁) micro r₁ (L.gate j) := by
  have hb : 0 ≤ 8*r₁ := by linarith
  have hbR : 8*r₁ < R := by linarith
  obtain ⟨C₀,hlen,hrun,hgate,_,_,_⟩ := hc.exists_standard_macro_circuit hr hscale hmicro hmicroMax
  refine ⟨transferCircuit u (8*r₁) (8*r₁) hb hbR C₀,?_,
    transferCircuit_transforms u (8*r₁) (8*r₁) hb hbR hrun,?_⟩
  · rw [transferCircuit_length,hlen]
  · intro L hL j
    obtain ⟨L₀,hL₀,rfl⟩ := transferCircuit_gate_provenance u (8*r₁) (8*r₁) hb hbR C₀ hL
    exact transferGate_standardBallRealization u (8*r₁) (8*r₁) hr le_rfl le_rfl hbR (hgate L₀ hL₀ j)

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.WorkingCollar.completeSourceBranch_isOpenEmbedding,
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferGate_physical_image_unclipped,
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferGate_standardBallRealization,
      ``ExtendibilityPaper.Geometry.WorkingCollar.CompletedBallRealization.exists_exact_branch,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_admitted_completion_circuit_eight] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
