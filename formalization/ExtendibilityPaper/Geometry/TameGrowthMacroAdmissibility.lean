import ExtendibilityPaper.Geometry.TameGrowthGateAdmissibility
import ExtendibilityPaper.Geometry.TameGrowthMacroBudgets
import ExtendibilityPaper.Geometry.TameGrowthScheduleProvenance

/-!
# Admissible physical balls for every fixed-radius macro gate

A recipe's support ball is centered on its own support. The inverse chart
therefore bounds that center's parameters using the actual sheet heights.
At the macro scales these bounds, enlarged by twice the physical radius,
remain inside the original normal-collar chart. The complete source gate
then lies in an actual open embedded right-inverse branch over that ball.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff ENNReal NNReal

namespace ExtendibilityPaper.Geometry.TameGrowth

/-- The fixed macro scales meet all hypotheses of the all-dimensional
recipe construction at any allowed signed starting height. -/
theorem macro_signed_recipe_budgets {m : ℕ} (hm : 1 ≤ m) {r₁ R micro start : ℝ}
    (hr : 0 < r₁) (hscale : 256*r₁ ≤ R) (hmicro : 0 ≤ micro)
    (hmicroMax : micro ≤ scheduleMicro m (macroNetScale r₁)) (hstart : |start| ≤ 3*r₁) :
    let a := macroNetScale r₁
    let growth := scheduleGrowth m a
    0 < a ∧ 0 < growth ∧ micro ≤ 6*a ∧ 2*a+2*micro ≤ R/32 ∧
      (growth+4*m*micro)*(8*(m : ℝ)/a) ≤ 1/48 ∧
      |start|+growth+4*m*micro+4*micro ≤ R/32 ∧
      growth+4*m*micro+micro ≤ 12*a := by
  dsimp only
  obtain ⟨hg,_,hmrecipe,_,hslope,hsmall,hsize,_⟩ :=
    macro_schedule_budgets hm hr (show 128*r₁ ≤ R by linarith) hmicro hmicroMax
  have ha := macroNetScale_pos hr
  refine ⟨ha,hg,by linarith,hsize,hslope,?_,?_⟩
  · have hsmall' : scheduleGrowth m (macroNetScale r₁)+4*m*micro+4*micro ≤ r₁/12/512 := hsmall
    linarith
  · linarith

end ExtendibilityPaper.Geometry.TameGrowth

namespace ExtendibilityPaper.Geometry.ImmersedRegion

open TameGrowth MicroRecipe

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- A support ball centered on the physical gate itself has a quantitatively
controlled inverse center and therefore an actual source branch. -/
theorem LocalBoundaryGraph.admissible_ball_of_support_center {y : N}
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {s micro height rho : ℝ} (hmicro : 0 ≤ micro)
    {lower upper : normalHyperplane (normal.map y) → ℝ}
    (hlower : ∀ v ∈ closedBall (f.projectedBoundary normal y y) s, |lower v| ≤ height)
    (hupper : ∀ v ∈ closedBall (f.projectedBoundary normal y y) s, |upper v| ≤ height)
    {c : Ambient d}
    (hcenter : c ∈ (physicalGraphGate (g.offsetCoordinateHomeomorph hc hR)
      (closedBall (f.projectedBoundary normal y y) s) lower upper micro).support)
    (hsupport : (physicalGraphGate (g.offsetCoordinateHomeomorph hc hR)
      (closedBall (f.projectedBoundary normal y y) s) lower upper micro).support ⊆ ball c rho)
    (hsize : s+2*micro+2*rho ≤ R/32) (hdepth : height+2*micro+2*rho ≤ R/32) :
    ∃ branch : ball c rho → N × ℝ,
      IsOpenEmbedding branch ∧
      (∀ z, f.sourceOffsetMap normal (branch z) = z) ∧
      (g.sourceGraphGate hc hR s lower upper micro).support ⊆ Set.range branch ∧
      ∀ z, |(branch z).2| < height+2*micro+2*rho := by
  let e := g.offsetCoordinateHomeomorph hc hR
  let q := e.symm c
  have hqmem : e q ∈ (physicalGraphGate e
      (closedBall (f.projectedBoundary normal y y) s) lower upper micro).support := by
    simpa only [q, e.apply_symm_apply] using hcenter
  have hrect := physicalGraphGate_support_preimage_subset e
    (g.offsetCoordinateHomeomorph_symm_lipschitz hc hR) hmicro hlower hupper hqmem
  have hq : dist q.1 (f.projectedBoundary normal y y) ≤ s+2*micro := hrect.1
  have ht : |q.2| ≤ height+2*micro := abs_le.mpr ⟨by linarith [hrect.2.1],hrect.2.2⟩
  have hsupp : (physicalGraphGate e (closedBall (f.projectedBoundary normal y y) s)
      lower upper micro).support ⊆ ball (e q) rho := by
    simpa only [q, e.apply_symm_apply] using hsupport
  have hbranch : ∃ branch : ball (e q) rho → N × ℝ,
      IsOpenEmbedding branch ∧
      (∀ z, f.sourceOffsetMap normal (branch z) = z) ∧
      (g.sourceGraphGate hc hR s lower upper micro).support ⊆ Set.range branch ∧
      ∀ z, |(branch z).2| < height+2*micro+2*rho := by
    refine ⟨g.sourceBallSection hc hR q rho,
      g.sourceBallSection_isOpenEmbedding hc hR hq hsize,
      g.sourceBallSection_rightInverse hc hR hq ht hsize hdepth,
      g.sourceGraphGate_support_subset_section hc hR s lower upper micro q rho hsupp,?_⟩
    intro z
    exact (g.inverse_ball_coordinate_bounds hc hR hq ht z.property).2
  have heq : e q = c := e.apply_symm_apply c
  rw [heq] at hbranch
  exact hbranch

variable [T3Space N]
variable {I : Type*} [Fintype I] {m : ℕ}

omit [T3Space N] in
/-- The macro arithmetic upgrades a centered physical support-ball witness
to an actual branch containing the complete scheduled source gate. -/
theorem macro_shiftedGate_admissible_ball_of_support_ball
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) (hm : 1 ≤ m) {r₁ micro start : ℝ}
    (hr : 0 < r₁) (hscale : 256*r₁ ≤ R) (hmicro : 0 ≤ micro)
    (hmicroMax : micro ≤ scheduleMicro m (macroNetScale r₁)) (hstart : |start| ≤ 3*r₁)
    (htotal : ∀ x, macroNetScale r₁ ≤
      weightTotal (coordinateTentFamily center graph (2*macroNetScale r₁)) x)
    (i : I) (c : Ambient d)
    (hcenter : c ∈ ((shiftedCoordinateSourceGate hc hR center graph color (macroNetScale r₁)
      (scheduleGrowth m (macroNetScale r₁)) micro start i).image (f.sourceOffsetMap normal)).support)
    (hsupport : ((shiftedCoordinateSourceGate hc hR center graph color (macroNetScale r₁)
      (scheduleGrowth m (macroNetScale r₁)) micro start i).image (f.sourceOffsetMap normal)).support ⊆
        ball c r₁) :
    ∃ branch : ball c r₁ → N × ℝ,
      IsOpenEmbedding branch ∧
      (∀ z, f.sourceOffsetMap normal (branch z) = z) ∧
      (shiftedCoordinateSourceGate hc hR center graph color (macroNetScale r₁)
        (scheduleGrowth m (macroNetScale r₁)) micro start i).support ⊆ Set.range branch ∧
      ∀ z, |(branch z).2| < 6*r₁ := by
  let a := macroNetScale r₁
  let growth := scheduleGrowth m a
  let q := coordinateTentFamily center graph (2*a)
  let lower := (fun x => start + lowerSurface m growth micro (normalizedLayerWeight q color) (color i).val x) ∘
    (graph i).map
  let upper := (fun x => start + upperSurface m growth micro (normalizedLayerWeight q color) (color i).val x) ∘
    (graph i).map
  let height := |start| + growth + 4*m*micro + 2*micro
  have hscale' : 128*r₁ ≤ R := by linarith
  have ha : 0 < a := macroNetScale_pos hr
  obtain ⟨hg,hma,_,_,_,hsmall,hsize,_⟩ := macro_schedule_budgets hm hr hscale' hmicro hmicroMax
  have hdisk : 2*a < R/8 := by
    change 2*(r₁/12) < R/8
    linarith
  have hq : ∀ j x, 0 ≤ q j x := coordinateFamily_nonneg center graph hdisk
  have hheights (x : N) :
      |start + lowerSurface m growth micro (normalizedLayerWeight q color) (color i).val x| ≤ height ∧
      |start + upperSurface m growth micro (normalizedLayerWeight q color) (color i).val x| ≤ height := by
    have h := normalized_surfaces_abs_le q hq color (color i).isLt.le hg.le hmicro x
      (ha.trans_le (htotal x))
    constructor
    · exact (abs_add_le _ _).trans (by dsimp only [height]; linarith [h.1])
    · exact (abs_add_le _ _).trans (by dsimp only [height]; linarith [h.2])
  have hlower : ∀ v ∈ closedBall (f.projectedBoundary normal (center i) (center i)) (2*a),
      |lower v| ≤ height := fun v _ => (hheights ((graph i).map v)).1
  have hupper : ∀ v ∈ closedBall (f.projectedBoundary normal (center i) (center i)) (2*a),
      |upper v| ≤ height := fun v _ => (hheights ((graph i).map v)).2
  have hsmall' : growth+4*m*micro+4*micro ≤ r₁/12/512 := hsmall
  have hdeep : height+2*micro+2*r₁ ≤ R/32 := by dsimp only [height]; linarith
  have hwide : 2*a+2*micro+2*r₁ ≤ R/32 := by
    change micro < r₁/12 at hma
    change 2*(r₁/12)+2*micro+2*r₁ ≤ R/32
    linarith
  have hphysical := (graph i).sourceGraphGate_physical_image hc hR hmicro hsize
    (show height+2*micro ≤ R/32 by linarith) hlower hupper
  change c ∈ (((graph i).sourceGraphGate hc hR (2*a) lower upper micro).image
    (f.sourceOffsetMap normal)).support at hcenter
  change (((graph i).sourceGraphGate hc hR (2*a) lower upper micro).image
    (f.sourceOffsetMap normal)).support ⊆ ball c r₁ at hsupport
  rw [hphysical] at hcenter hsupport
  obtain ⟨branch,hopen,hright,hsupp,hvertical⟩ :=
    (graph i).admissible_ball_of_support_center hc hR hmicro hlower hupper
    hcenter hsupport hwide hdeep
  refine ⟨branch,hopen,hright,hsupp,?_⟩
  intro z
  apply (hvertical z).trans_le
  dsimp only [height]
  linarith

/-- Every actual macro-schedule gate has canonical microscopic provenance
and a full admissible radius-`r₁` ball branch. This includes ambient dimension
one, and the whole branch remains in the signed strip `|t| < 6*r₁`. -/
theorem macro_shiftedGate_canonical_admissibility
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) (hm : 1 ≤ m) {r₁ micro start : ℝ}
    (hr : 0 < r₁) (hscale : 256*r₁ ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ scheduleMicro m (macroNetScale r₁)) (hstart : |start| ≤ 3*r₁)
    (htotal : ∀ x, macroNetScale r₁ ≤
      weightTotal (coordinateTentFamily center graph (2*macroNetScale r₁)) x)
    (hoverlap : ∀ x, (activeWeights (coordinateTentFamily center graph (2*macroNetScale r₁)) x).card ≤ m)
    (hsep : ∀ i j, i ≠ j → color i = color j →
      16*macroNetScale r₁ ≤ @dist N (f.boundaryMetric R hR).toDist (center i) (center j))
    (i : I) :
    let gate := shiftedCoordinateSourceGate hc hR center graph color (macroNetScale r₁)
      (scheduleGrowth m (macroNetScale r₁)) micro start i
    ∃ cfg ∈ standardScheduledConfigurations d micro r₁,
      gate.image (f.sourceOffsetMap normal) = cfg.toGate ∧
      Set.InjOn (f.sourceOffsetMap normal) gate.support ∧
      ∃ c ∈ cfg.support, cfg.support ⊆ ball c r₁ ∧
      ∃ branch : ball c r₁ → N × ℝ,
        IsOpenEmbedding branch ∧
        (∀ z, f.sourceOffsetMap normal (branch z) = z) ∧
        gate.support ⊆ Set.range branch ∧
        ∀ z, |(branch z).2| < 6*r₁ := by
  dsimp only
  obtain ⟨ha,hg,hmicros,hsize,hslope,hdepth,hgap⟩ :=
    macro_signed_recipe_budgets hm hr hscale hmicro.le hmicroMax hstart
  obtain ⟨cfg,hcfg,hphysical,hinj,_,c,hcenter,hsupport⟩ :=
    shiftedCoordinateSourceGate_has_canonical_configuration hc hR center graph color
      ha hg.le hmicro hmicros hsize hslope hdepth htotal hoverlap hsep hgap i
  have hradius : 12*macroNetScale r₁ = r₁ := by unfold macroNetScale; ring
  rw [hradius] at hcfg hsupport
  have hcenter' : c ∈ ((shiftedCoordinateSourceGate hc hR center graph color (macroNetScale r₁)
      (scheduleGrowth m (macroNetScale r₁)) micro start i).image (f.sourceOffsetMap normal)).support := by
    rw [hphysical]
    exact hcenter
  have hsupport' : ((shiftedCoordinateSourceGate hc hR center graph color (macroNetScale r₁)
      (scheduleGrowth m (macroNetScale r₁)) micro start i).image (f.sourceOffsetMap normal)).support ⊆
        ball c r₁ := by
    rw [hphysical]
    exact hsupport
  obtain ⟨branch,hopen,hright,hcontain,hvertical⟩ :=
    macro_shiftedGate_admissible_ball_of_support_ball hc hR center graph color hm hr hscale
      hmicro.le hmicroMax hstart htotal i c hcenter' hsupport'
  exact ⟨cfg,hcfg,hphysical,hinj,c,hcenter,hsupport,branch,hopen,hright,hcontain,hvertical⟩

/-- The ball-branch conclusion on its own, for direct use in circuit
admissibility: every point of the scheduled gate is in the branch. -/
theorem macro_shiftedGate_admissible_ball
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) (hm : 1 ≤ m) {r₁ micro start : ℝ}
    (hr : 0 < r₁) (hscale : 256*r₁ ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ scheduleMicro m (macroNetScale r₁)) (hstart : |start| ≤ 3*r₁)
    (htotal : ∀ x, macroNetScale r₁ ≤
      weightTotal (coordinateTentFamily center graph (2*macroNetScale r₁)) x)
    (hoverlap : ∀ x, (activeWeights (coordinateTentFamily center graph (2*macroNetScale r₁)) x).card ≤ m)
    (hsep : ∀ i j, i ≠ j → color i = color j →
      16*macroNetScale r₁ ≤ @dist N (f.boundaryMetric R hR).toDist (center i) (center j))
    (i : I) :
    ∃ (c : Ambient d) (branch : ball c r₁ → N × ℝ),
      IsOpenEmbedding branch ∧
      (∀ z, f.sourceOffsetMap normal (branch z) = z) ∧
      (shiftedCoordinateSourceGate hc hR center graph color (macroNetScale r₁)
        (scheduleGrowth m (macroNetScale r₁)) micro start i).support ⊆ Set.range branch ∧
      ∀ z, |(branch z).2| < 6*r₁ := by
  obtain ⟨_,_,_,_,c,_,_,branch,hopen,hright,hcontain,hvertical⟩ :=
    macro_shiftedGate_canonical_admissibility hc hR center graph color hm hr hscale hmicro
      hmicroMax hstart htotal hoverlap hsep i
  exact ⟨c,branch,hopen,hright,hcontain,hvertical⟩

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameGrowth.macro_signed_recipe_budgets,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.admissible_ball_of_support_center,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.macro_shiftedGate_admissible_ball_of_support_ball,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.macro_shiftedGate_canonical_admissibility,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.macro_shiftedGate_admissible_ball] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
