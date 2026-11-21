import ExtendibilityPaper.Geometry.TameGrowthMacroAdmissibility
import ExtendibilityPaper.Geometry.TameGrowthSourceGateStrip

/-!
# Tight signed-height bounds for complete admissible balls

The actual collar displacement has Lipschitz constant `11/24`, giving the
sharper global inverse constant `24/13`. This leaves positive room below
height `2*r₁` for every complete physical reference-ball branch of a macro
gate whose starting height is nonpositive.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff ENNReal NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion

open TameGrowth MicroRecipe

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

namespace LocalBoundaryGraph

variable {y : N}

/-- The proved `11/24` displacement gives inverse constant exactly `24/13`. -/
theorem offsetAmbientHomeomorph_symm_lipschitz_tight
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) :
    LipschitzWith (24/13 : ℝ≥0) (g.offsetAmbientHomeomorph hc hR).symm := by
  apply (globalNormalChartHomeomorph_symm_lipschitz (normal.map y) (normal.norm_one y)
    (f.projectedBoundary normal y y) (by positivity) (by positivity) g.offsetMap
    (by norm_num : (11/24 : ℝ≥0) < 1)
    (by simpa only [neg_div] using g.offset_displacement_lipschitzOnWith hc hR)).weaken
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_inv, NNReal.coe_sub (show (11/24 : ℝ≥0) ≤ 1 from le_of_lt (by norm_num))]
  norm_num

/-- The same tight inverse estimate holds for horizontal/vertical coordinates. -/
theorem offsetCoordinateHomeomorph_symm_lipschitz_tight
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) :
    LipschitzWith (24/13 : ℝ≥0) (g.offsetCoordinateHomeomorph hc hR).symm := by
  apply LipschitzWith.of_dist_le_mul
  intro x z
  exact (normalFrame_symm_dist_le (normal.map y) (normal.norm_one y) _ _).trans
    ((g.offsetAmbientHomeomorph_symm_lipschitz_tight hc hR).dist_le_mul x z)

/-- Vertical displacement from the chosen signed starting height throughout
the physical ball, using the tight inverse rather than the coarse constant two. -/
theorem inverse_ball_vertical_tight
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {q : normalHyperplane (normal.map y) × ℝ} {rho depth start : ℝ}
    (ht : |q.2-start| ≤ depth) {z : Ambient d}
    (hz : z ∈ ball (g.offsetCoordinateHomeomorph hc hR q) rho) :
    |((g.offsetCoordinateHomeomorph hc hR).symm z).2-start| < depth+(24/13:ℝ)*rho := by
  let e := g.offsetCoordinateHomeomorph hc hR
  have hd : dist (e.symm z) q < (24/13:ℝ)*rho := by
    have h := (g.offsetCoordinateHomeomorph_symm_lipschitz_tight hc hR).dist_le_mul z (e q)
    change dist (e.symm z) (e.symm (e q)) ≤ ((24/13:ℝ≥0):ℝ)*dist z (e q) at h
    rw [e.symm_apply_apply] at h
    norm_num only [NNReal.coe_div, NNReal.coe_ofNat] at h
    exact h.trans_lt (mul_lt_mul_of_pos_left hz (by norm_num))
  rw [Prod.dist_eq, max_lt_iff] at hd
  have hvertical : |(e.symm z).2-q.2| < (24/13:ℝ)*rho := hd.2
  have htriangle : |(e.symm z).2-start| ≤ |(e.symm z).2-q.2|+|q.2-start| := by
    calc
      _ = |((e.symm z).2-q.2)+(q.2-start)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  change |(e.symm z).2-start| < _
  linarith

/-- A physical support ball has a complete actual branch with a tight
signed-height bound. The box margins guarantee the original offset formula
throughout that branch. -/
theorem admissible_ball_of_support_center_tight
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {s micro depth rho start : ℝ} (hmicro : 0 ≤ micro)
    {lower upper : normalHyperplane (normal.map y) → ℝ}
    (hlower : ∀ v ∈ closedBall (f.projectedBoundary normal y y) s, |lower v-start| ≤ depth)
    (hupper : ∀ v ∈ closedBall (f.projectedBoundary normal y y) s, |upper v-start| ≤ depth)
    {c : Ambient d}
    (hcenter : c ∈ (physicalGraphGate (g.offsetCoordinateHomeomorph hc hR)
      (closedBall (f.projectedBoundary normal y y) s) lower upper micro).support)
    (hsupport : (physicalGraphGate (g.offsetCoordinateHomeomorph hc hR)
      (closedBall (f.projectedBoundary normal y y) s) lower upper micro).support ⊆ ball c rho)
    (hsize : s+2*micro+2*rho ≤ R/32) (hdepth : |start|+depth+2*micro+2*rho ≤ R/32) :
    ∃ branch : ball c rho → N × ℝ,
      IsOpenEmbedding branch ∧
      (∀ z, f.sourceOffsetMap normal (branch z) = z) ∧
      (g.sourceGraphGate hc hR s lower upper micro).support ⊆ Set.range branch ∧
      ∀ z, |(branch z).2-start| < depth+2*micro+(24/13:ℝ)*rho := by
  let e := g.offsetCoordinateHomeomorph hc hR
  let q := e.symm c
  have hqmem : e q ∈ (physicalGraphGate e
      (closedBall (f.projectedBoundary normal y y) s) lower upper micro).support := by
    simpa only [q, e.apply_symm_apply] using hcenter
  have habs (w : normalHyperplane (normal.map y) → ℝ)
      (hw : ∀ v ∈ closedBall (f.projectedBoundary normal y y) s, |w v-start| ≤ depth) :
      ∀ v ∈ closedBall (f.projectedBoundary normal y y) s, |w v| ≤ |start|+depth := by
    intro v hv
    have h := abs_add_le (w v-start) start
    rw [sub_add_cancel] at h
    linarith [hw v hv]
  have hrect := physicalGraphGate_support_preimage_subset e
    (g.offsetCoordinateHomeomorph_symm_lipschitz hc hR) hmicro (habs lower hlower) (habs upper hupper) hqmem
  have hq : dist q.1 (f.projectedBoundary normal y y) ≤ s+2*micro := hrect.1
  have ht : |q.2| ≤ |start|+depth+2*micro := abs_le.mpr ⟨by linarith [hrect.2.1], hrect.2.2⟩
  have hrelative : |q.2-start| ≤ depth+2*micro :=
    physicalGraphGate_support_height e (g.offsetCoordinateHomeomorph_symm_lipschitz hc hR)
      hmicro hlower hupper hqmem
  have hsupp : (physicalGraphGate e (closedBall (f.projectedBoundary normal y y) s)
      lower upper micro).support ⊆ ball (e q) rho := by
    simpa only [q, e.apply_symm_apply] using hsupport
  have hbranch : ∃ branch : ball (e q) rho → N × ℝ,
      IsOpenEmbedding branch ∧
      (∀ z, f.sourceOffsetMap normal (branch z) = z) ∧
      (g.sourceGraphGate hc hR s lower upper micro).support ⊆ Set.range branch ∧
      ∀ z, |(branch z).2-start| < depth+2*micro+(24/13:ℝ)*rho := by
    refine ⟨g.sourceBallSection hc hR q rho,
      g.sourceBallSection_isOpenEmbedding hc hR hq hsize,
      g.sourceBallSection_rightInverse hc hR hq ht hsize hdepth,
      g.sourceGraphGate_support_subset_section hc hR s lower upper micro q rho hsupp,?_⟩
    intro z
    exact g.inverse_ball_vertical_tight hc hR hrelative z.property
  have heq : e q = c := e.apply_symm_apply c
  rwa [heq] at hbranch

end LocalBoundaryGraph

variable {I : Type*} [Fintype I] {m : ℕ}

/-- A nonpositive macro starting height admits the whole physical reference
ball strictly below `2*r₁`, while preserving the complete original source gate. -/
theorem macro_shiftedGate_tight_admissible_ball_of_support_ball
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) (hm : 1 ≤ m) {r₁ micro start : ℝ}
    (hr : 0 < r₁) (hscale : 512*r₁ ≤ R) (hmicro : 0 ≤ micro)
    (hmicroMax : micro ≤ scheduleMicro m (macroNetScale r₁))
    (hstart : |start| ≤ 6*r₁) (hstartUpper : start ≤ 0)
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
      ∀ z, (branch z).2 ∈ Ioo (-8*r₁) (2*r₁) := by
  let a := macroNetScale r₁
  let growth := scheduleGrowth m a
  let q := coordinateTentFamily center graph (2*a)
  let lower := (fun x => start + lowerSurface m growth micro (normalizedLayerWeight q color) (color i).val x) ∘
    (graph i).map
  let upper := (fun x => start + upperSurface m growth micro (normalizedLayerWeight q color) (color i).val x) ∘
    (graph i).map
  let depth := growth+4*m*micro+2*micro
  have hscale' : 128*r₁ ≤ R := by linarith
  have ha : 0 < a := macroNetScale_pos hr
  obtain ⟨hg,hma,_,_,_,hsmall,hsize,_⟩ := macro_schedule_budgets hm hr hscale' hmicro hmicroMax
  have hdisk : 2*a < R/8 := by
    change 2*(r₁/12) < R/8
    linarith
  have hq : ∀ j x, 0 ≤ q j x := coordinateFamily_nonneg center graph hdisk
  have hheights (v : normalHyperplane (normal.map (center i))) :
      |lower v-start| ≤ depth ∧ |upper v-start| ≤ depth := by
    have h := normalized_surfaces_abs_le q hq color (color i).isLt.le hg.le hmicro
      ((graph i).map v) (ha.trans_le (htotal _))
    simpa only [lower, upper, Function.comp_apply, add_sub_cancel_left] using h
  have habs (v : normalHyperplane (normal.map (center i))) :
      |lower v| ≤ |start|+depth ∧ |upper v| ≤ |start|+depth := by
    have hl := abs_add_le (lower v-start) start
    have hu := abs_add_le (upper v-start) start
    rw [sub_add_cancel] at hl hu
    constructor <;> linarith [(hheights v).1, (hheights v).2]
  have hsmall' : growth+4*m*micro+4*micro ≤ r₁/12/512 := hsmall
  have hdeep : |start|+depth+2*micro+2*r₁ ≤ R/32 := by dsimp only [depth]; linarith
  have hwide : 2*a+2*micro+2*r₁ ≤ R/32 := by
    change micro < r₁/12 at hma
    change 2*(r₁/12)+2*micro+2*r₁ ≤ R/32
    linarith
  have hphysical := (graph i).sourceGraphGate_physical_image hc hR hmicro hsize
    (show (|start|+depth)+2*micro ≤ R/32 by linarith)
    (fun v _ => (habs v).1) (fun v _ => (habs v).2)
  change c ∈ (((graph i).sourceGraphGate hc hR (2*a) lower upper micro).image
    (f.sourceOffsetMap normal)).support at hcenter
  change (((graph i).sourceGraphGate hc hR (2*a) lower upper micro).image
    (f.sourceOffsetMap normal)).support ⊆ ball c r₁ at hsupport
  rw [hphysical] at hcenter hsupport
  obtain ⟨branch,hopen,hright,hsupp,hvertical⟩ :=
    (graph i).admissible_ball_of_support_center_tight hc hR hmicro
      (fun v _ => (hheights v).1) (fun v _ => (hheights v).2) hcenter hsupport hwide hdeep
  refine ⟨branch,hopen,hright,hsupp,?_⟩
  intro z
  have hbound : depth+2*micro+(24/13:ℝ)*r₁ ≤ 2*r₁ := by dsimp only [depth]; linarith
  have h := abs_lt.mp ((hvertical z).trans_le hbound)
  exact ⟨by linarith [(abs_le.mp hstart).1], by linarith [h.2]⟩

variable [T3Space N]

/-- Every macro gate starting between `-6*r₁` and zero has canonical
standard provenance and an entire admissible physical ball strictly below
height `2*r₁`. This includes the point-horizontal case. -/
theorem macro_shiftedGate_tight_canonical_admissibility
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) (hm : 1 ≤ m) {r₁ micro start : ℝ}
    (hr : 0 < r₁) (hscale : 512*r₁ ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ scheduleMicro m (macroNetScale r₁))
    (hstart : |start| ≤ 6*r₁) (hstartUpper : start ≤ 0)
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
        ∀ z, (branch z).2 ∈ Ioo (-8*r₁) (2*r₁) := by
  dsimp only
  have hscale' : 128*r₁ ≤ R := by linarith
  obtain ⟨hg,hma,hmicros,_,hslope,hsmall,hsize,_⟩ :=
    macro_schedule_budgets hm hr hscale' hmicro.le hmicroMax
  have ha := macroNetScale_pos hr
  have hdepth : |start|+scheduleGrowth m (macroNetScale r₁)+4*m*micro+4*micro ≤ R/32 := by
    change scheduleGrowth m (macroNetScale r₁)+4*m*micro+4*micro ≤ r₁/12/512 at hsmall
    linarith
  have hgap : scheduleGrowth m (macroNetScale r₁)+4*m*micro+micro ≤ 12*macroNetScale r₁ := by
    linarith
  obtain ⟨cfg,hcfg,hphysical,hinj,_,c,hcenter,hsupport⟩ :=
    shiftedCoordinateSourceGate_has_canonical_configuration hc hR center graph color
      ha hg.le hmicro (by linarith) hsize hslope hdepth htotal hoverlap hsep hgap i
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
    macro_shiftedGate_tight_admissible_ball_of_support_ball hc hR center graph color hm hr hscale
      hmicro.le hmicroMax hstart hstartUpper htotal i c hcenter' hsupport'
  exact ⟨cfg,hcfg,hphysical,hinj,c,hcenter,hsupport,branch,hopen,hright,hcontain,hvertical⟩

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.offsetCoordinateHomeomorph_symm_lipschitz_tight,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.admissible_ball_of_support_center_tight,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.macro_shiftedGate_tight_admissible_ball_of_support_ball,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.macro_shiftedGate_tight_canonical_admissibility] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
