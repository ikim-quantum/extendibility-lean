import ExtendibilityPaper.Geometry.SmoothSublevelManifold
import ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization

/-! # Ambient diffeomorphisms on actual regular sublevel manifolds

Actual image equalities for a sublevel and its level boundary restrict the
ambient map and its inverse to genuine smooth diffeomorphisms of the
constructed manifolds. Smoothness is derived from the constructed charts.
The two restrictions commute with the literal boundary inclusions.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothLevel

variable {d : ℕ} [NeZero d] {f : Ambient d→ℝ} {a : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

omit [NeZero d] in
/-- Ambient smoothness lifts to the actual constructed regular-level atlas. -/
theorem contMDiffWithinAt_level_of_ambient_coe (hf : ContDiff ℝ ∞ f)
    (hreg : ∀x : {z : Ambient d | f z=a}, 0<‖fderiv ℝ f x.val‖)
    {g : X→{z : Ambient d | f z=a}} {s : Set X} {x : X}
    (hg : ContMDiffWithinAt J (𝓡 d) ∞ (fun z => (g z).val) s x) :
    letI := levelChartedSpace hf hreg
    ContMDiffWithinAt J (𝓡 (d-1)) ∞ g s x := by
  let := levelChartedSpace hf hreg
  let := level_isManifold hf hreg
  have hcont : ContinuousWithinAt g s x :=
    Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr hg.continuousWithinAt
  rw [contMDiffWithinAt_iff_target]
  refine ⟨hcont,?_⟩
  have hlocal := (levelChartData hf hreg (g x)).forward_smooth.contDiffAt.comp_contMDiffWithinAt
    (f:=fun z : X => (g z).val) (x:=x) hg
  apply hlocal.congr_of_eventuallyEq
  · exact Filter.Eventually.of_forall (fun z => by
      change (levelChartData hf hreg (g x)).chart (g z) =
        (levelChartData hf hreg (g x)).forward (g z).val
      exact (levelChartData hf hreg (g x)).chart_eq (g z))
  · change (levelChartData hf hreg (g x)).chart (g x) =
      (levelChartData hf hreg (g x)).forward (g x).val
    exact (levelChartData hf hreg (g x)).chart_eq (g x)

end ExtendibilityPaper.Geometry.SmoothLevel

namespace ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph

variable {d : ℕ} [NeZero d]
variable (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)

omit [NeZero d] in
private theorem mem_image_iff {S T : Set (Ambient d)} (he : e '' S=T) (x : Ambient d) :
    x∈S ↔ e x∈T := by
  rw [← he]
  constructor
  · exact fun hx => ⟨x,hx,rfl⟩
  · rintro ⟨y,hy,hyx⟩
    exact e.injective hyx ▸ hy

private def setEquiv {S T : Set (Ambient d)} (he : e '' S=T) : S≃T :=
  e.toEquiv.subtypeEquiv (mem_image_iff e he)

variable {f g : Ambient d→ℝ} {a b : ℝ}
variable (hf : ContDiff ℝ ∞ f)
  (hregf : ∀x : {z : Ambient d | f z=a}, 0<‖fderiv ℝ f x.val‖)
  (hg : ContDiff ℝ ∞ g)
  (hregg : ∀x : {z : Ambient d | g z=b}, 0<‖fderiv ℝ g x.val‖)

/-- The actual ambient map restricted to the original and target sublevels,
with smoothness of both directions proved in their constructed atlases. -/
def sublevelDiffeomorph (hsub : e '' {z | f z≤a}={z | g z≤b}) :
    letI := SmoothSublevel.sublevelChartedSpace hf hregf
    letI := SmoothSublevel.sublevelChartedSpace hg hregg
    Diffeomorph (𝓡∂ d) (𝓡∂ d) {z : Ambient d | f z≤a} {z : Ambient d | g z≤b} ∞ := by
  letI := SmoothSublevel.sublevelChartedSpace hf hregf
  letI := SmoothSublevel.sublevelChartedSpace hg hregg
  refine {
    toEquiv := setEquiv e hsub
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · intro x
    apply SmoothSublevel.contMDiffWithinAt_sublevel_of_coe hg hregg
    exact (e.contMDiff.comp (SmoothSublevel.contMDiff_sublevel_coe hf hregf)) x
  · intro x
    apply SmoothSublevel.contMDiffWithinAt_sublevel_of_coe hf hregf
    exact (e.symm.contMDiff.comp (SmoothSublevel.contMDiff_sublevel_coe hg hregg)) x

/-- The boundary restriction is a genuine diffeomorphism of the two actual
regular levels, rather than a topological boundary identification. -/
def levelDiffeomorph (hlevel : e '' {z | f z=a}={z | g z=b}) :
    letI := SmoothLevel.levelChartedSpace hf hregf
    letI := SmoothLevel.levelChartedSpace hg hregg
    Diffeomorph (𝓡 (d-1)) (𝓡 (d-1)) {z : Ambient d | f z=a} {z : Ambient d | g z=b} ∞ := by
  letI := SmoothLevel.levelChartedSpace hf hregf
  letI := SmoothLevel.levelChartedSpace hg hregg
  refine {
    toEquiv := setEquiv e hlevel
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · intro x
    apply SmoothLevel.contMDiffWithinAt_level_of_ambient_coe hg hregg
    exact (e.contMDiff.comp (SmoothLevel.contMDiff_level_coe hf hregf)) x
  · intro x
    apply SmoothLevel.contMDiffWithinAt_level_of_ambient_coe hf hregf
    exact (e.symm.contMDiff.comp (SmoothLevel.contMDiff_level_coe hg hregg)) x

@[simp] theorem sublevelDiffeomorph_apply_val
    (hsub : e '' {z | f z≤a}={z | g z≤b}) (x : {z : Ambient d | f z≤a}) :
    (sublevelDiffeomorph e hf hregf hg hregg hsub x).val=e x.val := rfl

@[simp] theorem sublevelDiffeomorph_symm_apply_val
    (hsub : e '' {z | f z≤a}={z | g z≤b}) (x : {z : Ambient d | g z≤b}) :
    letI := SmoothSublevel.sublevelChartedSpace hf hregf
    letI := SmoothSublevel.sublevelChartedSpace hg hregg
    ((sublevelDiffeomorph e hf hregf hg hregg hsub).symm x).val=e.symm x.val := rfl

omit [NeZero d] in
@[simp] theorem levelDiffeomorph_apply_val
    (hlevel : e '' {z | f z=a}={z | g z=b}) (x : {z : Ambient d | f z=a}) :
    (levelDiffeomorph e hf hregf hg hregg hlevel x).val=e x.val := rfl

omit [NeZero d] in
@[simp] theorem levelDiffeomorph_symm_apply_val
    (hlevel : e '' {z | f z=a}={z | g z=b}) (x : {z : Ambient d | g z=b}) :
    letI := SmoothLevel.levelChartedSpace hf hregf
    letI := SmoothLevel.levelChartedSpace hg hregg
    ((levelDiffeomorph e hf hregf hg hregg hlevel).symm x).val=e.symm x.val := rfl

theorem inclusion_commute
    (hsub : e '' {z | f z≤a}={z | g z≤b})
    (hlevel : e '' {z | f z=a}={z | g z=b}) (x : {z : Ambient d | f z=a}) :
    sublevelDiffeomorph e hf hregf hg hregg hsub (SmoothSublevel.levelInclusion x) =
      SmoothSublevel.levelInclusion (levelDiffeomorph e hf hregf hg hregg hlevel x) :=
  Subtype.ext rfl

/-- The same source and boundary diffeomorphisms form a genuine smooth
boundary reparametrization, commuting with the literal inclusions. -/
def boundaryReparametrization
    (hsub : e '' {z | f z≤a}={z | g z≤b})
    (hlevel : e '' {z | f z=a}={z | g z=b}) :
    letI := SmoothSublevel.sublevelChartedSpace hf hregf
    letI := SmoothSublevel.sublevelChartedSpace hg hregg
    letI := SmoothLevel.levelChartedSpace hf hregf
    letI := SmoothLevel.levelChartedSpace hg hregg
    SmoothBoundaryReparametrization (SmoothSublevel.smoothBoundary hf hregf)
      (SmoothSublevel.smoothBoundary hg hregg) := by
  letI := SmoothSublevel.sublevelChartedSpace hf hregf
  letI := SmoothSublevel.sublevelChartedSpace hg hregg
  letI := SmoothLevel.levelChartedSpace hf hregf
  letI := SmoothLevel.levelChartedSpace hg hregg
  exact {
    source := sublevelDiffeomorph e hf hregf hg hregg hsub
    boundary := levelDiffeomorph e hf hregf hg hregg hlevel
    commute := inclusion_commute e hf hregf hg hregg hsub hlevel }

end ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothLevel.contMDiffWithinAt_level_of_ambient_coe,
      ``ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph.sublevelDiffeomorph,
      ``ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph.levelDiffeomorph,
      ``ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph.sublevelDiffeomorph_apply_val,
      ``ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph.sublevelDiffeomorph_symm_apply_val,
      ``ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph.levelDiffeomorph_apply_val,
      ``ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph.levelDiffeomorph_symm_apply_val,
      ``ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph.inclusion_commute,
      ``ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph.boundaryReparametrization] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
