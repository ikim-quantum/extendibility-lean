import ExtendibilityPaper.Geometry.RoundedLensSphereComparison
import ExtendibilityPaper.Geometry.SmoothedRoundedLensDiskReach
import ExtendibilityPaper.Geometry.CanonicalSphereSplit

/-! # One actual normalized smooth replacement and its comparison map

The smooth disk, marked equator and boundary comparison all use the same
constructed ambient diffeomorphism. The source hemispheres are the literal
last-coordinate hemispheres of the original Euclidean sphere. No conclusion
about quantum configurations, offset balls or linking degree is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Metric
open scoped unitInterval NNReal ContDiff
namespace ExtendibilityPaper.Geometry.NormalizedSmoothReplacement
open MicroRecipe SmoothedRoundedLens

/-- The original glued raw boundary in the target Euclidean coordinates. -/
def rawBoundaryMap (d : ℕ) (f g : Ambient d → Ambient d × ℝ)
    (p : RoundBall.Boundary (d+1)) : Ambient (d+1) :=
  ambientEquiv d (WithLp.toLp 2
    (gluedDiskSphereMap f g (CanonicalAmbientSplit.boundaryHomeomorph d p)))

variable (d : ℕ) (t : ℝ) (ht : 0<t) (ht1 : t≤1)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))

local notation "e" => CanonicalAmbientSplit.boundaryHomeomorph d
local notation "u" => roundedLensSphereComparison
  (show 0<t/32 by positivity) (show t/32≤1/8 by linarith)
  (show 4*(t/32)≤t/4 by linarith) f g hf hg hfg

/-- The actual normalized sphere comparison, in original source coordinates. -/
def comparisonMap : C(RoundBall.Boundary (d+1), RoundBall.Boundary (d+1)) :=
  ⟨fun p => (e).symm (u (e p)), (e).symm.continuous.comp ((u).continuous.comp (e).continuous)⟩

@[simp] theorem comparisonMap_split (p : RoundBall.Boundary (d+1)) :
    e (comparisonMap d t ht ht1 f g hf hg hfg p) = u (e p) :=
  (e).apply_symm_apply _

theorem comparisonMap_preserves_lower :
    MapsTo (comparisonMap d t ht ht1 f g hf hg hfg)
      (RoundBall.lowerHemisphere (Fin.last d)) (RoundBall.lowerHemisphere (Fin.last d)) := by
  intro p hp
  have hu := roundedLensSphereComparison_preserves_lower
    (show 0<t/32 by positivity) (show t/32≤1/8 by linarith)
    (show 4*(t/32)≤t/4 by linarith) f g hf hg hfg (show e p ∈ lowerHemisphere from hp)
  change (CanonicalAmbientSplit.split d).symm (u (e p)).val (Fin.last d) ≤ 0
  change (u (e p)).val.snd ≤ 0 at hu
  simpa only [CanonicalAmbientSplit.split_symm_last] using hu

theorem comparisonMap_preserves_upper :
    MapsTo (comparisonMap d t ht ht1 f g hf hg hfg)
      (RoundBall.upperHemisphere (Fin.last d)) (RoundBall.upperHemisphere (Fin.last d)) := by
  intro p hp
  have hu := roundedLensSphereComparison_preserves_upper
    (show 0<t/32 by positivity) (show t/32≤1/8 by linarith)
    (show 4*(t/32)≤t/4 by linarith) f g hf hg hfg (show e p ∈ upperHemisphere from hp)
  change 0 ≤ (CanonicalAmbientSplit.split d).symm (u (e p)).val (Fin.last d)
  change 0 ≤ (u (e p)).val.snd at hu
  simpa only [CanonicalAmbientSplit.split_symm_last] using hu

theorem comparisonMap_fixes_equator (p : RoundBall.Boundary (d+1))
    (hp : p ∈ RoundBall.coordinateEquator (Fin.last d)) :
    comparisonMap d t ht ht1 f g hf hg hfg p=p := by
  apply (e).injective
  rw [comparisonMap_split]
  exact roundedLensSphereComparison_fixes_equator
    (show 0<t/32 by positivity) (show t/32≤1/8 by linarith)
    (show 4*(t/32)≤t/4 by linarith) f g hf hg hfg (e p) hp

/-- A concrete homotopy from the identity to this same comparison map. -/
def comparisonHomotopy : (ContinuousMap.id (RoundBall.Boundary (d+1))).Homotopy
    (comparisonMap d t ht ht1 f g hf hg hfg) where
  toFun p := (e).symm (roundedLensSphereComparisonHomotopy
    (show 0<t/32 by positivity) (show t/32≤1/8 by linarith)
    (show 4*(t/32)≤t/4 by linarith) f g hf hg hfg (p.1,e p.2))
  continuous_toFun := (e).symm.continuous.comp
    ((roundedLensSphereComparisonHomotopy
      (show 0<t/32 by positivity) (show t/32≤1/8 by linarith)
      (show 4*(t/32)≤t/4 by linarith) f g hf hg hfg).continuous.comp
        (continuous_fst.prodMk ((e).continuous.comp continuous_snd)))
  map_zero_left p := by simp
  map_one_left p := by simp [comparisonMap]

theorem comparisonMap_homotopic_id :
    (comparisonMap d t ht ht1 f g hf hg hfg).Homotopic (ContinuousMap.id _) :=
  ⟨(comparisonHomotopy d t ht ht1 f g hf hg hfg).symm⟩

theorem comparisonHomotopy_fixes_equator (s : unitInterval)
    (p : RoundBall.Boundary (d+1)) (hp : p ∈ RoundBall.coordinateEquator (Fin.last d)) :
    comparisonHomotopy d t ht ht1 f g hf hg hfg (s,p)=p := by
  change (e).symm (roundedLensSphereComparisonHomotopy _ _ _ f g hf hg hfg (s,e p))=p
  rw [roundedLensSphereComparisonHomotopy_fixes_equator _ _ _ f g hf hg hfg s (e p) hp]
  exact (e).symm_apply_apply p

variable (horder : ∀z∈diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z<diskSheetGraphHeight g hg z)
local notation "F" => replacementDiskEmbedding d t ht ht1 f g hf hg hfg horder
local notation "R" => 2*smoothedReplacementConstant d*t

/-- Boundary error in the actual Euclidean target, with no coordinate loss. -/
theorem boundary_error (p : RoundBall.Boundary (d+1)) :
    dist ((F).boundaryMap p)
      (rawBoundaryMap d f g (comparisonMap d t ht ht1 f g hf hg hfg p)) ≤ 3*t/8 := by
  have h := roundedLensSphereComparison_error
    (show 0<t/32 by positivity) (show t/32≤1/8 by linarith)
    (show 4*(t/32)≤t/4 by linarith) f g hf hg hfg
    (show 0<t/32 by positivity) horder (e p)
  unfold rawBoundaryMap
  rw [comparisonMap_split]
  have hF : (F).boundaryMap p = ambientEquiv d (smoothedRoundedLensDiskDiffeomorph
      (show 0<t/32 by positivity) f g hf hg hfg horder
      (show 0<t/32 by positivity) (show t/32≤1/8 by linarith)
      (show 4*(t/32)≤t/4 by linarith) (e p).val) := by
    unfold replacementDiskEmbedding diskEmbedding
    rw [SmoothDiskEmbedding.ofAmbientDiffeomorph_boundary_apply]
    rfl
  rw [hF]
  rw [(ambientEquiv d).dist_map]
  linarith

/-- The normalized geometric output for one explicit F and one explicit u.
The fixed positive dimension-only constant has factor-two slack in both
tameness and marked reach; the uniform approximation uses the original raw
boundary and the original last-coordinate hemispheres. -/
theorem replacement_spec :
    (F).IsTameBoundary R ∧ HasReach ((F).equator (Fin.last d)) R ∧
    (comparisonMap d t ht ht1 f g hf hg hfg).Homotopic (ContinuousMap.id _) ∧
    MapsTo (comparisonMap d t ht ht1 f g hf hg hfg)
      (RoundBall.lowerHemisphere (Fin.last d)) (RoundBall.lowerHemisphere (Fin.last d)) ∧
    MapsTo (comparisonMap d t ht ht1 f g hf hg hfg)
      (RoundBall.upperHemisphere (Fin.last d)) (RoundBall.upperHemisphere (Fin.last d)) ∧
    (∀p∈RoundBall.coordinateEquator (Fin.last d), comparisonMap d t ht ht1 f g hf hg hfg p=p) ∧
    (∀p, dist ((F).boundaryMap p)
      (rawBoundaryMap d f g (comparisonMap d t ht ht1 f g hf hg hfg p)) ≤ 3*t/8) :=
  ⟨replacementDiskEmbedding_isTameBoundary d t ht ht1 f g hf hg hfg horder,
    replacementDiskEmbedding_equator_hasReach d t ht ht1 f g hf hg hfg horder,
    comparisonMap_homotopic_id d t ht ht1 f g hf hg hfg,
    comparisonMap_preserves_lower d t ht ht1 f g hf hg hfg,
    comparisonMap_preserves_upper d t ht ht1 f g hf hg hfg,
    comparisonMap_fixes_equator d t ht ht1 f g hf hg hfg,
    boundary_error d t ht ht1 f g hf hg hfg horder⟩

end ExtendibilityPaper.Geometry.NormalizedSmoothReplacement

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.rawBoundaryMap,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.comparisonMap,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.comparisonMap_split,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.comparisonMap_preserves_lower,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.comparisonMap_preserves_upper,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.comparisonMap_fixes_equator,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.comparisonHomotopy,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.comparisonMap_homotopic_id,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.comparisonHomotopy_fixes_equator,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.boundary_error,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.replacement_spec] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
