import ExtendibilityPaper.Quantum.TameSelectedStateFamily
import ExtendibilityPaper.Quantum.TameStateFamilyWidth

/-!
# Selected positive witnesses are independent of working width

The unchanged source inclusion identifies the selected witness regions
exactly. It transports every positive joint witness and every reference
test, so the original-coordinate state sets agree for every admissible
working width, including all correlations with an external system.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameSelectedStateFamily

open Geometry Geometry.TameParameterSpace WorkingCollar TameStateFamily ImmersedConstraints

private theorem informationConvex_cast_toTarget_iff
    {E : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
    {P Q : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace Q] [CompactSpace Q] {s : Source H P} {t : Source H Q}
    (e : SourceEmbedding s t) (he : IsEmbedding e.map)
    {U : Set E} {R r : ℝ} (data : BallDataOn H U R)
    (V W : Set P) (V' W' : Set Q) (hV : e.map '' V = V') (hW : e.map '' W = W')
    (hVW : V ⊆ W) (hVW' : V' ⊆ W') (hrR : r ≤ R) (ρ : s.RegionState V) :
    ρ ∈ informationConvexOn s data V W hVW r hrR ↔
      (QChannel.reindex (cast (congrArg (fun Z => s.RegionBasis V ≃ t.RegionBasis Z) hV)
        (e.basisEquiv V))).mapState ρ ∈ informationConvexOn t data V' W' hVW' r hrR := by
  subst V' W'
  exact e.informationConvexOn_toTarget_iff he data V W hVW hrR ρ

private theorem informationConvexAncilla_cast_toTarget_iff
    {E : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
    {P Q : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace Q] [CompactSpace Q] {s : Source H P} {t : Source H Q}
    (e : SourceEmbedding s t) (he : IsEmbedding e.map)
    {U : Set E} {R r : ℝ} (data : BallDataOn H U R)
    (V W : Set P) (V' W' : Set Q) (hV : e.map '' V = V') (hW : e.map '' W = W')
    (hVW : V ⊆ W) (hVW' : V' ⊆ W') (hrR : r ≤ R)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × s.RegionBasis V)) :
    ρ ∈ (constraints s data W r hrR).informationConvexWithAncilla A (s.regionSites_mono hVW) ↔
      ((QChannel.reindex (cast (congrArg (fun Z => s.RegionBasis V ≃ t.RegionBasis Z) hV)
        (e.basisEquiv V))).ancilla A).mapState ρ ∈
        (constraints t data W' r hrR).informationConvexWithAncilla A (t.regionSites_mono hVW') := by
  subst V' W'
  exact e.informationConvexWithAncilla_toTarget_iff he data V W hVW hrR A ρ

universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {a c : ℝ} (ha : 0 ≤ a) (haR : a < R) (hc : 0 ≤ c) (hcR : c < R)
variable (data : BallDataOn H U R)

theorem mem_rawStateSet_width_iff (K : Set N) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hwa : 2*r < a) (hwc : 2*r < c) (p : Point b R) (hac : a ≤ c)
    (ρ : QState (VisibleBasis (H := H) a ha haR p)) :
    ρ ∈ rawStateSet data a ha haR K hr hrR hwa p ↔
      (widthVisibleChannel ha haR hc hcR p hac).mapState ρ ∈
        rawStateSet data c hc hcR K hr hrR hwc p :=
  informationConvex_cast_toTarget_iff
    (widthEmbedding (H := H) ha haR hc hcR p hac)
    (inclusion_isClosedEmbedding hac).isEmbedding data
    (visibleRegion b a) (selectedWitnessRegion b a K (2*r))
    (visibleRegion b c) (selectedWitnessRegion b c K (2*r))
    (inclusion_image_visibleRegion b hac)
    (inclusion_image_selectedWitnessRegion b hac hwa.le K)
    (visibleRegion_subset_selectedWitnessRegion b a K (2*r))
    (visibleRegion_subset_selectedWitnessRegion b c K (2*r)) hrR ρ

theorem stateSet_width_eq_of_le (K : Set N) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hwa : 2*r < a) (hwc : 2*r < c) (p : Point b R) (hac : a ≤ c) :
    stateSet data a ha haR K hr hrR hwa p = stateSet data c hc hcR K hr hrR hwc p := by
  ext ρ
  change (fromOriginal a ha haR p).mapState ρ ∈ rawStateSet data a ha haR K hr hrR hwa p ↔
    (fromOriginal c hc hcR p).mapState ρ ∈ rawStateSet data c hc hcR K hr hrR hwc p
  rw [mem_rawStateSet_width_iff ha haR hc hcR data K hr hrR hwa hwc p hac]
  have he : (widthVisibleChannel ha haR hc hcR p hac).mapState
      ((fromOriginal a ha haR p).mapState ρ) = (fromOriginal c hc hcR p).mapState ρ :=
    QState.ext (widthVisibleChannel_fromOriginal ha haR hc hcR p hac ρ.val)
  rw [he]

/-- The equality uses the literal original occurrence factors, and never
requires extending a witness into a larger physical region. -/
theorem stateSet_width_eq (K : Set N) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hwa : 2*r < a) (hwc : 2*r < c) (p : Point b R) :
    stateSet data a ha haR K hr hrR hwa p = stateSet data c hc hcR K hr hrR hwc p := by
  rcases le_total a c with hac | hca
  · exact stateSet_width_eq_of_le ha haR hc hcR data K hr hrR hwa hwc p hac
  · exact (stateSet_width_eq_of_le hc hcR ha haR data K hr hrR hwc hwa p hca).symm

variable (A : Type*) [Fintype A] [DecidableEq A]

theorem mem_rawStateSetWithAncilla_width_iff (K : Set N) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hwa : 2*r < a) (hwc : 2*r < c) (p : Point b R) (hac : a ≤ c)
    (ρ : QState (A × VisibleBasis (H := H) a ha haR p)) :
    ρ ∈ rawStateSetWithAncilla data a ha haR A K hr hrR hwa p ↔
      ((widthVisibleChannel ha haR hc hcR p hac).ancilla A).mapState ρ ∈
        rawStateSetWithAncilla data c hc hcR A K hr hrR hwc p :=
  informationConvexAncilla_cast_toTarget_iff
    (widthEmbedding (H := H) ha haR hc hcR p hac)
    (inclusion_isClosedEmbedding hac).isEmbedding data
    (visibleRegion b a) (selectedWitnessRegion b a K (2*r))
    (visibleRegion b c) (selectedWitnessRegion b c K (2*r))
    (inclusion_image_visibleRegion b hac)
    (inclusion_image_selectedWitnessRegion b hac hwa.le K)
    (visibleRegion_subset_selectedWitnessRegion b a K (2*r))
    (visibleRegion_subset_selectedWitnessRegion b c K (2*r)) hrR A ρ

theorem stateSetWithAncilla_width_eq_of_le (K : Set N) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hwa : 2*r < a) (hwc : 2*r < c) (p : Point b R) (hac : a ≤ c) :
    stateSetWithAncilla data a ha haR A K hr hrR hwa p =
      stateSetWithAncilla data c hc hcR A K hr hrR hwc p := by
  ext ρ
  change ((fromOriginal a ha haR p).ancilla A).mapState ρ ∈
      rawStateSetWithAncilla data a ha haR A K hr hrR hwa p ↔
    ((fromOriginal c hc hcR p).ancilla A).mapState ρ ∈
      rawStateSetWithAncilla data c hc hcR A K hr hrR hwc p
  rw [mem_rawStateSetWithAncilla_width_iff ha haR hc hcR data A K hr hrR hwa hwc p hac]
  have he : ((widthVisibleChannel ha haR hc hcR p hac).ancilla A).mapState
      (((fromOriginal a ha haR p).ancilla A).mapState ρ) =
      ((fromOriginal c hc hcR p).ancilla A).mapState ρ :=
    QState.ext (widthVisibleChannel_fromOriginal_ancilla ha haR hc hcR A p hac ρ.val)
  rw [he]

/-- The complete correlated state set is unchanged by working width. -/
theorem stateSetWithAncilla_width_eq (K : Set N) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hwa : 2*r < a) (hwc : 2*r < c) (p : Point b R) :
    stateSetWithAncilla data a ha haR A K hr hrR hwa p =
      stateSetWithAncilla data c hc hcR A K hr hrR hwc p := by
  rcases le_total a c with hac | hca
  · exact stateSetWithAncilla_width_eq_of_le ha haR hc hcR data A K hr hrR hwa hwc p hac
  · exact (stateSetWithAncilla_width_eq_of_le hc hcR ha haR data A K hr hrR hwc hwa p hca).symm

end ExtendibilityPaper.TameSelectedStateFamily

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.TameSelectedStateFamily.mem_rawStateSet_width_iff,
      ``ExtendibilityPaper.TameSelectedStateFamily.stateSet_width_eq_of_le,
      ``ExtendibilityPaper.TameSelectedStateFamily.stateSet_width_eq,
      ``ExtendibilityPaper.TameSelectedStateFamily.mem_rawStateSetWithAncilla_width_iff,
      ``ExtendibilityPaper.TameSelectedStateFamily.stateSetWithAncilla_width_eq_of_le,
      ``ExtendibilityPaper.TameSelectedStateFamily.stateSetWithAncilla_width_eq] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
