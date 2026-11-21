import ExtendibilityPaper.SectionNine.MergingSmallRatioBall
import ExtendibilityPaper.SectionNine.MergingSmallRatioChannel
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorSeedRestriction
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorWindow

/-! The BC marginal of the spectator-correlated output of the actual
attachment. The attachment and ball uniqueness may use different data
radii. Both use the same tested balls of radius r and the same global
state. Restricting to the finite host only removes tests. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
open Set Metric Topology _root_.ExtendibilityPaper.Geometry ImmersedConstraints FiniteEmbeddedWitness
open scoped Manifold ContDiff
universe u v

section Window
variable {E : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- The same witness and spectator satisfy every admitted test of the
finite window, at any admissible data radius. -/
theorem admissible_on_window (s : Source H X) (σ : GlobalState H.siteBasis)
    {Y : Set E} (hY : Bornology.IsBounded Y) {r R R' : ℝ} (hR : r ≤ R) (hR' : r ≤ R')
    {V W : Set X} (hVW : V ⊆ W) (Z : Type*) [Fintype Z] [DecidableEq Z]
    (τ : QState (Z × s.RegionBasis V))
    (member : τ ∈ (constraints s (BallDataOn.ofGlobalState (U:=univ) σ) W r hR).informationConvexWithAncilla Z
      (s.regionSites_mono hVW)) :
    τ ∈ (constraints s (BallDataOn.ofFiniteState hY (σ.state (H.regionSites Y hY))) W r hR').informationConvexWithAncilla Z
      (s.regionSites_mono hVW) := by
  obtain ⟨η,consistent,eq⟩ := member
  refine ⟨η,?_,eq⟩
  have full := GlobalSeed.isConsistentOn_ofGlobalState_radius s σ hR hR'
    ((QChannel.traceLeft Z _).mapState η) consistent
  intro query
  let globalQuery : ReferenceQuery s univ W R' r :=
    ⟨query.center,query.branch,query.patch_subset,subset_univ _⟩
  exact (full globalQuery).trans
    (GeometricCollar.window_reference_eq_global s σ hY query.branch hR' query.data_admitted).symm

/-- Tracing the spectator of a global-witness state gives an admissible
finite-window state at any data radius containing the tested radius. -/
theorem trace_admissible_on_window (s : Source H X) (σ : GlobalState H.siteBasis)
    {Y : Set E} (hY : Bornology.IsBounded Y) {r R R' : ℝ} (hR : r ≤ R) (hR' : r ≤ R')
    {V W : Set X} (hVW : V ⊆ W) (Z : Type*) [Fintype Z] [DecidableEq Z]
    (τ : QState (Z × s.RegionBasis V))
    (member : τ ∈ (constraints s (BallDataOn.ofGlobalState (U:=univ) σ) W r hR).informationConvexWithAncilla Z
      (s.regionSites_mono hVW)) :
    (QChannel.traceLeft Z _).mapState τ ∈ informationConvexOn s
      (BallDataOn.ofFiniteState hY (σ.state (H.regionSites Y hY))) V W hVW r hR' := by
  obtain ⟨η,ok,rfl⟩ := admissible_on_window s σ hY hR hR' hVW Z τ member
  exact ⟨(QChannel.traceLeft Z _).mapState η,ok,(traceLeft_ancilla_mapState _ η).symm⟩

end Window

/-- On the common physical section the restriction to exactly B and C has
the marginal of the global reference. This is the ball comparison in
`physical_merging_on_common_sheet`, for either full or selected gluing. -/
theorem working_ball_marginal {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    {s a : ℝ} (fam : Family F i s) (dim : 2 ≤ d) (ha : 0 < a) (small : a ≤ ratio d*s)
    {R R' r micro : ℝ} (hR : r ≤ R) (posR' : 0 < R') (fit : 524288*R' ≤ a)
    (H : AmbientSpinSystem.{0,u} (Ambient d)) (σ : GlobalState H.siteBasis) (hr : 0 < r)
    (hm : 0 < micro) (hμ : micro ≤ (MainScales.constants d).microscopic*r)
    (scale : r ≤ (MainScales.constants d).macroscopic*R') (ext : MicroExtendible H σ micro r)
    {Y : Set (Ambient d)} (hY : Bornology.IsBounded Y) (room : thickening (2*a) F.image ⊆ Y)
    {X : Type v} [TopologicalSpace X] [CompactSpace X] (t : Source H X)
    {V W K : Set X} (hVW : V ⊆ W) (visible : K ⊆ V)
    (embedded : IsEmbedding (fun x : K => t.map x.val))
    (image : t.map '' K = Y \ thickening (a/2) (F.boundaryMap '' band i))
    (Z : Type*) [Fintype Z] [DecidableEq Z] (τ : QState (Z × t.RegionBasis V))
    (member : τ ∈ (constraints t (BallDataOn.ofGlobalState (U:=univ) σ) W r hR).informationConvexWithAncilla Z
      (t.regionSites_mono hVW)) :
    let J := K ∩ t.map ⁻¹' ((configuration F i a).B ∪ (configuration F i a).C)
    let inV : J ⊆ V := inter_subset_left.trans visible
    ∃ (inj : InjOn t.map J) (sub : t.map '' J ⊆ Y),
      (t.restriction inV).mapState ((QChannel.traceLeft Z _).mapState τ) =
        (toSource t inj hY sub).mapState (σ.state (H.regionSites Y hY)) := by
  intro J inV
  obtain ⟨disk,_,hb,hc,_,compare⟩ := ball_sheet F i fam dim ha small posR' fit H σ hr hm hμ
    scale (ext.ofGlobalState R' univ) hY room
  have covers : thickening (2*a) F.image \ thickening (a/2) (F.boundaryMap '' band i)
      ⊆ t.map '' (K ∩ V) := by
    rw [inter_eq_left.mpr visible,image]
    exact diff_subset_diff_left room
  have onDisk : t.map '' J ⊆ disk.image := by
    rintro _ ⟨x,hx,rfl⟩
    exact (union_subset hb hc) hx.2
  exact compare t hVW embedded covers _
    (trace_admissible_on_window t σ hY hR (MainScales.constants_reference_le_data hr scale) hVW Z τ member)
    inter_subset_left inV onDisk

end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.working_ball_marginal
