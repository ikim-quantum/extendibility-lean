import ExtendibilityPaper.Geometry.SmoothDiskReadoutCompletedEmbeddings
import ExtendibilityPaper.Geometry.NeighborhoodComplementMargin
import ExtendibilityPaper.Geometry.DoubledCompactExactOverlap

/-!
# Existing complete readouts in any sufficiently small replacement host holes

The half-scale readout manifolds and their actual completed physical maps
are retained. Only the quarter-scale host holes vary. A direct distance
margin proves that their full closed buffers avoid every replacement hole
contained in the three-eighths patch neighborhood. The two native source
labels remain distinct over `C` and agree on the surrounding region.

These are actual embeddings in a topological double, not an assertion that
the replacement host already has a smooth structure or an annulus isotopy.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- A native closed side of the replacement host retains the hole boundary. -/
def compatibleHostPiece (X H : Set (Ambient d)) : Set (Ambient d) := X\interior H

/-- Physical overlap is shared only outside the original disk interior. -/
def compatibleHostSharedRegion (X Hplus Hminus : Set (Ambient d)) : Set (Ambient d) :=
  (compatibleHostPiece X Hplus ∩ compatibleHostPiece X Hminus)\interior F.image

/-- The literal labeled double; there is no global physical injectivity claim. -/
abbrev CompatibleHostSource (X Hplus Hminus : Set (Ambient d)) :=
  DoubledCompactSource.Source (compatibleHostPiece X Hplus) (compatibleHostPiece X Hminus)
    (F.compatibleHostSharedRegion X Hplus Hminus)

def compatibleHostPhysical (X Hplus Hminus : Set (Ambient d)) :
    F.CompatibleHostSource X Hplus Hminus → Ambient d := DoubledCompactSource.physical _ _ _

theorem isClosed_compatibleHostSharedRegion {X Hplus Hminus : Set (Ambient d)}
    (hX : IsClosed X) : IsClosed (F.compatibleHostSharedRegion X Hplus Hminus) :=
  ((hX.sdiff isOpen_interior).inter (hX.sdiff isOpen_interior)).sdiff isOpen_interior

/-- The actual half-scale smoothing error is deducted before buffering.
This estimate does not assume a selected completion inclusion. -/
theorem halfReadout_buffer_subset_compatibleHostPiece {S H : Set (Ambient d)}
    {a L b : ℝ} (ha : 0<a) (hL : 0≤L) (hb : 0≤b) (hba : b<a/512)
    (hH : H⊆thickening (3*a/8) S) :
    cthickening b (closedBall F.outerBallCenter L\
      interior (QuarterNeighborhood.region S (2*a) (by positivity))) ⊆
        compatibleHostPiece (closedBall F.outerBallCenter (L+b)) H := by
  have hav := NeighborhoodComplement.cthickening_subset_compl_thickening
    ((isCompact_closedBall F.outerBallCenter L).diff isOpen_interior)
    (show closedBall F.outerBallCenter L\
        interior (QuarterNeighborhood.region S (2*a) (by positivity)) ⊆
      (thickening ((2*a)/4-(2*a)/4096) S)ᶜ from
      fun _ hx => QuarterNeighborhood.exterior_avoids_inner_thickening (2*a) (by positivity) hx.2)
    hb (show 3*a/8+b≤(2*a)/4-(2*a)/4096 by linarith)
  intro x hx
  refine ⟨?_,fun hi => hav hx (hH (interior_subset hi))⟩
  have hh := cthickening_subset_of_subset b
    (show closedBall F.outerBallCenter L\
        interior (QuarterNeighborhood.region S (2*a) (by positivity)) ⊆
      closedBall F.outerBallCenter L from fun _ h => h.1) hx
  simpa only [cthickening_closedBall hb hL,add_comm b L] using hh

variable (i : Fin d) {a : ℝ} (ha : 0<a)
  {X Hplus Hminus : Set (Ambient d)}
  (hplus : Hplus⊆thickening (3*a/8) (F.upperPatch i))
  (hminus : Hminus⊆thickening (3*a/8) (F.lowerPatch i))

include ha hplus in
/-- The complete original `GBC` readout lies in the new upper-hole complement. -/
theorem lower_readout_subset_compatibleHostPiece
    (hX : (F.configuration i a).support⊆X) :
    (X\(F.configuration i a).support) ∪ (F.configuration i a).B ∪
      (F.configuration i a).C ⊆ compatibleHostPiece X Hplus := by
  intro x hx
  have hh := F.lower_readout_subset_complement i (by linarith : 3*a/8≤a) X hX hx
  exact ⟨hh.1,fun hi => hh.2 (hplus (interior_subset hi))⟩

include ha hminus in
/-- The symmetric complete original `GDC` readout is retained as well. -/
theorem upper_readout_subset_compatibleHostPiece
    (hX : (F.configuration i a).support⊆X) :
    (X\(F.configuration i a).support) ∪ (F.configuration i a).D ∪
      (F.configuration i a).C ⊆ compatibleHostPiece X Hminus := by
  intro x hx
  have hh := F.upper_readout_subset_complement i (by linarith : 3*a/8≤a) X hX hx
  exact ⟨hh.1,fun hi => hh.2 (hminus (interior_subset hi))⟩

include hplus hminus in
/-- A physical shell beyond both replacement holes is one shared source region. -/
theorem shell_subset_compatibleHostSharedRegion {w : ℝ} (hw : 0<w)
    (haw : 3*a/8≤w) :
    X\thickening w F.image ⊆ F.compatibleHostSharedRegion X Hplus Hminus := by
  intro x hx
  refine ⟨⟨⟨hx.1,?_⟩,⟨hx.1,?_⟩⟩,?_⟩
  · intro hi
    exact hx.2 ((thickening_subset_of_subset _ (F.upperPatch_subset_image i))
      ((thickening_mono haw _) (hplus (interior_subset hi))))
  · intro hi
    exact hx.2 ((thickening_subset_of_subset _ (F.lowerPatch_subset_image i))
      ((thickening_mono haw _) (hminus (interior_subset hi))))
  · intro hi
    exact hx.2 (self_subset_thickening hw _ (interior_subset hi))

include ha hplus hminus in
theorem surrounding_subset_compatibleHostSharedRegion :
    X\(F.configuration i a).support ⊆ F.compatibleHostSharedRegion X Hplus Hminus := by
  rw [F.configuration_support_eq_thickening i ha]
  exact F.shell_subset_compatibleHostSharedRegion i hplus hminus ha (by linarith)

theorem configuration_C_disjoint_compatibleHostSharedRegion :
    Disjoint (F.configuration i a).C (F.compatibleHostSharedRegion X Hplus Hminus) := by
  apply disjoint_left.mpr
  intro x hx hG
  exact hG.2 hx.1

include ha hplus hminus in
/-- Source labels over every original `C` point remain distinct. -/
theorem exists_distinct_compatible_copies_of_mem_C (hXc : IsClosed X)
    (hG : (F.compatibleHostSharedRegion X Hplus Hminus).Nonempty)
    (hX : (F.configuration i a).support⊆X)
    {x : Ambient d} (hx : x∈(F.configuration i a).C) :
    ∃u v : F.CompatibleHostSource X Hplus Hminus,
      F.compatibleHostPhysical X Hplus Hminus u=x ∧
      F.compatibleHostPhysical X Hplus Hminus v=x ∧ u≠v := by
  let u : compatibleHostPiece X Hplus :=
    ⟨x,F.lower_readout_subset_compatibleHostPiece i ha hplus hX (Or.inr hx)⟩
  let v : compatibleHostPiece X Hminus :=
    ⟨x,F.upper_readout_subset_compatibleHostPiece i ha hminus hX (Or.inr hx)⟩
  refine ⟨DoubledCompactSource.left _ _ _ u,DoubledCompactSource.right _ _ _ v,rfl,rfl,?_⟩
  exact DoubledCompactSource.left_ne_right_of_notMem
    (F.isClosed_compatibleHostSharedRegion hXc) hG u.property v.property
      (fun h => h.2 hx.1)



omit [NeZero d] in
/-- Inner trapping places the entire actual patch strictly inside its hole. -/
theorem patch_subset_interior_of_inner_trapping {S H : Set (Ambient d)}
    {r : ℝ} (hr : 0<r) (hH : cthickening r S⊆H) : S⊆interior H :=
  (self_subset_thickening hr S).trans
    (interior_maximal ((thickening_subset_cthickening r S).trans hH) isOpen_thickening)

/-- Covering the original two boundary patches excludes the original disk
frontier from the overlap, so unshared copies remain topologically separated. -/
theorem compatible_overlap_disjoint_frontier
    (hpin : F.upperPatch i⊆interior Hplus)
    (hmin : F.lowerPatch i⊆interior Hminus) :
    Disjoint (compatibleHostPiece X Hplus∩compatibleHostPiece X Hminus)
      (frontier F.image) := by
  apply disjoint_left.mpr
  intro x hx hxf
  rw [←F.boundaryMap_range_eq_frontier,←F.lowerPatch_union_upperPatch i] at hxf
  rcases hxf with hl | hu
  · exact hx.2.2 (hmin hl)
  · exact hx.1.2 (hpin hu)

include ha in
/-- Actual local injectivity of the replacement physical map follows from
the inner hole sandwich, while global duplicate `C` fibers remain intact. -/
theorem compatibleHostPhysical_isLocallyInjective_of_inner_trapping
    (hX : IsClosed X) (hG : (F.compatibleHostSharedRegion X Hplus Hminus).Nonempty)
    (hpin : cthickening (a/8) (F.upperPatch i)⊆Hplus)
    (hmin : cthickening (a/8) (F.lowerPatch i)⊆Hminus) :
    IsLocallyInjective (F.compatibleHostPhysical X Hplus Hminus) := by
  have hp := patch_subset_interior_of_inner_trapping (by positivity : 0<a/8) hpin
  have hm := patch_subset_interior_of_inner_trapping (by positivity : 0<a/8) hmin
  have hdis := F.compatible_overlap_disjoint_frontier i hp hm (X := X)
  have he : (compatibleHostPiece X Hplus∩compatibleHostPiece X Hminus)\
      F.compatibleHostSharedRegion X Hplus Hminus =
      (compatibleHostPiece X Hplus∩compatibleHostPiece X Hminus)∩F.image := by
    ext x
    constructor
    · rintro ⟨hx,hn⟩
      refine ⟨hx,interior_subset ?_⟩
      by_contra hi
      exact hn ⟨hx,hi⟩
    · rintro ⟨hx,hK⟩
      refine ⟨hx,fun hG => ?_⟩
      exact disjoint_left.mp hdis hx
        (show x∈frontier F.image from ⟨F.isClosed_image.closure_eq.symm ▸ hK,hG.2⟩)
  apply DoubledCompactSource.physical_isLocallyInjective_of_isClosed_difference
    (F.isClosed_compatibleHostSharedRegion hX) hG (fun _ h => h.1.1) (fun _ h => h.1.2)
  rw [he]
  exact ((hX.sdiff isOpen_interior).inter (hX.sdiff isOpen_interior)).inter F.isClosed_image

section ActualReadouts
variable {R L depth b : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (haR : a≤R/4) (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b) (hbr : b<a/512)

include hplus in
/-- The entire existing upper readout completion is retained in its labeled
replacement-host copy, preserving every physical coordinate. -/
def completedUpperReadoutIntoCompatibleHost :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    WorkingCollar.Completion
      (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b →
        F.CompatibleHostSource (closedBall F.outerBallCenter (L+b)) Hplus Hminus := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  intro z
  exact DoubledCompactSource.left _ _ _
    ⟨(F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b z,by
      apply F.halfReadout_buffer_subset_compatibleHostPiece ha hL.le hb hbr hplus
      change _ ∈ cthickening b
        (F.smoothedUpperComplement i (closedBall F.outerBallCenter L) (2*a) (by positivity))
      rw [← F.smoothedUpperReadoutPoint_completedMap_range i htame hΓ ha haR hL hdepth hcover hmargin hb hbr]
      exact ⟨z,rfl⟩⟩

@[simp] theorem completedUpperReadoutIntoCompatibleHost_physical :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ∀ z, F.compatibleHostPhysical (closedBall F.outerBallCenter (L+b)) Hplus Hminus
      (F.completedUpperReadoutIntoCompatibleHost i ha hplus htame hΓ haR hL hdepth hcover hmargin hb hbr z) =
        (F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b z := by
  intros
  rfl

theorem completedUpperReadoutIntoCompatibleHost_isClosedEmbedding :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    IsClosedEmbedding (F.completedUpperReadoutIntoCompatibleHost
      (Hplus := Hplus) (Hminus := Hminus) i ha hplus htame hΓ haR hL hdepth hcover hmargin hb hbr) := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  have hclosed := F.smoothedUpperReadoutPoint_completedMap_isClosedEmbedding
    i htame hΓ ha haR hL hdepth hcover hmargin hb hbr
  have hcont : Continuous (F.completedUpperReadoutIntoCompatibleHost
      (Hplus := Hplus) (Hminus := Hminus) i ha hplus htame hΓ haR hL hdepth hcover hmargin hb hbr) :=
    (DoubledCompactSource.continuous_left _ _ _).comp (hclosed.continuous.subtype_mk _)
  apply hcont.isClosedEmbedding
  intro x y he
  apply hclosed.injective
  exact congrArg (F.compatibleHostPhysical (closedBall F.outerBallCenter (L+b)) Hplus Hminus) he

include hminus in
/-- The entire existing lower readout completion is retained in its labeled
replacement-host copy, preserving every physical coordinate. -/
def completedLowerReadoutIntoCompatibleHost :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    WorkingCollar.Completion
      (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b →
        F.CompatibleHostSource (closedBall F.outerBallCenter (L+b)) Hplus Hminus := by
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  intro z
  exact DoubledCompactSource.right _ _ _
    ⟨(F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b z,by
      apply F.halfReadout_buffer_subset_compatibleHostPiece ha hL.le hb hbr hminus
      change _ ∈ cthickening b
        (F.smoothedLowerComplement i (closedBall F.outerBallCenter L) (2*a) (by positivity))
      rw [← F.smoothedLowerReadoutPoint_completedMap_range i htame hΓ ha haR hL hdepth hcover hmargin hb hbr]
      exact ⟨z,rfl⟩⟩

@[simp] theorem completedLowerReadoutIntoCompatibleHost_physical :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ∀ z, F.compatibleHostPhysical (closedBall F.outerBallCenter (L+b)) Hplus Hminus
      (F.completedLowerReadoutIntoCompatibleHost i ha hminus htame hΓ haR hL hdepth hcover hmargin hb hbr z) =
        (F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b z := by
  intros
  rfl

theorem completedLowerReadoutIntoCompatibleHost_isClosedEmbedding :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    IsClosedEmbedding (F.completedLowerReadoutIntoCompatibleHost
      (Hplus := Hplus) (Hminus := Hminus) i ha hminus htame hΓ haR hL hdepth hcover hmargin hb hbr) := by
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  have hclosed := F.smoothedLowerReadoutPoint_completedMap_isClosedEmbedding
    i htame hΓ ha haR hL hdepth hcover hmargin hb hbr
  have hcont : Continuous (F.completedLowerReadoutIntoCompatibleHost
      (Hplus := Hplus) (Hminus := Hminus) i ha hminus htame hΓ haR hL hdepth hcover hmargin hb hbr) :=
    (DoubledCompactSource.continuous_right _ _ _).comp (hclosed.continuous.subtype_mk _)
  apply hcont.isClosedEmbedding
  intro x y he
  apply hclosed.injective
  exact congrArg (F.compatibleHostPhysical (closedBall F.outerBallCenter (L+b)) Hplus Hminus) he

include ha hplus hminus hcover hmargin hb in
/-- The full original fixed collar, including both endpoints, is shared
in the replacement host with enlarged outer radius. -/
theorem closedOuterCollar_mem_compatibleHostSharedRegion
    (p : ClosedOuterCollar (d := d) a) :
    F.closedOuterCollarPhysical a L p∈
      F.compatibleHostSharedRegion (closedBall F.outerBallCenter (L+b)) Hplus Hminus := by
  have hs := F.closedOuterCollarPhysical_mem_shell ha hcover hmargin p
  apply F.shell_subset_compatibleHostSharedRegion i hplus hminus
    (show 0<2*a by positivity) (by linarith)
  exact ⟨closedBall_subset_closedBall (by linarith) hs.1,hs.2⟩

include ha hplus hminus hcover hmargin hb in
/-- A genuine outer collar point witnesses nonemptiness of the shared
region; it is not an additional gluing assumption for the actual host. -/
theorem compatibleHostSharedRegion_nonempty :
    (F.compatibleHostSharedRegion (closedBall F.outerBallCenter (L+b)) Hplus Hminus).Nonempty := by
  let p : ClosedOuterCollar (d := d) a :=
    (⟨EuclideanSpace.single i 1,by simp⟩,⟨0,le_rfl,by positivity⟩)
  exact ⟨_,F.closedOuterCollar_mem_compatibleHostSharedRegion i ha hplus hminus hcover hmargin hb p⟩

/-- Equality at a genuinely shared point identifies the two completed
source occurrences without assuming the physical map is globally injective. -/
theorem completedCompatibleReadouts_eq_of_shared :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ∀ (u : WorkingCollar.Completion
        (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b)
      (v : WorkingCollar.Completion
        (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b),
      (F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b u =
        (F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b v →
      (F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b u ∈
        F.compatibleHostSharedRegion (closedBall F.outerBallCenter (L+b)) Hplus Hminus →
      F.completedUpperReadoutIntoCompatibleHost i ha hplus htame hΓ haR hL hdepth hcover hmargin hb hbr u =
        F.completedLowerReadoutIntoCompatibleHost i ha hminus htame hΓ haR hL hdepth hcover hmargin hb hbr v := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  intro u v he hG
  exact DoubledCompactSource.left_eq_right_of_mem_shared _ _ he hG

/-- The whole existing closed fixed collar has one source occurrence in
the replacement host, including the original/completion seam. -/
theorem completedCompatibleReadoutClosedCollar_eq (p : ClosedOuterCollar (d := d) a) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    F.completedUpperReadoutIntoCompatibleHost i ha hplus htame hΓ haR hL hdepth hcover hmargin hb hbr
      (WorkingCollar.original
        (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b
        (F.upperReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth p)) =
    F.completedLowerReadoutIntoCompatibleHost i ha hminus htame hΓ haR hL hdepth hcover hmargin hb hbr
      (WorkingCollar.original
        (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b
        (F.lowerReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth p)) := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  apply F.completedCompatibleReadouts_eq_of_shared i ha hplus hminus htame hΓ haR hL hdepth hcover hmargin hb hbr
  · simp only [TameParameterSpace.Point.completedMap_original,
      smoothedUpperReadoutPoint_map,smoothedLowerReadoutPoint_map,
      upperReadoutClosedCollar_val,lowerReadoutClosedCollar_val]
  · simpa only [TameParameterSpace.Point.completedMap_original,
      smoothedUpperReadoutPoint_map,upperReadoutClosedCollar_val,closedOuterCollarPhysical] using
      F.closedOuterCollar_mem_compatibleHostSharedRegion i ha hplus hminus hcover hmargin hb p

end ActualReadouts
end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleHostPiece,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleHostSharedRegion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.CompatibleHostSource,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleHostPhysical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isClosed_compatibleHostSharedRegion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.halfReadout_buffer_subset_compatibleHostPiece,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lower_readout_subset_compatibleHostPiece,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upper_readout_subset_compatibleHostPiece,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.shell_subset_compatibleHostSharedRegion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.surrounding_subset_compatibleHostSharedRegion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_C_disjoint_compatibleHostSharedRegion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_distinct_compatible_copies_of_mem_C,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patch_subset_interior_of_inner_trapping,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatible_overlap_disjoint_frontier,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleHostPhysical_isLocallyInjective_of_inner_trapping,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedUpperReadoutIntoCompatibleHost,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedUpperReadoutIntoCompatibleHost_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedUpperReadoutIntoCompatibleHost_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedLowerReadoutIntoCompatibleHost,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedLowerReadoutIntoCompatibleHost_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedLowerReadoutIntoCompatibleHost_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.closedOuterCollar_mem_compatibleHostSharedRegion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleHostSharedRegion_nonempty,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedCompatibleReadouts_eq_of_shared,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedCompatibleReadoutClosedCollar_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
