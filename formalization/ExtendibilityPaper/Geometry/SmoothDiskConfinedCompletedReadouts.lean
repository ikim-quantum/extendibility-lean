import ExtendibilityPaper.Geometry.TameConfinedReadoutCompletion
import ExtendibilityPaper.Geometry.SmoothDiskReadoutConfinedPlacement
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostOuterEnlargement
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleCompletedReadouts

/-!
# Actual completed native readouts during confined dilation

The radial completion map uses only original host points and the actual
outer boundary. Native hole boundaries lie in the fixed compact core,
independently of the chosen outer radius. These geometric facts discharge
the completion-transfer conditions at the enlarged native enclosure.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F:SmoothDiskEmbedding d) (i:Fin d)

section Host
variable {R a L depth b w:ℝ} (htame:F.IsTameBoundary R)
  (hΓ:HasReach (F.equator i) R) (ha:0<a) (haR:a≤R/2) (hL:0<L)
  (hcover:thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin:a/256≤depth) (hb:0≤b)
local notation "f" => F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb
local notation "pt" => F.regularCompatibleHostPoint i htame hΓ ha haR hL hcover hmargin hb
local notation "outer" => F.regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin hb
local notation "Q" => regularCompatibleTameRadius d a
local notation "M₊" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b+w)) a ha
local notation "P" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b+w)) a ha

/-- No inner attached collar occurs in the radial-clamp image. -/
theorem regularCompatibleHostIntoCompletion_outer_range (hw:0≤w) (x:M₊) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    let z := F.regularCompatibleHostIntoCompletion i htame hΓ ha haR hL hcover hmargin hb hw x
    z.val.2=0 ∨ z.val.1∈(f).boundary.inclusion '' outer := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  have hpos : 0<L+b := by linarith
  have hc : thickening (2*a) F.image⊆ball F.outerBallCenter (L+b) :=
    hcover.trans (ball_subset_ball (by linarith))
  by_cases hx:dist (P x) F.outerBallCenter≤L+b
  · left
    exact min_eq_left (by linarith)
  · right
    let z:sphere F.outerBallCenter (L+b) :=
      ⟨radialBallClamp F.outerBallCenter (L+b) (P x),
        radialBallClamp_mem_sphere F.outerBallCenter hpos (le_of_not_ge hx)⟩
    refine ⟨F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb z,?_,?_⟩
    · change dist (radialBallClamp F.outerBallCenter (L+b) (P x)) F.outerBallCenter=L+b
      exact z.property
    · exact (F.regularCompatibleHostClampLift_eq_outerOccurrence i ha hpos hc
        (by linarith) x (le_of_not_ge hx)).symm

/-- Every nonouter native boundary occurrence lies in the fixed disk buffer,
with a bound independent of the outer sphere. -/
theorem regularCompatibleHostBoundary_nonouter_mem_buffer
    (n:F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb)
    (hn:n∉outer) : F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha n.val∈cthickening (2*a) F.image := by
  have hpos:0<L+b := by linarith
  by_cases hh:0≤n.val.val.2
  · have hz := F.regularCompatibleHostBoundary_left_zero_of_nonneg i htame hΓ ha haR hL hcover hmargin hb n hh
    change F.regularCompatibleHostPhysical i _ a ha n.val∈{z|SmoothHoledBall.definingFunction
      (F.regularCompatibleUpperFunction i (a/4) (by positivity)) (a/4) F.outerBallCenter (L+b) z=0} at hz
    rw [SmoothHoledBall.zero_level_eq hpos] at hz
    rcases hz with hz|hz
    · have ht := F.regularCompatibleQuarterUpperHole_subset_three_eighths i ha hz.le
      exact thickening_subset_cthickening _ _
        ((thickening_mono (by linarith:3*a/8≤2*a) F.image)
          ((thickening_subset_of_subset _ (F.upperPatch_subset_image i)) ht))
    · exact False.elim (hn hz)
  · have hz := F.regularCompatibleHostBoundary_right_zero_of_nonpos i htame hΓ ha haR hL hcover hmargin hb n (le_of_not_ge hh)
    change F.regularCompatibleHostPhysical i _ a ha n.val∈{z|SmoothHoledBall.definingFunction
      (F.regularCompatibleLowerFunction i (a/4) (by positivity)) (a/4) F.outerBallCenter (L+b) z=0} at hz
    rw [SmoothHoledBall.zero_level_eq hpos] at hz
    rcases hz with hz|hz
    · have ht := F.regularCompatibleQuarterLowerHole_subset_three_eighths i ha hz.le
      exact thickening_subset_cthickening _ _
        ((thickening_mono (by linarith:3*a/8≤2*a) F.image)
          ((thickening_subset_of_subset _ (F.lowerPatch_subset_image i)) ht))
    · exact False.elim (hn hz)

/-- Core placement for the native host depends on the actual fixed hole
buffer, not on its potentially much larger outer enclosure. -/
theorem regularCompatibleHostPoint_confinedCollarPlacement_of_buffer {A s:ℝ}
    (hcore:cthickening (2*a) F.image⊆ball F.outerBallCenter (A-Q))
    (hgap:2*(s*A)<L+b-Q) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (pt).ConfinedCollarPlacement (outer)ᶜ F.outerBallCenter A s := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  intro n t ht htQ
  constructor
  · intro hn
    have hdist := hcore (F.regularCompatibleHostBoundary_nonouter_mem_buffer i htame hΓ ha haR hL hcover hmargin hb n hn)
    have hoff := CompactFamilyDilationPlacement.offset_dist_le F.outerBallCenter
      ((pt).f.boundaryMap n) (u := -t) (r := Q) (v := (pt).normal.map n)
      (by simpa only [abs_neg,abs_of_nonneg ht] using htQ) ((pt).normal.norm_one n).le
    rw [neg_smul,←sub_eq_add_neg] at hoff
    change dist ((pt).f.boundaryMap n) F.outerBallCenter<A-Q at hdist
    linarith
  · intro hn
    have hnouter:n∈outer := by simpa only [mem_compl_iff,not_not] using hn
    have hd := F.regularCompatibleHostOuterPhysical_dist i htame hΓ ha haR hL hcover hmargin hb
      (⟨n,hnouter⟩,⟨t,ht,htQ⟩)
    change dist ((pt).f.boundaryMap n-t • (pt).normal.map n) F.outerBallCenter=L+b-t at hd
    rw [hd]
    linarith

/-- The full outer completion is separated from the transition annulus by
the same buffer and gap used for the inward Q collar. -/
theorem regularCompatibleHostPoint_confinedOuterPlacement {A s:ℝ}
    (hcore:cthickening (2*a) F.image⊆ball F.outerBallCenter (A-Q))
    (hgap:2*(s*A)<L+b-Q) (hwQ:w≤Q) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (pt).ConfinedOuterPlacement (outer)ᶜ F.outerBallCenter A s w := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  apply TameParameterSpace.Point.confinedOuterPlacement_of_boundary_clearance
  · intro n hn
    have hd := hcore (F.regularCompatibleHostBoundary_nonouter_mem_buffer i htame hΓ ha haR hL hcover hmargin hb n hn)
    change dist ((pt).f.map ((f).boundary.inclusion n)) F.outerBallCenter<A-Q at hd
    linarith
  · intro n hn
    have hnouter:n∈outer := by simpa only [mem_compl_iff,not_not] using hn
    change dist ((pt).f.map ((f).boundary.inclusion n)) F.outerBallCenter=L+b at hnouter
    rw [hnouter]
    linarith
end Host


section Patch
variable {S:Set (Ambient d)} (hS:IsCompact S) (hne:S.Nonempty)
  (hSI:S⊆F.image) {R a L depth Q w:ℝ} (hreach:HasReach S R)
  (ha:0<a) (haR:a≤R/4) (hL:0<L) (hdepth:0≤depth)
  (hcover:thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin:a/256≤depth) (hQ:0<Q) (hQa:Q≤a/512)
local notation "ref" => F.patchReadoutReferenceAtScale hS hne hSI hreach ha haR hL hdepth hcover hmargin hQ hQa

/-- The actual half-scale readout has outward clearance as well as inward
placement; no completion-image condition is supplied. -/
theorem patchReadoutReferenceAtScale_confinedOuterPlacement {A s:ℝ}
    (hcore:cthickening (2*a) F.image⊆ball F.outerBallCenter (A-Q))
    (hgap:2*(s*A)<L-Q) (hwQ:w≤Q) :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    (ref).base.ConfinedOuterPlacement (F.patchReadoutFixed S a ha L)ᶜ F.outerBallCenter A s w := by
  let := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  let := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  apply TameParameterSpace.Point.confinedOuterPlacement_of_boundary_clearance
  · intro n hn
    have hz:n.val∈{z|SmoothHoledBall.definingFunction
        (patchReadoutFunction S a ha) (2*a/4) F.outerBallCenter L z=0} := n.property
    rw [SmoothHoledBall.zero_level_eq hL] at hz
    have hl:patchReadoutFunction S a ha n.val=2*a/4 := hz.resolve_right hn
    have htrap := (QuarterNeighborhood.region_trapping hS hne (2*a) (by positivity)).2 hl.le
    have hbuf:n.val∈cthickening (2*a) F.image :=
      cthickening_subset_of_subset (2*a) hSI
        (cthickening_mono (by linarith:2*a/4+2*a/4096≤2*a) S htrap)
    have hh := hcore hbuf
    change dist n.val F.outerBallCenter<A-Q at hh
    change dist n.val F.outerBallCenter+w≤A
    linarith
  · intro n hn
    have ho:n∈F.patchReadoutFixed S a ha L := by
      simpa only [mem_compl_iff,not_not] using hn
    change dist n.val F.outerBallCenter=L at ho
    change 2*(s*A)+w≤dist n.val F.outerBallCenter
    rw [ho]
    linarith
end Patch

section NativeReadouts
variable {R a L depth w:ℝ} (htame:F.IsTameBoundary R) (hΓ:HasReach (F.equator i) R)
  (ha:0<a) (haR:a≤R/4) (hL:0<L) (hdepth:0≤depth)
  (hcover:thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin:a/256≤depth)
private theorem confined_half_bound (ha:0<a) (haR:a≤R/4) : a≤R/2 := by linarith
local notation "ha₂" => confined_half_bound ha haR
local notation "host" => F.regularCompatibleHostPoint i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
local notation "fhost" => F.regularCompatibleHostImmersion i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
local notation "outer" => F.regularCompatibleHostOuterComponent i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
local notation "Q" => regularCompatibleTameRadius d a

/-- The entire upper native completed readout uses only the original
host and the fixed outer boundary strip. -/
theorem completedUpperReadoutIntoHostCompletion_outer_range
    (hw:0≤w) (hwr:w<a/512) (z) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    let v := F.completedUpperReadoutIntoHostCompletion i htame hΓ ha haR hL hdepth hcover hmargin hw hwr z
    v.val.2=0 ∨ v.val.1∈(fhost).boundary.inclusion '' outer := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let x := F.completedUpperReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hmargin hw hwr z
  exact F.regularCompatibleHostIntoCompletion_outer_range i htame hΓ ha ha₂ hL hcover hmargin
    (b:=0) le_rfl hw ⟨x.val,by simpa only [add_zero] using x.property⟩

/-- Outward placement is a consequence of the actual hole buffer and
outer-sphere gap, at the same common radius as the host. -/
theorem smoothedUpperReadoutReferenceCommonScale_confinedOuterPlacement {A s:ℝ}
    (hcore:cthickening (2*a) F.image⊆ball F.outerBallCenter (A-Q))
    (hgap:2*(s*A)<L-Q) (hwQ:w≤Q) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).base.ConfinedOuterPlacement
      (F.smoothedUpperReadoutFixed i ha)ᶜ F.outerBallCenter A s w := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact F.patchReadoutReferenceAtScale_confinedOuterPlacement
    (F.isCompact_upperPatch i) (F.upperPatch_nonempty i) (F.upperPatch_subset_image i)
    (F.upperPatch_hasReach i htame hΓ) ha haR hL hdepth hcover hmargin
    (regularCompatibleTameRadius_pos d ha) (regularCompatibleTameRadius_le_readoutScale d ha.le)
    hcore hgap hwQ

/-- The entire lower native completed readout uses only the original
host and the fixed outer boundary strip. -/
theorem completedLowerReadoutIntoHostCompletion_outer_range
    (hw:0≤w) (hwr:w<a/512) (z) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    let v := F.completedLowerReadoutIntoHostCompletion i htame hΓ ha haR hL hdepth hcover hmargin hw hwr z
    v.val.2=0 ∨ v.val.1∈(fhost).boundary.inclusion '' outer := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let x := F.completedLowerReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hmargin hw hwr z
  exact F.regularCompatibleHostIntoCompletion_outer_range i htame hΓ ha ha₂ hL hcover hmargin
    (b:=0) le_rfl hw ⟨x.val,by simpa only [add_zero] using x.property⟩

/-- Outward placement is a consequence of the actual hole buffer and
outer-sphere gap, at the same common radius as the host. -/
theorem smoothedLowerReadoutReferenceCommonScale_confinedOuterPlacement {A s:ℝ}
    (hcore:cthickening (2*a) F.image⊆ball F.outerBallCenter (A-Q))
    (hgap:2*(s*A)<L-Q) (hwQ:w≤Q) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).base.ConfinedOuterPlacement
      (F.smoothedLowerReadoutFixed i ha)ᶜ F.outerBallCenter A s w := by
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact F.patchReadoutReferenceAtScale_confinedOuterPlacement
    (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i) (F.lowerPatch_subset_image i)
    (F.lowerPatch_hasReach i htame hΓ) ha haR hL hdepth hcover hmargin
    (regularCompatibleTameRadius_pos d ha) (regularCompatibleTameRadius_le_readoutScale d ha.le)
    hcore hgap hwQ


variable {A s:ℝ} (hA:0<A) (hs:1≤s)
  (hcore:cthickening (2*a) F.image⊆ball F.outerBallCenter (A-Q))
  (hgap:2*(s*A)<L-Q)

/-- The literal confined-stage host at the specified native outer enclosure. -/
def confinedNativeHostPoint
    (hcore:cthickening (2*a) F.image⊆ball F.outerBallCenter (A-Q))
    (hgap:2*(s*A)<L-Q) (u:ℝ) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    TameParameterSpace.Point (fhost).boundary Q := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  exact (host).confinedDilationAt (outer)ᶜ F.outerBallCenter hA hs (F.regularCompatibleHostPoint_confinedCollarPlacement_of_buffer
    i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl hcore (by simpa only [add_zero] using hgap)) (F.isClopen_regularCompatibleHostOuterComponent
    i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl).compl u

/-- Actual readout point after the same confined ambient diffeomorphism. -/
def confinedNativeUpperReadoutPoint
    (hcore:cthickening (2*a) F.image⊆ball F.outerBallCenter (A-Q))
    (hgap:2*(s*A)<L-Q) (u:ℝ) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    TameParameterSpace.Point (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary Q := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact (F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).base.confinedDilationAt (F.smoothedUpperReadoutFixed i ha)ᶜ F.outerBallCenter hA hs
    (F.smoothedUpperReadoutReferenceCommonScale_confinedCollarPlacement
      i htame hΓ ha haR hL hdepth hcover hmargin hcore hgap)
    (F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).fixed_clopen.compl u

/-- The complete native upper readout, with all exterior points retained. -/
def confinedUpperCompletedReadout (hw:0≤w) (hwr:w<a/512) (u:ℝ) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    WorkingCollar.Completion (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary w→WorkingCollar.Completion (fhost).boundary w := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact WorkingCollar.confinedReadoutIntoCompletion
    (F.completedUpperReadoutIntoHostCompletion i htame hΓ ha haR hL hdepth hcover hmargin hw hwr)
    (F.smoothedUpperReadoutFixed i ha)ᶜ (ConfinedDilation.one_le_expansion hs u)

theorem confinedUpperCompletedReadout_isClosedEmbedding (hw:0≤w) (hwr:w<a/512) (u:ℝ) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    IsClosedEmbedding (F.confinedUpperCompletedReadout i htame hΓ ha haR hL hdepth hcover hmargin hs hw hwr u) := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  exact WorkingCollar.confinedReadoutIntoCompletion_isClosedEmbedding
    (F.completedUpperReadoutIntoHostCompletion i htame hΓ ha haR hL hdepth hcover hmargin hw hwr)
    (F.completedUpperReadoutIntoHostCompletion_isClosedEmbedding i htame hΓ ha haR hL hdepth hcover hmargin hw hwr)
    (F.smoothedUpperReadoutFixed i ha)ᶜ (F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).fixed_clopen.compl
    (ConfinedDilation.one_le_expansion hs u)

/-- All original source occurrences are unchanged by the completion transfer. -/
theorem confinedUpperCompletedReadout_original (hw:0≤w) (hwr:w<a/512) (u:ℝ)
    (x:F.SmoothedUpperReadoutSource i a ha L) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    F.confinedUpperCompletedReadout i htame hΓ ha haR hL hdepth hcover hmargin hs hw hwr u
      (WorkingCollar.original (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary w x)=
    F.completedUpperReadoutIntoHostCompletion i htame hΓ ha haR hL hdepth hcover hmargin hw hwr (WorkingCollar.original (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary w x) := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact WorkingCollar.confinedReadoutIntoCompletion_original _ _ _ x

/-- Physical compatibility uses the actual constructed host and readout
normals throughout the confined stage. All placement and range obligations
are proved from the fixed buffer and outer gap. -/
theorem confinedUpperCompletedReadout_physical
    (hcore:cthickening (2*a) F.image⊆ball F.outerBallCenter (A-Q))
    (hgap:2*(s*A)<L-Q) (hw:0≤w) (hwr:w<a/512) (hwQ:w≤Q) (u:ℝ) (z) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.confinedNativeHostPoint i htame hΓ ha haR hL hcover hmargin hA hs hcore hgap u).completedMap w
      (F.confinedUpperCompletedReadout i htame hΓ ha haR hL hdepth hcover hmargin hs hw hwr u z)=
    (F.confinedNativeUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin hA hs hcore hgap u).completedMap w z := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  apply TameParameterSpace.Point.confinedReadoutIntoCompletion_physical
    (host) (F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).base
    (outer)ᶜ (F.smoothedUpperReadoutFixed i ha)ᶜ F.outerBallCenter hA hs
    (F.regularCompatibleHostPoint_confinedCollarPlacement_of_buffer
    i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl hcore (by simpa only [add_zero] using hgap)) (F.isClopen_regularCompatibleHostOuterComponent
    i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl).compl
    (F.smoothedUpperReadoutReferenceCommonScale_confinedCollarPlacement
      i htame hΓ ha haR hL hdepth hcover hmargin hcore hgap)
    (F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).fixed_clopen.compl
    (F.regularCompatibleHostPoint_confinedOuterPlacement i htame hΓ ha ha₂ hL hcover hmargin
      (b:=0) le_rfl hcore (by simpa only [add_zero] using hgap) hwQ)
    (F.smoothedUpperReadoutReferenceCommonScale_confinedOuterPlacement
      i htame hΓ ha haR hL hdepth hcover hmargin hcore hgap hwQ)
    (F.completedUpperReadoutIntoHostCompletion i htame hΓ ha haR hL hdepth hcover hmargin hw hwr)
  · intro v
    exact F.completedUpperReadoutIntoHostCompletion_physical i htame hΓ ha haR hL hdepth hcover hmargin hw hwr v
  · intro v
    simpa only [compl_compl] using
      F.completedUpperReadoutIntoHostCompletion_outer_range i htame hΓ ha haR hL hdepth hcover hmargin hw hwr v

/-- Actual readout point after the same confined ambient diffeomorphism. -/
def confinedNativeLowerReadoutPoint
    (hcore:cthickening (2*a) F.image⊆ball F.outerBallCenter (A-Q))
    (hgap:2*(s*A)<L-Q) (u:ℝ) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    TameParameterSpace.Point (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary Q := by
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact (F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).base.confinedDilationAt (F.smoothedLowerReadoutFixed i ha)ᶜ F.outerBallCenter hA hs
    (F.smoothedLowerReadoutReferenceCommonScale_confinedCollarPlacement
      i htame hΓ ha haR hL hdepth hcover hmargin hcore hgap)
    (F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).fixed_clopen.compl u

/-- The complete native lower readout, with all exterior points retained. -/
def confinedLowerCompletedReadout (hw:0≤w) (hwr:w<a/512) (u:ℝ) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    WorkingCollar.Completion (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary w→WorkingCollar.Completion (fhost).boundary w := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact WorkingCollar.confinedReadoutIntoCompletion
    (F.completedLowerReadoutIntoHostCompletion i htame hΓ ha haR hL hdepth hcover hmargin hw hwr)
    (F.smoothedLowerReadoutFixed i ha)ᶜ (ConfinedDilation.one_le_expansion hs u)

theorem confinedLowerCompletedReadout_isClosedEmbedding (hw:0≤w) (hwr:w<a/512) (u:ℝ) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    IsClosedEmbedding (F.confinedLowerCompletedReadout i htame hΓ ha haR hL hdepth hcover hmargin hs hw hwr u) := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  exact WorkingCollar.confinedReadoutIntoCompletion_isClosedEmbedding
    (F.completedLowerReadoutIntoHostCompletion i htame hΓ ha haR hL hdepth hcover hmargin hw hwr)
    (F.completedLowerReadoutIntoHostCompletion_isClosedEmbedding i htame hΓ ha haR hL hdepth hcover hmargin hw hwr)
    (F.smoothedLowerReadoutFixed i ha)ᶜ (F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).fixed_clopen.compl
    (ConfinedDilation.one_le_expansion hs u)

/-- All original source occurrences are unchanged by the completion transfer. -/
theorem confinedLowerCompletedReadout_original (hw:0≤w) (hwr:w<a/512) (u:ℝ)
    (x:F.SmoothedLowerReadoutSource i a ha L) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    F.confinedLowerCompletedReadout i htame hΓ ha haR hL hdepth hcover hmargin hs hw hwr u
      (WorkingCollar.original (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary w x)=
    F.completedLowerReadoutIntoHostCompletion i htame hΓ ha haR hL hdepth hcover hmargin hw hwr (WorkingCollar.original (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary w x) := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact WorkingCollar.confinedReadoutIntoCompletion_original _ _ _ x

/-- Physical compatibility uses the actual constructed host and readout
normals throughout the confined stage. All placement and range obligations
are proved from the fixed buffer and outer gap. -/
theorem confinedLowerCompletedReadout_physical
    (hcore:cthickening (2*a) F.image⊆ball F.outerBallCenter (A-Q))
    (hgap:2*(s*A)<L-Q) (hw:0≤w) (hwr:w<a/512) (hwQ:w≤Q) (u:ℝ) (z) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.confinedNativeHostPoint i htame hΓ ha haR hL hcover hmargin hA hs hcore hgap u).completedMap w
      (F.confinedLowerCompletedReadout i htame hΓ ha haR hL hdepth hcover hmargin hs hw hwr u z)=
    (F.confinedNativeLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin hA hs hcore hgap u).completedMap w z := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  apply TameParameterSpace.Point.confinedReadoutIntoCompletion_physical
    (host) (F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).base
    (outer)ᶜ (F.smoothedLowerReadoutFixed i ha)ᶜ F.outerBallCenter hA hs
    (F.regularCompatibleHostPoint_confinedCollarPlacement_of_buffer
    i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl hcore (by simpa only [add_zero] using hgap)) (F.isClopen_regularCompatibleHostOuterComponent
    i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl).compl
    (F.smoothedLowerReadoutReferenceCommonScale_confinedCollarPlacement
      i htame hΓ ha haR hL hdepth hcover hmargin hcore hgap)
    (F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).fixed_clopen.compl
    (F.regularCompatibleHostPoint_confinedOuterPlacement i htame hΓ ha ha₂ hL hcover hmargin
      (b:=0) le_rfl hcore (by simpa only [add_zero] using hgap) hwQ)
    (F.smoothedLowerReadoutReferenceCommonScale_confinedOuterPlacement
      i htame hΓ ha haR hL hdepth hcover hmargin hcore hgap hwQ)
    (F.completedLowerReadoutIntoHostCompletion i htame hΓ ha haR hL hdepth hcover hmargin hw hwr)
  · intro v
    exact F.completedLowerReadoutIntoHostCompletion_physical i htame hΓ ha haR hL hdepth hcover hmargin hw hwr v
  · intro v
    simpa only [compl_compl] using
      F.completedLowerReadoutIntoHostCompletion_outer_range i htame hΓ ha haR hL hdepth hcover hmargin hw hwr v

end NativeReadouts
end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostIntoCompletion_outer_range,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_nonouter_mem_buffer,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostPoint_confinedCollarPlacement_of_buffer,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostPoint_confinedOuterPlacement,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutReferenceAtScale_confinedOuterPlacement,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedUpperReadoutIntoHostCompletion_outer_range,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperReadoutReferenceCommonScale_confinedOuterPlacement,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedLowerReadoutIntoHostCompletion_outer_range,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerReadoutReferenceCommonScale_confinedOuterPlacement,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.confinedNativeHostPoint,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.confinedNativeUpperReadoutPoint,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.confinedUpperCompletedReadout,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.confinedUpperCompletedReadout_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.confinedUpperCompletedReadout_original,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.confinedUpperCompletedReadout_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.confinedNativeLowerReadoutPoint,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.confinedLowerCompletedReadout,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.confinedLowerCompletedReadout_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.confinedLowerCompletedReadout_original,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.confinedLowerCompletedReadout_physical] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
