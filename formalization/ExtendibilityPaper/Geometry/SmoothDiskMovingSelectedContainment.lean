import ExtendibilityPaper.Geometry.SmoothDiskSelectedReadoutWindow
import ExtendibilityPaper.Geometry.SmoothDiskMovingCompletedEmbeddings
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleMovingSystem

/-! # Selected moving readouts lie in the original host

The fixed outer boundary contributes no added selected witness. Every other
boundary label belongs to the actual inner hole, inside the buffered outer
ball. A motion fixed outside the disk preserves that ball, and the unit
normal estimate keeps the selected exterior strip inside the original
window. The literal inverse-motion/clamp inclusion therefore has depth zero.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open WorkingCollar
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

section Patch
variable {S : Set (Ambient d)} (hS : IsCompact S) (hne : S.Nonempty)
  (hSI : S ⊆ F.image) {R a L depth : ℝ}
  (hreach : HasReach S R) (ha : 0<a) (haR : a≤R/4)
  (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))

/-- The selected physical witness of any actual moving patch Point stays in
its original window. Its chosen unit normal need not be identified with a
particular transported normal. The bound concerns the witness width, not
the possibly larger bookkeeping completion width. -/
theorem movingPatchReadout_selected_image_subset_window
    (e : Ambient d≃ₘ[ℝ] Ambient d) (hfix : ∀x,x∉F.image→e x=x)
    (β : ℝ) {w : ℝ} (hw : w≤depth) :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    ∀ {ρ : ℝ} (p : TameParameterSpace.Point
      (F.patchReadoutImmersion hS hne hSI hreach ha haR hL hdepth hcover).boundary ρ),
      (∀x,p.f.map x=e x.val) →
      p.completedMap β '' selectedWitnessRegion
        (F.patchReadoutImmersion hS hne hSI hreach ha haR hL hdepth hcover).boundary
        β (F.patchReadoutFixed S a ha L) w ⊆ closedBall F.outerBallCenter L := by
  letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  intro ρ p hmap
  have hinner : F.image⊆ball F.outerBallCenter (L-depth) :=
    (self_subset_thickening (by positivity : 0<2*a) _).trans hcover
  have houter : F.image⊆closedBall F.outerBallCenter L :=
    hinner.trans ((ball_subset_ball (by linarith)).trans ball_subset_closedBall)
  apply p.completedMap_selectedWitness_subset_closedBall β (F.patchReadoutFixed S a ha L)
    w F.outerBallCenter L
  · rintro _ ⟨x,rfl⟩
    rw [hmap]
    apply (CompactMotion.mem_iff_of_fixed_outside e.toEquiv hfix houter x.val).mpr
    have hx := x.property
    change x.val∈{z | SmoothHoledBall.definingFunction (patchReadoutFunction S a ha)
      (2*a/4) F.outerBallCenter L z≤0} at hx
    rw [F.patchReadout_sublevel_eq_complement hS hne hSI hreach ha haR hL hdepth hcover] at hx
    exact hx.1
  · intro n hn
    rw [hmap]
    change e n.val∈closedBall F.outerBallCenter (L-w)
    have hz := n.property
    change n.val∈{z | SmoothHoledBall.definingFunction (patchReadoutFunction S a ha)
      (2*a/4) F.outerBallCenter L z=0} at hz
    rw [SmoothHoledBall.zero_level_eq hL] at hz
    have hi : patchReadoutFunction S a ha n.val=2*a/4 := hz.resolve_right hn
    have hball := F.patchReadout_hole_subset_bufferedBall hS hne hSI ha hcover hi.le
    have hmoved := (CompactMotion.mem_iff_of_fixed_outside e.toEquiv hfix hinner n.val).mpr hball
    exact ball_subset_closedBall ((ball_subset_ball (by linarith)) hmoved)
end Patch

section ActualReadouts
variable (i : Fin d) {R a L depth : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/4) (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))

/-- Actual moving upper readout selected witness in the unchanged round window. -/
theorem movingUpperReadout_selected_image_subset_window
    (e : Ambient d≃ₘ[ℝ] Ambient d) (hfix : ∀x,x∉F.image→e x=x)
    (β : ℝ) {w : ℝ} (hw : w≤depth) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ∀ {ρ : ℝ} (p : TameParameterSpace.Point
      (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary ρ),
      (∀x,p.f.map x=e x.val) →
      p.completedMap β '' selectedWitnessRegion
        (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary
        β (F.smoothedUpperReadoutFixed (L:=L) i ha) w ⊆ closedBall F.outerBallCenter L :=
  F.movingPatchReadout_selected_image_subset_window (F.isCompact_upperPatch i)
    (F.upperPatch_nonempty i) (F.upperPatch_subset_image i)
    (F.upperPatch_hasReach i htame hΓ) ha haR hL hdepth hcover e hfix β hw

/-- Actual moving lower readout selected witness in the unchanged round window. -/
theorem movingLowerReadout_selected_image_subset_window
    (e : Ambient d≃ₘ[ℝ] Ambient d) (hfix : ∀x,x∉F.image→e x=x)
    (β : ℝ) {w : ℝ} (hw : w≤depth) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ∀ {ρ : ℝ} (p : TameParameterSpace.Point
      (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary ρ),
      (∀x,p.f.map x=e x.val) →
      p.completedMap β '' selectedWitnessRegion
        (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary
        β (F.smoothedLowerReadoutFixed (L:=L) i ha) w ⊆ closedBall F.outerBallCenter L :=
  F.movingPatchReadout_selected_image_subset_window (F.isCompact_lowerPatch i)
    (F.lowerPatch_nonempty i) (F.lowerPatch_subset_image i)
    (F.lowerPatch_hasReach i htame hΓ) ha haR hL hdepth hcover e hfix β hw
end ActualReadouts

section Host
variable (i : Fin d) {R a L depth b : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/4) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)
include ha haR in
private theorem movingSelected_half_bound : a≤R/2 := by linarith
local notation "ha₂" => movingSelected_half_bound ha haR
local notation "fH" => F.regularCompatibleHostImmersion i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
variable {Z : Type*}

/-- Inside the original physical window the actual upper copied completion
has zero clamped depth, hence belongs to the original host source. -/
theorem movingUpperCompletedIntoHostCompletion_mem_visible
    (e : Ambient d≃ₘ[ℝ] Ambient d) (hfix : ∀x,x∉F.image→e x=x)
    (physical : Z→Ambient d)
    (hmem : ∀z,e.symm (physical z)∈compatibleHostPiece
      (closedBall F.outerBallCenter (L+b)) (F.regularCompatibleUpperHole i (a/4) (by positivity)))
    (z : Z) (hz : physical z∈closedBall F.outerBallCenter L) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    F.movingUpperCompletedIntoHostCompletion i ha htame hΓ haR hL hcover hmargin hb
      e physical hmem z ∈ visibleRegion (fH).boundary b := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  have houter : F.image⊆closedBall F.outerBallCenter L :=
    (self_subset_thickening (by positivity : 0<2*a) _).trans
      (hcover.trans ((ball_subset_ball (by linarith)).trans ball_subset_closedBall))
  have hpull : e.symm (physical z)∈closedBall F.outerBallCenter L := by
    apply (CompactMotion.mem_iff_of_fixed_outside e.toEquiv hfix houter (e.symm (physical z))).mp
    change e (e.symm (physical z))∈closedBall F.outerBallCenter L
    simpa only [e.apply_symm_apply] using hz
  apply (mem_visibleRegion (fH).boundary b _).mpr
  change min 0 (L+0-dist (e.symm (physical z)) F.outerBallCenter)=0
  apply min_eq_left
  have hdist : dist (e.symm (physical z)) F.outerBallCenter≤L := hpull
  linarith

/-- Inside the original physical window the actual lower copied completion
has zero clamped depth, hence belongs to the original host source. -/
theorem movingLowerCompletedIntoHostCompletion_mem_visible
    (e : Ambient d≃ₘ[ℝ] Ambient d) (hfix : ∀x,x∉F.image→e x=x)
    (physical : Z→Ambient d)
    (hmem : ∀z,e.symm (physical z)∈compatibleHostPiece
      (closedBall F.outerBallCenter (L+b)) (F.regularCompatibleLowerHole i (a/4) (by positivity)))
    (z : Z) (hz : physical z∈closedBall F.outerBallCenter L) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    F.movingLowerCompletedIntoHostCompletion i ha htame hΓ haR hL hcover hmargin hb
      e physical hmem z ∈ visibleRegion (fH).boundary b := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  have houter : F.image⊆closedBall F.outerBallCenter L :=
    (self_subset_thickening (by positivity : 0<2*a) _).trans
      (hcover.trans ((ball_subset_ball (by linarith)).trans ball_subset_closedBall))
  have hpull : e.symm (physical z)∈closedBall F.outerBallCenter L := by
    apply (CompactMotion.mem_iff_of_fixed_outside e.toEquiv hfix houter (e.symm (physical z))).mp
    change e (e.symm (physical z))∈closedBall F.outerBallCenter L
    simpa only [e.apply_symm_apply] using hz
  apply (mem_visibleRegion (fH).boundary b _).mpr
  change min 0 (L+0-dist (e.symm (physical z)) F.outerBallCenter)=0
  apply min_eq_left
  have hdist : dist (e.symm (physical z)) F.outerBallCenter≤L := hpull
  linarith

variable (hdepth : 0≤depth)

/-- The selected moving upper witness is sent into the actual visible host,
with the native source occurrence retained. Carrier membership is the
previously proved whole-completion containment; visibility is derived here. -/
theorem movingUpperReadout_selected_intoHost_visible
    (e : Ambient d≃ₘ[ℝ] Ambient d) (hfix : ∀x,x∉F.image→e x=x)
    (β : ℝ) {w : ℝ} (hw : w≤depth) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ∀ {ρ : ℝ} (p : TameParameterSpace.Point
      (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary ρ),
      (∀x,p.f.map x=e x.val) →
      ∀ hmem : ∀z,e.symm (p.completedMap β z)∈compatibleHostPiece
        (closedBall F.outerBallCenter (L+b)) (F.regularCompatibleUpperHole i (a/4) (by positivity)),
      (F.movingUpperCompletedIntoHostCompletion i ha htame hΓ haR hL hcover hmargin hb
        e (p.completedMap β) hmem) '' selectedWitnessRegion
          (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary
          β (F.smoothedUpperReadoutFixed (L:=L) i ha) w ⊆ visibleRegion (fH).boundary b := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  intro ρ p hmap hmem
  rintro _ ⟨z,hz,rfl⟩
  exact F.movingUpperCompletedIntoHostCompletion_mem_visible i htame hΓ ha haR hL
    hcover hmargin hb e hfix (p.completedMap β) hmem z
    (F.movingUpperReadout_selected_image_subset_window i htame hΓ ha haR hL hdepth
      hcover e hfix β hw p hmap ⟨z,hz,rfl⟩)

/-- The selected moving lower witness is sent into the actual visible host,
with the native source occurrence retained. Carrier membership is the
previously proved whole-completion containment; visibility is derived here. -/
theorem movingLowerReadout_selected_intoHost_visible
    (e : Ambient d≃ₘ[ℝ] Ambient d) (hfix : ∀x,x∉F.image→e x=x)
    (β : ℝ) {w : ℝ} (hw : w≤depth) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ∀ {ρ : ℝ} (p : TameParameterSpace.Point
      (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary ρ),
      (∀x,p.f.map x=e x.val) →
      ∀ hmem : ∀z,e.symm (p.completedMap β z)∈compatibleHostPiece
        (closedBall F.outerBallCenter (L+b)) (F.regularCompatibleLowerHole i (a/4) (by positivity)),
      (F.movingLowerCompletedIntoHostCompletion i ha htame hΓ haR hL hcover hmargin hb
        e (p.completedMap β) hmem) '' selectedWitnessRegion
          (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary
          β (F.smoothedLowerReadoutFixed (L:=L) i ha) w ⊆ visibleRegion (fH).boundary b := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  intro ρ p hmap hmem
  rintro _ ⟨z,hz,rfl⟩
  exact F.movingLowerCompletedIntoHostCompletion_mem_visible i htame hΓ ha haR hL
    hcover hmargin hb e hfix (p.completedMap β) hmem z
    (F.movingLowerReadout_selected_image_subset_window i htame hΓ ha haR hL hdepth
      hcover e hfix β hw p hmap ⟨z,hz,rfl⟩)
end Host

section MovingSystem
variable (i : Fin d) {R a L depth : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/4) (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth)
local notation "ha₂" => movingSelected_half_bound ha haR
local notation "IH" => F.regularCompatibleHostImmersion i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
local notation "IU" => F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover
local notation "IL" => F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover
local notation "H" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+0)) a ha
local notation "YU" => F.SmoothedUpperReadoutSource i a ha L
local notation "YL" => F.SmoothedLowerReadoutSource i a ha L
variable (p q : ℝ→Ambient d≃ₘ[ℝ] Ambient d)
  (hp : ∀t x,x∉F.image→p t x=x) (hq : ∀t x,x∉F.image→q t x=x)
  (hps : ContDiff ℝ ∞ (fun z:ℝ×Ambient d=>p z.1 z.2))
  (hqs : ContDiff ℝ ∞ (fun z:ℝ×Ambient d=>q z.1 z.2))
  (S : F.RegularCompatibleMovingSystem i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs)

/-- In the constructed synchronized family, both the physical window and
actual visible-host containment hold for every selected upper witness. -/
theorem movingSystemUpperLift_selected_containment (t : unitInterval) {w : ℝ} (hw : w≤depth) :
  letI : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  letI : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  ((S.upper t).completedMap (S.radius/2) '' selectedWitnessRegion (IU).boundary
      (S.radius/2) (F.smoothedUpperReadoutFixed (L:=L) i ha) w ⊆ closedBall F.outerBallCenter L) ∧
    ((F.movingSystemUpperLift i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs S t) ''
      selectedWitnessRegion (IU).boundary (S.radius/2) (F.smoothedUpperReadoutFixed (L:=L) i ha) w ⊆
        visibleRegion (IH).boundary (S.radius/2)) := by
  letI : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  letI : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  have hmap : ∀x,(S.upper t).f.map x=p t.val x.val := by
    intro x
    rw [S.upper_f t]
    rfl
  constructor
  · exact F.movingUpperReadout_selected_image_subset_window i htame hΓ ha haR hL hdepth
      hcover (p t.val) (hp t.val) (S.radius/2) hw (S.upper t) hmap
  · exact F.movingUpperReadout_selected_intoHost_visible i htame hΓ ha haR hL hcover
      hmargin (half_pos S.positive).le hdepth (p t.val) (hp t.val)
      (S.radius/2) hw (S.upper t) hmap (S.upper_contained t)

/-- In the constructed synchronized family, both the physical window and
actual visible-host containment hold for every selected lower witness. -/
theorem movingSystemLowerLift_selected_containment (t : unitInterval) {w : ℝ} (hw : w≤depth) :
  letI : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  letI : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  ((S.lower t).completedMap (S.radius/2) '' selectedWitnessRegion (IL).boundary
      (S.radius/2) (F.smoothedLowerReadoutFixed (L:=L) i ha) w ⊆ closedBall F.outerBallCenter L) ∧
    ((F.movingSystemLowerLift i htame hΓ ha haR hL hdepth hcover hmargin p q hp hq hps hqs S t) ''
      selectedWitnessRegion (IL).boundary (S.radius/2) (F.smoothedLowerReadoutFixed (L:=L) i ha) w ⊆
        visibleRegion (IH).boundary (S.radius/2)) := by
  letI : ChartedSpace (EuclideanHalfSpace d) H :=
    F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : ChartedSpace (EuclideanHalfSpace d) YU :=
    F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (EuclideanHalfSpace d) YL :=
    F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ H :=
    F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) :=
    F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI : IsManifold (𝓡∂ d) ∞ YU :=
    F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
    F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡∂ d) ∞ YL :=
    F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
    F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  letI : CompactSpace YU := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI : CompactSpace YL := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  have hmap : ∀x,(S.lower t).f.map x=q t.val x.val := by
    intro x
    rw [S.lower_f t]
    rfl
  constructor
  · exact F.movingLowerReadout_selected_image_subset_window i htame hΓ ha haR hL hdepth
      hcover (q t.val) (hq t.val) (S.radius/2) hw (S.lower t) hmap
  · exact F.movingLowerReadout_selected_intoHost_visible i htame hΓ ha haR hL hcover
      hmargin (half_pos S.positive).le hdepth (q t.val) (hq t.val)
      (S.radius/2) hw (S.lower t) hmap (S.lower_contained t)
end MovingSystem

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingPatchReadout_selected_image_subset_window,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingUpperReadout_selected_image_subset_window,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingUpperCompletedIntoHostCompletion_mem_visible,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingUpperReadout_selected_intoHost_visible,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingSystemUpperLift_selected_containment,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingLowerReadout_selected_image_subset_window,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingLowerCompletedIntoHostCompletion_mem_visible,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingLowerReadout_selected_intoHost_visible,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingSystemLowerLift_selected_containment] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
