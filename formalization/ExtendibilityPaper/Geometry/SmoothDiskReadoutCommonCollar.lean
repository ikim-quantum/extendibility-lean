import ExtendibilityPaper.Geometry.SmoothDiskReadoutTameness

/-!
# The whole common closed outer collar in the actual doubled source

The parameter includes both endpoints of [0,a/512]. Its upper and lower
readout occurrences are equal as points of the doubled source, because
the entire physical collar lies in the shared region. Equality is not
inferred from the generally noninjective physical projection.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- The full closed outer collar, including its inner endpoint. -/
abbrev ClosedOuterCollar (a : ℝ) := RoundBall.Boundary d × Icc (0 : ℝ) (a/512)

/-- Its physical parametrization is the literal inward radial displacement. -/
def closedOuterCollarPhysical (a L : ℝ) (p : ClosedOuterCollar (d := d) a) : Ambient d :=
  F.outerBallCenter + (L-p.2.val) • p.1.val

theorem continuous_closedOuterCollarPhysical (a L : ℝ) :
    Continuous (F.closedOuterCollarPhysical a L) := by
  unfold closedOuterCollarPhysical
  fun_prop

variable {a L depth : ℝ} (ha : 0 < a)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
  (hmargin : a/256 ≤ depth)

include ha hcover hmargin in
/-- Every closed-collar radius is strictly positive, including the inner endpoint. -/
theorem closedOuterCollar_radius_pos (p : ClosedOuterCollar (d := d) a) : 0 < L-p.2.val := by
  have hd := F.patchReadout_depth_lt_radius ha hcover
  have hp := p.2.property.2
  linarith

include ha hcover hmargin in
theorem closedOuterCollarPhysical_dist (p : ClosedOuterCollar (d := d) a) :
    dist (F.closedOuterCollarPhysical a L p) F.outerBallCenter = L-p.2.val := by
  have hn : ‖p.1.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.property
  simp only [closedOuterCollarPhysical,dist_eq_norm,add_sub_cancel_left,norm_smul,hn,mul_one,
    Real.norm_of_nonneg (F.closedOuterCollar_radius_pos ha hcover hmargin p).le]

include ha hcover hmargin in
/-- The whole closed collar stays outside the full physical 2a-neighborhood. -/
theorem closedOuterCollarPhysical_mem_shell (p : ClosedOuterCollar (d := d) a) :
    F.closedOuterCollarPhysical a L p ∈ F.outerBallShell (2*a) L := by
  apply F.outer_band_subset_outerBallShell hcover
  change L-depth ≤ dist (F.closedOuterCollarPhysical a L p) F.outerBallCenter ∧
    dist (F.closedOuterCollarPhysical a L p) F.outerBallCenter ≤ L
  rw [F.closedOuterCollarPhysical_dist ha hcover hmargin p]
  have hp0 := p.2.property.1
  have hp1 := p.2.property.2
  exact ⟨by linarith,by linarith⟩

include ha hcover hmargin in
theorem closedOuterCollarPhysical_injective : Function.Injective (F.closedOuterCollarPhysical a L) := by
  intro p q he
  have ht : p.2 = q.2 := by
    apply Subtype.ext
    have hh := congrArg (fun z => dist z F.outerBallCenter) he
    rw [F.closedOuterCollarPhysical_dist ha hcover hmargin p,
      F.closedOuterCollarPhysical_dist ha hcover hmargin q] at hh
    linarith
  apply Prod.ext ?_ ht
  apply Subtype.ext
  have hs : (L-p.2.val) • p.1.val = (L-p.2.val) • q.1.val := by
    have hh := add_left_cancel he
    simpa only [← ht] using hh
  exact smul_right_injective (M := Ambient d)
    (F.closedOuterCollar_radius_pos ha hcover hmargin p).ne' hs

include ha hcover hmargin in
theorem closedOuterCollarPhysical_isClosedEmbedding :
    IsClosedEmbedding (F.closedOuterCollarPhysical a L) := by
  let : CompactSpace (RoundBall.Boundary d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact (F.continuous_closedOuterCollarPhysical a L).isClosedEmbedding
    (F.closedOuterCollarPhysical_injective ha hcover hmargin)

variable (i : Fin d)

include ha hcover hmargin in
theorem closedOuterCollar_mem_upperReadout (p : ClosedOuterCollar (d := d) a) :
    F.closedOuterCollarPhysical a L p ∈
      F.smoothedUpperComplement i (closedBall F.outerBallCenter L) (2*a) (by positivity) := by
  have hs := F.closedOuterCollarPhysical_mem_shell ha hcover hmargin p
  refine ⟨hs.1,fun hi => hs.2 ?_⟩
  have hh := F.smoothedUpperNeighborhood_subset_half_thickening i (2*a)
    (by positivity) (interior_subset hi)
  exact (thickening_subset_of_subset _ (F.upperPatch_subset_image i))
    ((thickening_mono (by linarith : 2*a/2 ≤ 2*a) _) hh)

include ha hcover hmargin in
theorem closedOuterCollar_mem_lowerReadout (p : ClosedOuterCollar (d := d) a) :
    F.closedOuterCollarPhysical a L p ∈
      F.smoothedLowerComplement i (closedBall F.outerBallCenter L) (2*a) (by positivity) := by
  have hs := F.closedOuterCollarPhysical_mem_shell ha hcover hmargin p
  refine ⟨hs.1,fun hi => hs.2 ?_⟩
  have hh := F.smoothedLowerNeighborhood_subset_half_thickening i (2*a)
    (by positivity) (interior_subset hi)
  exact (thickening_subset_of_subset _ (F.lowerPatch_subset_image i))
    ((thickening_mono (by linarith : 2*a/2 ≤ 2*a) _) hh)

include ha hcover hmargin in
/-- Membership in the actual shared set is established for every closed-collar point. -/
theorem closedOuterCollar_mem_shared (p : ClosedOuterCollar (d := d) a) :
    F.closedOuterCollarPhysical a L p ∈
      F.smoothedSharedRegion i (closedBall F.outerBallCenter L) a ha := by
  have hs := F.closedOuterCollarPhysical_mem_shell ha hcover hmargin p
  apply F.surrounding_subset_smoothedSharedRegion i (closedBall F.outerBallCenter L) a ha
  refine ⟨hs.1,?_⟩
  rw [F.configuration_support_eq_thickening i ha]
  exact fun hx => hs.2 ((thickening_mono (by linarith : a ≤ 2*a) _) hx)

variable {R : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (haR : a ≤ R/4) (hL : 0 < L) (hdepth : 0 ≤ depth)

/-- The actual upper readout source occurrence of a closed-collar parameter. -/
def upperReadoutClosedCollar (p : ClosedOuterCollar (d := d) a) :
    F.SmoothedUpperReadoutSource i a ha L :=
  (F.smoothedUpperReadoutHomeomorph i htame hΓ ha haR hL hdepth hcover).symm
    ⟨F.closedOuterCollarPhysical a L p,F.closedOuterCollar_mem_upperReadout ha hcover hmargin i p⟩

/-- The actual lower readout source occurrence of the same closed-collar parameter. -/
def lowerReadoutClosedCollar (p : ClosedOuterCollar (d := d) a) :
    F.SmoothedLowerReadoutSource i a ha L :=
  (F.smoothedLowerReadoutHomeomorph i htame hΓ ha haR hL hdepth hcover).symm
    ⟨F.closedOuterCollarPhysical a L p,F.closedOuterCollar_mem_lowerReadout ha hcover hmargin i p⟩

@[simp] theorem upperReadoutClosedCollar_val (p : ClosedOuterCollar (d := d) a) :
    (F.upperReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth p).val =
      F.outerBallCenter+(L-p.2.val) • p.1.val := rfl

@[simp] theorem lowerReadoutClosedCollar_val (p : ClosedOuterCollar (d := d) a) :
    (F.lowerReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth p).val =
      F.outerBallCenter+(L-p.2.val) • p.1.val := rfl

theorem upperReadoutClosedCollar_isClosedEmbedding :
    IsClosedEmbedding (F.upperReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth) := by
  let : CompactSpace (RoundBall.Boundary d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc : Continuous (F.upperReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth) :=
    IsInducing.subtypeVal.continuous_iff.mpr (F.continuous_closedOuterCollarPhysical a L)
  apply hc.isClosedEmbedding
  intro p q he
  exact F.closedOuterCollarPhysical_injective ha hcover hmargin (congrArg Subtype.val he)

theorem lowerReadoutClosedCollar_isClosedEmbedding :
    IsClosedEmbedding (F.lowerReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth) := by
  let : CompactSpace (RoundBall.Boundary d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc : Continuous (F.lowerReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth) :=
    IsInducing.subtypeVal.continuous_iff.mpr (F.continuous_closedOuterCollarPhysical a L)
  apply hc.isClosedEmbedding
  intro p q he
  exact F.closedOuterCollarPhysical_injective ha hcover hmargin (congrArg Subtype.val he)

/-- Both copies are the SAME source occurrence throughout the closed collar. -/
theorem readoutClosedCollar_intoDouble_eq (p : ClosedOuterCollar (d := d) a) :
    F.smoothedUpperReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover
      (F.upperReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth p) =
    F.smoothedLowerReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover
      (F.lowerReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth p) := by
  apply Subtype.ext
  change (F.closedOuterCollarPhysical a L p,
      infDist (F.closedOuterCollarPhysical a L p)
        (F.smoothedSharedRegion i (closedBall F.outerBallCenter L) a ha)) =
    (F.closedOuterCollarPhysical a L p,
      -infDist (F.closedOuterCollarPhysical a L p)
        (F.smoothedSharedRegion i (closedBall F.outerBallCenter L) a ha))
  rw [infDist_zero_of_mem (F.closedOuterCollar_mem_shared ha hcover hmargin i p),neg_zero]

/-- One canonical common occurrence, with equality to both readout embeddings. -/
def commonReadoutClosedCollar (p : ClosedOuterCollar (d := d) a) :
    F.SmoothedDoubleSource i (closedBall F.outerBallCenter L) a ha :=
  F.smoothedUpperReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover
    (F.upperReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth p)

@[simp] theorem commonReadoutClosedCollar_physical (p : ClosedOuterCollar (d := d) a) :
    F.smoothedDoublePhysical i (closedBall F.outerBallCenter L) a ha
      (F.commonReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth p) =
      F.outerBallCenter+(L-p.2.val) • p.1.val := rfl

/-- The common occurrence is literally at zero copy-separation height. -/
theorem commonReadoutClosedCollar_val (p : ClosedOuterCollar (d := d) a) :
    (F.commonReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth p).val =
      (F.outerBallCenter+(L-p.2.val) • p.1.val,(0 : ℝ)) := by
  change (F.closedOuterCollarPhysical a L p,
    infDist (F.closedOuterCollarPhysical a L p)
      (F.smoothedSharedRegion i (closedBall F.outerBallCenter L) a ha)) = _
  rw [infDist_zero_of_mem (F.closedOuterCollar_mem_shared ha hcover hmargin i p)]
  rfl

/-- The whole common collar is an actual closed embedding in the doubled source. -/
theorem commonReadoutClosedCollar_isClosedEmbedding :
    IsClosedEmbedding (F.commonReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth) := by
  let : CompactSpace (RoundBall.Boundary d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hupper : Continuous (F.upperReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth) :=
    IsInducing.subtypeVal.continuous_iff.mpr (F.continuous_closedOuterCollarPhysical a L)
  apply ((F.smoothedUpperReadoutIntoDouble_isClosedEmbedding i htame hΓ ha haR hL hdepth hcover).continuous.comp
    hupper).isClosedEmbedding
  intro p q he
  apply F.closedOuterCollarPhysical_injective ha hcover hmargin
  exact congrArg (F.smoothedDoublePhysical i (closedBall F.outerBallCenter L) a ha) he

/-- The common range is included in both actual readout source images. -/
theorem commonReadoutClosedCollar_range_subset :
    range (F.commonReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth) ⊆
      range (F.smoothedUpperReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover) ∩
      range (F.smoothedLowerReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover) := by
  rintro z ⟨p,rfl⟩
  exact ⟨⟨_,rfl⟩,⟨_,(F.readoutClosedCollar_intoDouble_eq ha hcover hmargin i htame hΓ haR hL hdepth p).symm⟩⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.closedOuterCollarPhysical_dist,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.closedOuterCollarPhysical_mem_shell,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.closedOuterCollarPhysical_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.closedOuterCollar_mem_shared,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperReadoutClosedCollar,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerReadoutClosedCollar,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperReadoutClosedCollar_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerReadoutClosedCollar_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.readoutClosedCollar_intoDouble_eq,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.commonReadoutClosedCollar_val,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.commonReadoutClosedCollar_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.commonReadoutClosedCollar_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.commonReadoutClosedCollar_range_subset] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
