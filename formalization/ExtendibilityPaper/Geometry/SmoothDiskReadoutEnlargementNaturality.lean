import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleAmbientReparametrization
import ExtendibilityPaper.Geometry.SmoothDiskReadoutOuterEnlargement
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleMovingReadouts

/-!
# Native readout inclusions commute with actual outer enlargement

The commuting squares identify the full labeled source points, including
shared-distance coordinates. They do not replace the native double by its
physical image or assume global physical injectivity.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {a : ℝ} (ha : 0<a) (e : Ambient d≃ₜAmbient d)
  (hfix : EqOn e id (thickening (2*a) F.image))

/-- Transport to a named target enclosure retains the left occurrence. -/
theorem regularCompatibleHostAmbientHomeomorphTo_left_val
    (X Y : Set (Ambient d)) (hX : IsCompact X)
    (hne : (F.regularCompatibleSharedRegion i X a ha).Nonempty) (hXY : e '' X=Y)
    (x : F.regularCompatibleLeftPiece i X a ha) :
    (F.regularCompatibleHostAmbientHomeomorphTo i ha e hfix X Y hX hne hXY
      (DoubledCompactSource.left _ _ _ x)).val=
        DoubledCompactSource.upper (F.regularCompatibleSharedRegion i Y a ha) (e x.val) := by
  change (F.regularCompatibleHostAmbientHomeomorph i ha e hfix X hX hne
    (DoubledCompactSource.left _ _ _ x)).val=_
  rw [F.regularCompatibleHostAmbientHomeomorph_left_val i ha e hfix X hX hne x,hXY]

/-- The corresponding right occurrence is retained independently. -/
theorem regularCompatibleHostAmbientHomeomorphTo_right_val
    (X Y : Set (Ambient d)) (hX : IsCompact X)
    (hne : (F.regularCompatibleSharedRegion i X a ha).Nonempty) (hXY : e '' X=Y)
    (x : F.regularCompatibleRightPiece i X a ha) :
    (F.regularCompatibleHostAmbientHomeomorphTo i ha e hfix X Y hX hne hXY
      (DoubledCompactSource.right _ _ _ x)).val=
        DoubledCompactSource.lower (F.regularCompatibleSharedRegion i Y a ha) (e x.val) := by
  change (F.regularCompatibleHostAmbientHomeomorph i ha e hfix X hX hne
    (DoubledCompactSource.right _ _ _ x)).val=_
  rw [F.regularCompatibleHostAmbientHomeomorph_right_val i ha e hfix X hX hne x,hXY]

section Enlargement
variable {R L depth A s : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (haR : a≤R/4) (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hA : 0<A) (hs : 1≤s) (hAL : 2*A≤L)
  (hcore : thickening (2*a) F.image⊆closedBall F.outerBallCenter A)

local notation "hT" => (mul_pos (zero_lt_one.trans_le hs) hL)
local notation "hcoverT" => F.readout_outerEnlargement_cover hL hs hcover
local notation "J" => ConfinedOuterEnlargement.enlargement F.outerBallCenter hA hs
local notation "hz" => (le_refl (0:ℝ))
private theorem enlargement_half_bound (haR : a≤R/4) (ha : 0<a) : a≤R/2 := by linarith
local notation "hhalf" => enlargement_half_bound haR ha
local notation "I₀" => F.regularCompatibleHostImmersion i htame hΓ ha hhalf hL hcover hmargin hz
local notation "I₁" => F.regularCompatibleHostImmersion i htame hΓ ha hhalf hT hcoverT hmargin hz

/-- The constructed confined enlargement reparametrizes the actual native
host, with all core-fixing and outer-ball transport facts discharged. -/
def regularCompatibleHostOuterReparametrization :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha hhalf hL hcover hmargin hz
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha hhalf hL hcover hmargin hz
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha hhalf hT hcoverT hmargin hz
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha hhalf hT hcoverT hmargin hz
    SmoothBoundaryReparametrization (I₀).boundary (I₁).boundary :=
  F.regularCompatibleHostAmbientReparametrization i ha htame hΓ hhalf hL hT
    hcover hmargin hz hcoverT hmargin hz J
    (fun _ hx => ConfinedOuterEnlargement.enlargement_core _ hA hs (hcore hx))
    (by simpa only [add_zero,Diffeomorph.coe_toHomeomorph] using
      ConfinedOuterEnlargement.enlargement_image_closedBall F.outerBallCenter hA hs hAL)

/-- The upper readout square commutes as native source maps. -/
theorem originalUpperReadout_outerEnlargement_naturality
    (x : F.SmoothedUpperReadoutSource i a ha L) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha hhalf hL hcover hmargin hz
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha hhalf hL hcover hmargin hz
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha hhalf hT hcoverT hmargin hz
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha hhalf hT hcoverT hmargin hz
    (F.regularCompatibleHostOuterReparametrization i ha htame hΓ haR hL
      hcover hmargin hA hs hAL hcore).source
        (F.originalUpperReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hz x)=
    F.originalUpperReadoutIntoRegularCompatibleHost i htame hΓ ha haR hT hdepth hcoverT hz
      ((F.smoothedUpperReadoutOuterReparametrization i htame hΓ ha haR hL hdepth hcover hA hs hAL hcore).source x) := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hT hdepth hcoverT
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hT hdepth hcoverT
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha hhalf hL hcover hmargin hz
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha hhalf hL hcover hmargin hz
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha hhalf hT hcoverT hmargin hz
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha hhalf hT hcoverT hmargin hz
  apply Subtype.ext
  exact F.regularCompatibleHostAmbientHomeomorphTo_left_val i ha (J).toHomeomorph
    (fun _ hx => ConfinedOuterEnlargement.enlargement_core _ hA hs (hcore hx))
    _ _ (isCompact_closedBall _ _)
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hz)
    (by simpa only [add_zero,Diffeomorph.coe_toHomeomorph] using
      ConfinedOuterEnlargement.enlargement_image_closedBall F.outerBallCenter hA hs hAL) _

/-- The lower readout square commutes with its distinct right occurrence. -/
theorem originalLowerReadout_outerEnlargement_naturality
    (x : F.SmoothedLowerReadoutSource i a ha L) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha hhalf hL hcover hmargin hz
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha hhalf hL hcover hmargin hz
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha hhalf hT hcoverT hmargin hz
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha hhalf hT hcoverT hmargin hz
    (F.regularCompatibleHostOuterReparametrization i ha htame hΓ haR hL
      hcover hmargin hA hs hAL hcore).source
        (F.originalLowerReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hz x)=
    F.originalLowerReadoutIntoRegularCompatibleHost i htame hΓ ha haR hT hdepth hcoverT hz
      ((F.smoothedLowerReadoutOuterReparametrization i htame hΓ ha haR hL hdepth hcover hA hs hAL hcore).source x) := by
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hT hdepth hcoverT
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hT hdepth hcoverT
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha hhalf hL hcover hmargin hz
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha hhalf hL hcover hmargin hz
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha hhalf hT hcoverT hmargin hz
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha hhalf hT hcoverT hmargin hz
  apply Subtype.ext
  exact F.regularCompatibleHostAmbientHomeomorphTo_right_val i ha (J).toHomeomorph
    (fun _ hx => ConfinedOuterEnlargement.enlargement_core _ hA hs (hcore hx))
    _ _ (isCompact_closedBall _ _)
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hz)
    (by simpa only [add_zero,Diffeomorph.coe_toHomeomorph] using
      ConfinedOuterEnlargement.enlargement_image_closedBall F.outerBallCenter hA hs hAL) _

end Enlargement

open Lean Elab Command in
run_cmd do
  for decl in #[``regularCompatibleHostAmbientHomeomorphTo_left_val,
      ``regularCompatibleHostAmbientHomeomorphTo_right_val,
      ``regularCompatibleHostOuterReparametrization,
      ``originalUpperReadout_outerEnlargement_naturality,
      ``originalLowerReadout_outerEnlargement_naturality] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
