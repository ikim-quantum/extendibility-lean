import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostMotion
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostCompletion
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostTameness
import ExtendibilityPaper.Geometry.ProtectedInnerCollar
import ExtendibilityPaper.Geometry.RoundBallFixedScale

/-! The original radial outer attachment remains a genuine attachment for
the moving host. Its outward normal is derived from stationarity on the
open exterior of the disk, so no normal-agreement hypothesis is required. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {a : ℝ} (ha : 0<a)

section Copy
variable (X : Set (Ambient d)) (hX : IsClosed X)
  (hne : (F.regularCompatibleSharedRegion i X a ha).Nonempty)
  (p q : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
  (hp : ∀ t x, x∉F.image → p t x=x) (hq : ∀ t x, x∉F.image → q t x=x)

include hX hne hp hq

private theorem copy_compatibility (t : ℝ) :
    ∀ (x : F.regularCompatibleLeftPiece i X a ha) (y : F.regularCompatibleRightPiece i X a ha),
      DoubledCompactSource.left _ _ (F.regularCompatibleSharedRegion i X a ha) x =
        DoubledCompactSource.right _ _ _ y → p t x.val=q t y.val :=
  DoubledCompactSource.separatedMotion_compatible
    (F.isClosed_compatibleHostSharedRegion hX) hne
    (Set.disjoint_left.mpr (fun _ hx hy => F.regularCompatibleSharedRegion_subset_exterior i ha hx hy))
    (p t) (q t) (hp t) (hq t)

theorem regularCompatibleHostMotion_left (t : ℝ)
    (x : F.regularCompatibleLeftPiece i X a ha) :
    F.regularCompatibleHostMotion i ha X p q t (DoubledCompactSource.left _ _ _ x)=p t x.val :=
  DoubledCompactSource.descend_left _ _ (F.copy_compatibility i ha X hX hne p q hp hq t) x

theorem regularCompatibleHostMotion_right (t : ℝ)
    (x : F.regularCompatibleRightPiece i X a ha) :
    F.regularCompatibleHostMotion i ha X p q t (DoubledCompactSource.right _ _ _ x)=q t x.val :=
  DoubledCompactSource.descend_right _ _ (F.copy_compatibility i ha X hX hne p q hp hq t) x
end Copy

section Completion
variable {R L depth b w ρ : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b) (hw : 0≤w)
local notation "H" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha
local notation "N" => F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb
local notation "Hplus" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b+w)) a ha
local notation "P" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
local notation "Pplus" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b+w)) a ha
local notation "I" => F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb
local notation "pt" => F.regularCompatibleHostPoint i htame hΓ ha haR hL hcover hmargin hb
local notation "Q" => regularCompatibleTameRadius d a

variable (p q : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
  (hp : ∀ t x, x∉F.image → p t x=x) (hq : ∀ t x, x∉F.image → q t x=x)
  (t : ℝ)

include hp hq

/-- The actual outward normal on the outer component is unchanged, even
when the two tame points have different control radii. -/
theorem regularCompatibleHostMotion_outer_normal
    (z : sphere F.outerBallCenter (L+b)) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    ∀ (v : TameParameterSpace.Point (I).boundary ρ),
    (∀x, v.f.map x=F.regularCompatibleHostMotion i ha (closedBall F.outerBallCenter (L+b)) p q t x) →
    v.normal.map (F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb z)=
      (L+b)⁻¹ • (z.val-F.outerBallCenter) := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin hb
  let : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  intro v hmap
  have hρ : 0<min ρ Q := lt_min v.positive (regularCompatibleTameRadius_pos d ha)
  have hext : IsOpen {x : H | P x∉F.image} :=
    F.isCompact_image.isClosed.isOpen_compl.preimage (continuous_fst.comp continuous_subtype_val)
  have hfixed : EqOn (v.restrictScale hρ (min_le_left _ _)).f.map
      ((pt).restrictScale hρ (min_le_right _ _)).f.map {x : H | P x∉F.image} :=
    fun x hx => (hmap x).trans (F.regularCompatibleHostMotion_fixed i ha _ isClosed_closedBall
      (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb) p q hp hq t x hx)
  have hz : z.val∉F.image := by
    intro hz
    have hd := hcover (self_subset_thickening (by positivity : 0<2*a) F.image hz)
    change dist z.val F.outerBallCenter<L-depth at hd
    have he := z.property
    change dist z.val F.outerBallCenter=L+b at he
    linarith
  have hn := ProtectedInnerCollar.normal_eq_of_eqOn_open
    (v.restrictScale hρ (min_le_left _ _)) ((pt).restrictScale hρ (min_le_right _ _))
    hext hfixed (y := F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb z) hz
  exact hn.trans (F.regularCompatibleHostOuterBoundary_unitNormal i htame hΓ ha haR hL hcover hmargin hb z)

/-- The actual old source clamp and radial attachment evaluate under the
moving tame host to the literal enlarged-carrier descent. -/
theorem regularCompatibleHostMotionIntoCompletion_physical (x : Hplus) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    ∀ (v : TameParameterSpace.Point (I).boundary ρ),
    (∀y, v.f.map y=F.regularCompatibleHostMotion i ha (closedBall F.outerBallCenter (L+b)) p q t y) →
    v.completedMap w
      (F.regularCompatibleHostIntoCompletion i htame hΓ ha haR hL hcover hmargin hb hw x) =
      F.regularCompatibleHostMotion i ha (closedBall F.outerBallCenter (L+b+w)) p q t x := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  intro v hmap
  have hpos : 0<L+b := by linarith
  have hc : thickening (2*a) F.image⊆ball F.outerBallCenter (L+b) :=
    hcover.trans (ball_subset_ball (by linarith))
  have hne0 := F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb
  have hne1 : (F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter (L+b+w)) a ha).Nonempty := by
    simpa only [add_assoc] using F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin (add_nonneg hb hw)
  by_cases hx : dist (Pplus x) F.outerBallCenter≤L+b
  · have he : F.regularCompatibleHostIntoCompletion i htame hΓ ha haR hL hcover hmargin hb hw x =
        WorkingCollar.original (I).boundary w (F.regularCompatibleHostClampLift i ha hpos hc x) := by
      apply Subtype.ext
      exact Prod.ext rfl (min_eq_left (by linarith))
    rw [he,TameParameterSpace.Point.completedMap_original,hmap]
    rcases DoubledCompactSource.exists_copy x with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · rw [F.regularCompatibleHostClampLift_left i ha hpos hc (by linarith),
        F.regularCompatibleHostMotion_left i ha _ isClosed_closedBall hne0 p q hp hq t,
        F.regularCompatibleHostMotion_left i ha _ isClosed_closedBall hne1 p q hp hq t]
      change p t (radialBallClamp F.outerBallCenter (L+b) y.val)=p t y.val
      change dist y.val F.outerBallCenter≤L+b at hx
      rw [radialBallClamp_eq_self F.outerBallCenter hpos hx]
    · rw [F.regularCompatibleHostClampLift_right i ha hpos hc (by linarith),
        F.regularCompatibleHostMotion_right i ha _ isClosed_closedBall hne0 p q hp hq t,
        F.regularCompatibleHostMotion_right i ha _ isClosed_closedBall hne1 p q hp hq t]
      change q t (radialBallClamp F.outerBallCenter (L+b) y.val)=q t y.val
      change dist y.val F.outerBallCenter≤L+b at hx
      rw [radialBallClamp_eq_self F.outerBallCenter hpos hx]
  · have hdist : dist (Pplus x) F.outerBallCenter≤L+b+w := by
      rcases DoubledCompactSource.exists_copy x with ⟨y,rfl⟩ | ⟨y,rfl⟩ <;> exact y.property.1
    let z : sphere F.outerBallCenter (L+b) :=
      ⟨radialBallClamp F.outerBallCenter (L+b) (Pplus x),
        radialBallClamp_mem_sphere F.outerBallCenter hpos (le_of_not_ge hx)⟩
    let τ : Icc (-w) 0 := ⟨radialBallDepth F.outerBallCenter (L+b) (Pplus x),
      radialBallDepth_mem hw hdist⟩
    have he : F.regularCompatibleHostIntoCompletion i htame hΓ ha haR hL hcover hmargin hb hw x =
        WorkingCollar.outer (I).boundary w
          (F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb z,τ) := by
      apply Subtype.ext
      exact Prod.ext (F.regularCompatibleHostClampLift_eq_outerOccurrence i ha hpos hc
        (by linarith) x (le_of_not_ge hx)) rfl
    have hz : z.val∉F.image := by
      intro hz
      exact (ne_of_lt (hc (self_subset_thickening (by positivity : 0<2*a) F.image hz))) z.property
    have hboundary : v.f.map ((I).boundary.inclusion
        (F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb z))=z.val :=
      (hmap _).trans (F.regularCompatibleHostMotion_fixed i ha _ isClosed_closedBall hne0 p q hp hq t _ hz)
    have hxK : Pplus x∉F.image := by
      intro hxK
      exact hx (hc (self_subset_thickening (by positivity : 0<2*a) F.image hxK)).le
    rw [he,TameParameterSpace.Point.completedMap_outer,hboundary,
      F.regularCompatibleHostMotion_outer_normal i ha htame hΓ haR hL hcover hmargin hb p q hp hq t z v hmap,
      F.regularCompatibleHostMotion_fixed i ha _ isClosed_closedBall hne1 p q hp hq t x hxK]
    exact radialBallClamp_depth_reconstruct F.outerBallCenter hpos (Pplus x)

end Completion
end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostMotion_left,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostMotion_right,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostMotion_outer_normal,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostMotionIntoCompletion_physical] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
