import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleFlapMotion
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleFlapSeparation
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostFlapFixedCollar

/-!
# One constructed flap-motion pair for every enclosing host

The ambient pair is chosen from the original disk, the coordinate equator,
and the hole width before any outer set or radius is specified. The same
pair separates every restriction of the native flaps and embeds every
compact labeled host with nonempty shared region. Its descent supplies a
regular deformation for every admissible round enclosure, fixing the full
closed reference collar. No uniform tameness radius for these deformations
is claimed here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {a : ℝ} (ha : 0<a)

/-- The chosen pair depends only on `F`, `i`, and `a`. Every outer set is
quantified after the same ambient motions, including in the endpoint
injectivity and closed-embedding assertions. -/
theorem exists_regularCompatibleUniformFlapMotions :
    ∃ p q : ℝ → Ambient d ≃ₘ[ℝ] Ambient d,
      ContDiff ℝ ∞ (fun z : ℝ×Ambient d => p z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ×Ambient d => q z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ×Ambient d => (p z.1).symm z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ×Ambient d => (q z.1).symm z.2) ∧
      (∀ x, p 0 x=x ∧ q 0 x=x) ∧
      (∀ t x, x∉interior F.image → p t x=x ∧ q t x=x) ∧
      ∀ X : Set (Ambient d),
        Disjoint (p 1 '' (F.regularCompatibleLeftPiece i X a ha∩F.image))
          (q 1 '' (F.regularCompatibleRightPiece i X a ha∩F.image)) ∧
        (IsClosed X → (F.regularCompatibleSharedRegion i X a ha).Nonempty →
          Function.Injective (F.regularCompatibleHostMotion i ha X p q 1)) ∧
        (IsCompact X → (F.regularCompatibleSharedRegion i X a ha).Nonempty →
          IsClosedEmbedding (F.regularCompatibleHostMotion i ha X p q 1)) := by
  obtain ⟨r,hr,Cleft,Cright,hCl,hCr,_,_,hzero,hfix,hleft,hright⟩ :=
    F.exists_regularCompatibleFlapCoordinateMotions i ha
  have hfixl : ∀ t x, x∉closedBall (0 : Ambient d) r → Cleft t x=x := by
    intro t x hx
    exact (hfix t x (le_of_lt (by simpa only [mem_closedBall,dist_zero_right,not_le] using hx))).1
  have hfixr : ∀ t x, x∉closedBall (0 : Ambient d) r → Cright t x=x := by
    intro t x hx
    exact (hfix t x (le_of_lt (by simpa only [mem_closedBall,dist_zero_right,not_le] using hx))).2
  let p := F.interiorSupportedIsotopy hr.2 Cleft hfixl
  let q := F.interiorSupportedIsotopy hr.2 Cright hfixr
  refine ⟨p,q,F.contDiff_interiorSupportedIsotopy hr.2 Cleft hfixl hCl,
    F.contDiff_interiorSupportedIsotopy hr.2 Cright hfixr hCr,
    F.contDiff_interiorSupportedIsotopy_symm hr.2 Cleft hfixl hCl,
    F.contDiff_interiorSupportedIsotopy_symm hr.2 Cright hfixr hCr,?_,?_,?_⟩
  · intro x
    exact ⟨F.interiorSupportedIsotopy_zero hr.2 Cleft hfixl (fun y => (hzero y).1) x,
      F.interiorSupportedIsotopy_zero hr.2 Cright hfixr (fun y => (hzero y).2) x⟩
  · intro t x hx
    exact ⟨F.interiorSupportedMotion_fixed_outside_interior hr.2 (Cleft t) (hfixl t) hx,
      F.interiorSupportedMotion_fixed_outside_interior hr.2 (Cright t) (hfixr t) hx⟩
  · intro X
    refine ⟨F.regularCompatibleInteriorMotions_separate i ha X hr.2
      (Cleft 1) (Cright 1) (hfixl 1) (hfixr 1) hleft hright,?_,?_⟩
    · intro hX hne
      exact F.regularCompatibleInteriorMotions_descend_injective i ha X hr.2
        (Cleft 1) (Cright 1) (hfixl 1) (hfixr 1) hleft hright hX hne
    · intro hX hne
      exact F.regularCompatibleInteriorMotions_descend_isClosedEmbedding i ha X hr.2
        (Cleft 1) (Cright 1) (hfixl 1) (hfixr 1) hleft hright hX hne

/-- A single ambient pair, chosen before every geometric enclosure, gives
literal descents on all the original hosts. The outer-radius quantifier does
not affect the pair choice. The source, boundary, and closed reference collar
are retained for every such enclosure. -/
theorem exists_regularCompatibleUniformHostFlapDeformations :
    ∃ p q : ℝ → Ambient d ≃ₘ[ℝ] Ambient d,
      ContDiff ℝ ∞ (fun z : ℝ×Ambient d => p z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ×Ambient d => q z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ×Ambient d => (p z.1).symm z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ×Ambient d => (q z.1).symm z.2) ∧
      (∀ x, p 0 x=x ∧ q 0 x=x) ∧
      (∀ t x, x∉interior F.image → p t x=x ∧ q t x=x) ∧
      ∀ (R L depth b : ℝ) (htame : F.IsTameBoundary R)
        (hΓ : HasReach (F.equator i) R) (haR : a≤R/2) (hL : 0<L)
        (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
        (hmargin : a/256≤depth) (hb : 0≤b),
        letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
        letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
        ∃ g : ℝ → ImmersedRegion d
          (F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha)
          (F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb),
          (∀ t x, (g t).map x=F.regularCompatibleHostMotion i ha
            (closedBall F.outerBallCenter (L+b)) p q t x) ∧
          (∀ t, (g t).boundary=(F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb).boundary) ∧
          ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡∂ d)) (𝓡 d) ∞
            (fun z : ℝ×F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha =>
              (g z.1).map z.2) ∧
          g 0=F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb ∧
          IsClosedEmbedding (g 1).map ∧
          (∀ t, EqOn (g t).map
            (F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb).map
            (F.regularCompatibleHostReference i htame hΓ ha haR hL hcover hmargin hb).collar.region) ∧
          ∀ t x, F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha x∉F.image →
            (g t).map x=F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha x := by
  obtain ⟨p,q,hps,hqs,hpi,hqi,hzero,hfix,hall⟩ :=
    F.exists_regularCompatibleUniformFlapMotions i ha
  refine ⟨p,q,hps,hqs,hpi,hqi,hzero,hfix,?_⟩
  intro R L depth b htame hΓ haR hL hcover hmargin hb
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  have hp : ∀ t x, x∉F.image → p t x=x :=
    fun t x hx => (hfix t x (fun hi => hx (interior_subset hi))).1
  have hq : ∀ t x, x∉F.image → q t x=x :=
    fun t x hx => (hfix t x (fun hi => hx (interior_subset hi))).2
  have hne := F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb
  let g := F.regularCompatibleHostMotionImmersion i ha htame hΓ haR hL hcover hmargin hb
    p q hp hq hps hqs
  have hfixed : ∀ t x,
      F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha x∉F.image →
      (g t).map x=F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha x :=
    F.regularCompatibleHostMotion_fixed i ha _ isClosed_closedBall hne p q hp hq
  refine ⟨g,fun _ _ => rfl,fun _ => rfl,?_,?_,?_,?_,hfixed⟩
  · exact F.contMDiff_regularCompatibleHostMotion i ha htame hΓ haR hL hcover hmargin hb
      p q hp hq hps hqs
  · exact F.regularCompatibleHostMotionImmersion_zero i ha htame hΓ haR hL hcover hmargin hb
      p q hp hq hps hqs hzero
  · exact (hall (closedBall F.outerBallCenter (L+b))).2.2 (isCompact_closedBall _ _) hne
  · intro t x hx
    exact hfixed t x
      (F.regularCompatibleHostReference_region_exterior i htame hΓ ha haR hL hcover hmargin hb hx)

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleUniformFlapMotions,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleUniformHostFlapDeformations] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
