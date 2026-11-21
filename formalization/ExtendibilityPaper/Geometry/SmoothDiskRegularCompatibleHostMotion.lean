import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostRegion
import ExtendibilityPaper.Geometry.DoubledSourceSeparatedMotion
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Smooth copywise motions of the actual compatible host

The map is the literal descent on the original labeled double. Ambient
motions fixed outside the original disk agree on the shared region. The
positive, negative, and exterior neighborhoods prove smoothness and the
immersion property at every time, without changing the source boundary.
-/

noncomputable section
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {a : ℝ} (ha : 0<a) (X : Set (Ambient d))

/-- Literal descent of the two native physical motions. -/
def regularCompatibleHostMotion (p q : ℝ → Ambient d ≃ₘ[ℝ] Ambient d) (t : ℝ) :
    F.RegularCompatibleHost i X a ha → Ambient d :=
  DoubledCompactSource.descend (fun x => p t x.val) (fun x => q t x.val)

section Formulas
variable (hX : IsClosed X)
  (hne : (F.regularCompatibleSharedRegion i X a ha).Nonempty)
  (p q : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
  (hp : ∀ t x, x∉F.image → p t x=x) (hq : ∀ t x, x∉F.image → q t x=x)

include hX hne hp hq

private theorem hostMotion_compatible (t : ℝ) :
    ∀ (x : compatibleHostPiece X (F.regularCompatibleUpperHole i (a/4) (by positivity)))
      (y : compatibleHostPiece X (F.regularCompatibleLowerHole i (a/4) (by positivity))),
      DoubledCompactSource.left _ _ (F.regularCompatibleSharedRegion i X a ha) x =
      DoubledCompactSource.right _ _ _ y → p t x.val = q t y.val :=
  DoubledCompactSource.separatedMotion_compatible
    (F.isClosed_compatibleHostSharedRegion hX) hne
    (Set.disjoint_left.mpr (fun _ hx hy => F.regularCompatibleSharedRegion_subset_exterior i ha hx hy))
    (p t) (q t) (hp t) (hq t)

theorem regularCompatibleHostMotion_eq_left (t : ℝ)
    (x : F.RegularCompatibleHost i X a ha) (hx : 0<x.val.2) :
    F.regularCompatibleHostMotion i ha X p q t x =
      p t (F.regularCompatibleHostPhysical i X a ha x) := by
  rcases DoubledCompactSource.exists_copy x with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact DoubledCompactSource.descend_left _ _ (F.hostMotion_compatible i ha X hX hne p q hp hq t) x
  · change 0 < -infDist x.val (F.regularCompatibleSharedRegion i X a ha) at hx
    exact False.elim ((not_lt_of_ge (neg_nonpos.mpr infDist_nonneg)) hx)

theorem regularCompatibleHostMotion_eq_right (t : ℝ)
    (x : F.RegularCompatibleHost i X a ha) (hx : x.val.2<0) :
    F.regularCompatibleHostMotion i ha X p q t x =
      q t (F.regularCompatibleHostPhysical i X a ha x) := by
  rcases DoubledCompactSource.exists_copy x with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · change infDist x.val (F.regularCompatibleSharedRegion i X a ha) < 0 at hx
    exact False.elim ((not_lt_of_ge infDist_nonneg) hx)
  · exact DoubledCompactSource.descend_right _ _ (F.hostMotion_compatible i ha X hX hne p q hp hq t) x

/-- Every source occurrence over the full exterior remains literally fixed. -/
theorem regularCompatibleHostMotion_fixed (t : ℝ)
    (x : F.RegularCompatibleHost i X a ha)
    (hx : F.regularCompatibleHostPhysical i X a ha x∉F.image) :
    F.regularCompatibleHostMotion i ha X p q t x =
      F.regularCompatibleHostPhysical i X a ha x := by
  rcases DoubledCompactSource.exists_copy x with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact (DoubledCompactSource.descend_left _ _
      (F.hostMotion_compatible i ha X hX hne p q hp hq t) x).trans (hp t x.val hx)
  · exact (DoubledCompactSource.descend_right _ _
      (F.hostMotion_compatible i ha X hX hne p q hp hq t) x).trans (hq t x.val hx)

theorem regularCompatibleHostMotion_zero
    (hzero : ∀ x, p 0 x=x ∧ q 0 x=x) :
    F.regularCompatibleHostMotion i ha X p q 0 = F.regularCompatibleHostPhysical i X a ha := by
  funext x
  rcases DoubledCompactSource.exists_copy x with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact (DoubledCompactSource.descend_left _ _
      (F.hostMotion_compatible i ha X hX hne p q hp hq 0) x).trans (hzero x.val).1
  · exact (DoubledCompactSource.descend_right _ _
      (F.hostMotion_compatible i ha X hX hne p q hp hq 0) x).trans (hzero x.val).2
end Formulas

section SmoothMotion
variable {R L depth b : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (haR : a ≤ R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
  (hmargin : a/256 ≤ depth) (hb : 0≤b)
  (p q : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
  (hp : ∀ t x, x∉F.image → p t x=x) (hq : ∀ t x, x∉F.image → q t x=x)
  (hps : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => p z.1 z.2))
  (hqs : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => q z.1 z.2))
local notation "H" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha
local notation "P" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
local notation "M" => F.regularCompatibleHostMotion i ha (closedBall F.outerBallCenter (L+b)) p q
local notation "N" => F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb

include hcover hmargin hb hp hq in
/-- At every source point a single ambient diffeomorphism describes a whole
source neighborhood of each time slice. -/
theorem regularCompatibleHostMotion_eventuallyEq (t : ℝ) (x : H) :
    ∃ e : Ambient d ≃ₘ[ℝ] Ambient d, M t =ᶠ[𝓝 x] (fun y => e (P y)) := by
  have hne := F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb
  rcases DoubledCompactSource.physical_mem_or_height_pos_or_neg
    (F.isClosed_compatibleHostSharedRegion isClosed_closedBall) hne
    (F.regularCompatibleSharedRegion_subset_exterior i ha) x with he | hl | hr
  · refine ⟨Diffeomorph.refl _ _ ∞, ?_⟩
    have hh : ∀ᶠ y : H in 𝓝 x, P y∉F.image :=
      (F.isClosed_image.isOpen_compl.preimage (F.continuous_regularCompatibleHostPhysical i _ a ha)).mem_nhds he
    filter_upwards [hh] with y hy
    exact F.regularCompatibleHostMotion_fixed i ha _ isClosed_closedBall hne p q hp hq t y hy
  · refine ⟨p t, ?_⟩
    have hh : ∀ᶠ y : H in 𝓝 x, 0<y.val.2 :=
      (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)).mem_nhds hl
    filter_upwards [hh] with y hy
    exact F.regularCompatibleHostMotion_eq_left i ha _ isClosed_closedBall hne p q hp hq t y hy
  · refine ⟨q t, ?_⟩
    have hh : ∀ᶠ y : H in 𝓝 x, y.val.2<0 :=
      (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const).mem_nhds hr
    filter_upwards [hh] with y hy
    exact F.regularCompatibleHostMotion_eq_right i ha _ isClosed_closedBall hne p q hp hq t y hy

include hp hq hps hqs in
/-- Joint smoothness on time times the unchanged labeled host. -/
theorem contMDiff_regularCompatibleHostMotion :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × H => M z.1 z.2) := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  have hP := F.contMDiff_regularCompatibleHostPhysical i htame hΓ ha haR hL hcover hmargin hb
  have hne := F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb
  intro z
  rcases DoubledCompactSource.physical_mem_or_height_pos_or_neg
    (F.isClosed_compatibleHostSharedRegion isClosed_closedBall) hne
    (F.regularCompatibleSharedRegion_subset_exterior i ha) z.2 with he | hl | hr
  · apply ((hP.comp contMDiff_snd).contMDiffAt (x := z)).congr_of_eventuallyEq
    have hh : ∀ᶠ y : ℝ × H in 𝓝 z, P y.2∉F.image :=
      (F.isClosed_image.isOpen_compl.preimage
        ((F.continuous_regularCompatibleHostPhysical i _ a ha).comp continuous_snd)).mem_nhds he
    filter_upwards [hh] with y hy
    exact F.regularCompatibleHostMotion_fixed i ha _ isClosed_closedBall hne p q hp hq y.1 y.2 hy
  · have hs : ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡∂ d)) (𝓡 d) ∞
        (fun y : ℝ × H => p y.1 (P y.2)) :=
      hps.contMDiff.comp (contMDiff_fst.prodMk_space (hP.comp contMDiff_snd))
    apply hs.contMDiffAt.congr_of_eventuallyEq
    have hh : ∀ᶠ y : ℝ × H in 𝓝 z, 0<y.2.val.2 :=
      (isOpen_lt continuous_const ((continuous_snd.comp continuous_subtype_val).comp continuous_snd)).mem_nhds hl
    filter_upwards [hh] with y hy
    exact F.regularCompatibleHostMotion_eq_left i ha _ isClosed_closedBall hne p q hp hq y.1 y.2 hy
  · have hs : ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡∂ d)) (𝓡 d) ∞
        (fun y : ℝ × H => q y.1 (P y.2)) :=
      hqs.contMDiff.comp (contMDiff_fst.prodMk_space (hP.comp contMDiff_snd))
    apply hs.contMDiffAt.congr_of_eventuallyEq
    have hh : ∀ᶠ y : ℝ × H in 𝓝 z, y.2.val.2<0 :=
      (isOpen_lt ((continuous_snd.comp continuous_subtype_val).comp continuous_snd) continuous_const).mem_nhds hr
    filter_upwards [hh] with y hy
    exact F.regularCompatibleHostMotion_eq_right i ha _ isClosed_closedBall hne p q hp hq y.1 y.2 hy

include hp hq in
/-- Every time slice is an immersion; no separation of the two copies is
needed during the deformation. -/
theorem mfderiv_regularCompatibleHostMotion_injective (t : ℝ) (x : H) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    Function.Injective (mfderiv (𝓡∂ d) (𝓡 d) (M t) x) := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin hb
  obtain ⟨e, he⟩ := F.regularCompatibleHostMotion_eventuallyEq i ha hcover hmargin hb p q hp hq t x
  rw [he.mfderiv_eq]
  change Function.Injective (mfderiv (𝓡∂ d) (𝓡 d) (e ∘ P) x)
  rw [mfderiv_comp x (e.mdifferentiable (by simp) (P x))
    ((F.contMDiff_regularCompatibleHostPhysical i htame hΓ ha haR hL hcover hmargin hb).mdifferentiable (by simp) x)]
  exact (e.mfderivToContinuousLinearEquiv (by simp) (P x)).injective.comp
    (F.mfderiv_regularCompatibleHostPhysical_injective i htame hΓ ha haR hL hcover hmargin hb x)

/-- Genuine immersed regions with the identical original source boundary. -/
def regularCompatibleHostMotionImmersion (t : ℝ) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    ImmersedRegion d H N := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  exact {
    boundary := (F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb).boundary
    map := ⟨M t, (F.contMDiff_regularCompatibleHostMotion i ha htame hΓ haR hL hcover hmargin hb p q hp hq hps hqs).comp
      (contMDiff_const.prodMk contMDiff_id)⟩
    differential_injective := F.mfderiv_regularCompatibleHostMotion_injective i ha htame hΓ haR hL hcover hmargin hb p q hp hq t }


@[simp] theorem regularCompatibleHostMotionImmersion_map (t : ℝ) (x : H) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (F.regularCompatibleHostMotionImmersion i ha htame hΓ haR hL hcover hmargin hb p q hp hq hps hqs t).map x = M t x := rfl

@[simp] theorem regularCompatibleHostMotionImmersion_boundary (t : ℝ) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (F.regularCompatibleHostMotionImmersion i ha htame hΓ haR hL hcover hmargin hb p q hp hq hps hqs t).boundary =
      (F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb).boundary := rfl

include hcover hmargin hb hp hq in
/-- The full closed outer collar is fixed, including all its endpoints and
all source occurrences over it. -/
theorem regularCompatibleHostMotion_fixed_outerCollar (t : ℝ) (x : H)
    (u : ClosedOuterCollar (d := d) a) (hx : P x=F.closedOuterCollarPhysical a L u) :
    M t x = P x := by
  apply F.regularCompatibleHostMotion_fixed i ha _ isClosed_closedBall
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb) p q hp hq
  rw [hx]
  exact F.regularCompatibleSharedRegion_subset_exterior i ha
    (F.closedOuterCollar_mem_regularCompatibleSharedRegion i ha hcover hmargin hb u)

/-- Identity initial ambient motions give the original immersion, with its
literal original boundary rather than an isomorphic replacement. -/
theorem regularCompatibleHostMotionImmersion_zero
    (hzero : ∀ x, p 0 x=x ∧ q 0 x=x) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    F.regularCompatibleHostMotionImmersion i ha htame hΓ haR hL hcover hmargin hb p q hp hq hps hqs 0 =
      F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  have hm := F.regularCompatibleHostMotion_zero i ha _ isClosed_closedBall
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb) p q hp hq hzero
  have he : (F.regularCompatibleHostMotionImmersion i ha htame hΓ haR hL hcover hmargin hb p q hp hq hps hqs 0).map =
      (F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb).map := by
    apply ContMDiffMap.ext
    intro x
    exact congrFun hm x
  have ext (f g : ImmersedRegion d H N) (hb' : f.boundary=g.boundary)
      (hm' : f.map=g.map) : f=g := by
    cases f
    cases g
    cases hb'
    cases hm'
    rfl
  exact ext _ _ rfl he

end SmoothMotion
end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostMotion,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostMotion_eq_left,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostMotion_eq_right,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostMotion_fixed,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostMotion_zero,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostMotion_eventuallyEq,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contMDiff_regularCompatibleHostMotion,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.mfderiv_regularCompatibleHostMotion_injective,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostMotionImmersion,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostMotionImmersion_map,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostMotionImmersion_boundary,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostMotion_fixed_outerCollar,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostMotionImmersion_zero] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
