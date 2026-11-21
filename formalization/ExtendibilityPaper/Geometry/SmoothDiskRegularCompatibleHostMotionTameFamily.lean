import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostFlapTameFamily

/-!
# A tame host family for the supplied native ambient motions

The ambient pair is an input, so the host and its two readouts can use the
same actual motions. Joint smoothness and the reference collar derive a
common positive tame scale; the terminal embedded immersion derives an
embedded full completion. The scale can be capped by any requested positive
number. The original entire closed reference collar remains fixed even
when the family's tame scale is restricted.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open TameParameterSpace
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)

local notation "H" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha
local notation "I" => F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb
local notation "pt" => F.regularCompatibleHostPoint i htame hΓ ha haR hL hcover hmargin hb
local notation "ref" => F.regularCompatibleHostReference i htame hΓ ha haR hL hcover hmargin hb
local notation "Q" => regularCompatibleTameRadius d a

variable (p q : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
  (hp : ∀ t x, x∉F.image → p t x=x)
  (hq : ∀ t x, x∉F.image → q t x=x)
  (hps : ContDiff ℝ ∞ (fun z : ℝ×Ambient d => p z.1 z.2))
  (hqs : ContDiff ℝ ∞ (fun z : ℝ×Ambient d => q z.1 z.2))

local notation "g" => F.regularCompatibleHostMotionImmersion i ha htame hΓ haR hL
  hcover hmargin hb p q hp hq hps hqs

/-- No ambient motion is reselected: every immersion in the resulting
family is exactly the descent of the supplied pair at that same time. -/
theorem exists_regularCompatibleHostMotionTameFamily
    (hzero : ∀ x, p 0 x=x ∧ q 0 x=x)
    (hend : IsClosedEmbedding (F.regularCompatibleHostMotion i ha
      (closedBall F.outerBallCenter (L+b)) p q 1))
    (η : ℝ) (hη : 0<η) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin hb
    letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
    ∃ ε : ℝ, ∃ hε : 0<ε, ∃ hεQ : ε≤Q,
      ε≤η ∧ ∃ family : unitInterval → Point (I).boundary ε,
        Continuous family ∧
        (∀ t, (family t).f=g t.val) ∧
        family 0=(pt).restrictScale hε hεQ ∧
        IsClosedEmbedding (family 1).f.map ∧
        IsClosedEmbedding ((family 1).completedMap (ε/2)) ∧
        ∀ t, EqOn (family t).f.map (I).map (ref).collar.region := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin hb
  let : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  have hsmooth := F.contMDiff_regularCompatibleHostMotion i ha htame hΓ haR hL
    hcover hmargin hb p q hp hq hps hqs
  obtain ⟨δ,hδ,family,hfamily,hfamilyf⟩ := (pt).collar.exists_uniform_tame_unitInterval
    (pt).positive g (fun _ => rfl) hsmooth
  have hfend : IsClosedEmbedding (family 1).f.map := by
    rw [hfamilyf 1]
    exact hend
  obtain ⟨μ,hμ,_,hμemb⟩ := (family 1).exists_small_embedded_completion hfend.injective
  let ε := min δ (min Q (min η μ))
  have hε : 0<ε := lt_min hδ
    (lt_min (regularCompatibleTameRadius_pos d ha) (lt_min hη hμ))
  have hεδ : ε≤δ := min_le_left _ _
  have hεQ : ε≤Q := (min_le_right _ _).trans (min_le_left _ _)
  have hεημ : ε≤min η μ := (min_le_right _ _).trans (min_le_right _ _)
  have hεη : ε≤η := hεημ.trans (min_le_left _ _)
  have hεμ : ε≤μ := hεημ.trans (min_le_right _ _)
  let restricted : unitInterval → Point (I).boundary ε :=
    fun t => (family t).restrictScale hε hεδ
  have hrf (t : unitInterval) : (restricted t).f=g t.val := hfamilyf t
  refine ⟨ε,hε,hεQ,hεη,restricted,
    (Point.continuous_restrictScale hε hεδ).comp hfamily,hrf,?_,?_,?_,?_⟩
  · apply Point.eq_of_map_eq
    intro x
    change (restricted 0).f.map x=(I).map x
    rw [hrf 0]
    have h0 := F.regularCompatibleHostMotionImmersion_zero i ha htame hΓ haR hL
      hcover hmargin hb p q hp hq hps hqs hzero
    exact congrArg (fun f => (f : ImmersedRegion d H _).map x) h0
  · change IsClosedEmbedding (family 1).f.map
    exact hfend
  · change IsClosedEmbedding ((family 1).completedMap (ε/2))
    exact hμemb (ε/2) (half_pos hε).le ((half_le_self hε.le).trans hεμ)
  · intro t x hx
    rw [hrf t]
    exact F.regularCompatibleHostMotion_fixed i ha _ isClosed_closedBall
      (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb) p q hp hq t.val x
      (F.regularCompatibleHostReference_region_exterior i htame hΓ ha haR hL hcover hmargin hb hx)

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleHostMotionTameFamily do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Supplied host motion tame family depends on forbidden axiom {ax}"
