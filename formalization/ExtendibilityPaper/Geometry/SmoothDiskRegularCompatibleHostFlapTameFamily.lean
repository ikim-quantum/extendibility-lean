import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostFlapFixedCollar
import ExtendibilityPaper.Geometry.RawFamilyParametricInterval
import ExtendibilityPaper.Geometry.WorkingCollarSmallEmbeddedCompletion
import ExtendibilityPaper.Geometry.TameFamilyAmplification
import ExtendibilityPaper.Geometry.TamePointMapExt

/-! The actual flap deformation has a derived common positive tame scale
and a genuinely embedded terminal working completion. The scale here may
depend on the fixed host; amplification and uniformity in the outer radius
are separate steps. Every map still fixes the entire original reference collar. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open TameParameterSpace
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)

local notation "H" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha
local notation "I" => F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb
local notation "pt" => F.regularCompatibleHostPoint i htame hΓ ha haR hL hcover hmargin hb
local notation "ref" => F.regularCompatibleHostReference i htame hΓ ha haR hL hcover hmargin hb
local notation "Q" => regularCompatibleTameRadius d a

/-- The raw disk hypotheses supply the complete actual tame family and a
positive embedded exterior witness at its terminal point. The initial point
is literally the original host with its scale restricted. -/
theorem exists_regularCompatibleHostFlapTameFamily :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin hb
    letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
    ∃ ε : ℝ, ∃ hε : 0<ε, ∃ hεQ : ε≤Q,
      ∃ p : unitInterval → Point (I).boundary ε,
        Continuous p ∧ p 0=(pt).restrictScale hε hεQ ∧
        IsClosedEmbedding (p 1).f.map ∧
        IsClosedEmbedding ((p 1).completedMap (ε/2)) ∧
        ∀ t, EqOn (p t).f.map (I).map (ref).collar.region := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin hb
  let : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  obtain ⟨g,hboundary,hsmooth,hzero,hend,hfixed⟩ :=
    F.exists_regularCompatibleHostFlapDeformation_fixedCollar i htame hΓ ha haR hL hcover hmargin hb
  obtain ⟨δ,hδ,p,hp,hpf⟩ := (pt).collar.exists_uniform_tame_unitInterval
    (pt).positive g (fun t => (hboundary t).symm) hsmooth
  have hp1 : IsClosedEmbedding (p 1).f.map := by
    rw [hpf 1]
    exact hend
  obtain ⟨η,hη,_,hηemb⟩ := (p 1).exists_small_embedded_completion hp1.injective
  let ε := min δ (min Q η)
  have hε : 0<ε := lt_min hδ (lt_min (regularCompatibleTameRadius_pos d ha) hη)
  have hεδ : ε≤δ := min_le_left _ _
  have hεQ : ε≤Q := (min_le_right _ _).trans (min_le_left _ _)
  have hεη : ε≤η := (min_le_right _ _).trans (min_le_right _ _)
  let q : unitInterval → Point (I).boundary ε := fun t => (p t).restrictScale hε hεδ
  have hqf (t : unitInterval) : (q t).f = g t.val := hpf t
  refine ⟨ε,hε,hεQ,q,(Point.continuous_restrictScale hε hεδ).comp hp,?_,?_,?_,?_⟩
  · apply Point.eq_of_map_eq
    intro x
    change (q 0).f.map x=(I).map x
    rw [hqf 0]
    exact congrArg (fun f => (f : ImmersedRegion d H _).map x) hzero
  · change IsClosedEmbedding (p 1).f.map
    exact hp1
  · change IsClosedEmbedding ((p 1).completedMap (ε/2))
    exact hηemb (ε/2) (half_pos hε).le ((half_le_self hε.le).trans hεη)
  · intro t x hx
    rw [hqf t]
    exact hfixed t.val hx

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleHostFlapTameFamily do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Actual tame host flap family depends on forbidden axiom {ax}"
