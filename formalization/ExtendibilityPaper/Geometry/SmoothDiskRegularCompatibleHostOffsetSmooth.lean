import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostOffset
import ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlasSmoothLift

/-!
# A total smooth-on-strip inward offset of the actual host

The genuine source-valued inward offset is extended by the original boundary
occurrence outside its valid depth strip. On the open strip it retains the
actual source lift, is continuous and smooth, and has the exact inward
normal formula. No regularity or normal formula is asserted outside the strip.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)

local notation "H" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha
local notation "N" => F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb
local notation "P" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
local notation "ν" => F.regularCompatibleHostNormalValue i htame hΓ ha haR hL hcover hmargin hb
local notation "D" => F.RegularCompatibleHostOffsetDomain i htame hΓ ha haR hL hcover hmargin hb
local notation "Ψ" => F.regularCompatibleHostInwardOffset i htame hΓ ha haR hL hcover hmargin hb
/-- The actual open strip of admissible inward depths. -/
def regularCompatibleHostOffsetStrip : Set (N × EuclideanHalfSpace 1) :=
  {z | z.2.val 0 < regularCompatibleTameRadius d a}

local notation "S" => F.regularCompatibleHostOffsetStrip i htame hΓ ha haR hL hcover hmargin hb

/-- The total map uses the actual lift at admissible depths and the actual
boundary inclusion otherwise. -/
def regularCompatibleHostInwardOffsetExtension (z : N × EuclideanHalfSpace 1) : H := by
  classical
  exact if hz : z.2.val 0 < regularCompatibleTameRadius d a then Ψ ⟨z,hz⟩ else z.1.val

local notation "Φ" => F.regularCompatibleHostInwardOffsetExtension i htame hΓ ha haR hL hcover hmargin hb

/-- On the valid strip the extension is the original, occurrence-preserving map. -/
theorem regularCompatibleHostInwardOffsetExtension_of_mem
    (z : N × EuclideanHalfSpace 1) (hz : z∈S) : Φ z=Ψ ⟨z,hz⟩ := by
  change z.2.val 0 < regularCompatibleTameRadius d a at hz
  simp only [regularCompatibleHostInwardOffsetExtension,dite_eq_left hz]

/-- Restricting the extension recovers the full original source map. -/
theorem regularCompatibleHostInwardOffsetExtension_restrict :
    (fun z : D => Φ z.val)=Ψ := by
  funext z
  exact F.regularCompatibleHostInwardOffsetExtension_of_mem i htame hΓ ha haR hL hcover hmargin hb z.val z.property

/-- The physical formula is only asserted on the genuine valid strip. -/
theorem regularCompatibleHostInwardOffsetExtension_physical
    (z : N × EuclideanHalfSpace 1) (hz : z∈S) :
    P (Φ z)=P z.1.val-z.2.val 0 • ν z.1 := by
  rw [F.regularCompatibleHostInwardOffsetExtension_of_mem i htame hΓ ha haR hL hcover hmargin hb z hz]
  exact F.regularCompatibleHostInwardOffset_physical i htame hΓ ha haR hL hcover hmargin hb ⟨z,hz⟩

/-- Depth zero fixes the original boundary occurrence. -/
@[simp] theorem regularCompatibleHostInwardOffsetExtension_zero (x : N) : Φ (x,0)=x.val := by
  have hx : (x,(0 : EuclideanHalfSpace 1))∈S := regularCompatibleTameRadius_pos d ha
  rw [F.regularCompatibleHostInwardOffsetExtension_of_mem i htame hΓ ha haR hL hcover hmargin hb (x,0) hx]
  exact F.regularCompatibleHostInwardOffset_zero i htame hΓ ha haR hL hcover hmargin hb x

/-- Continuity on the actual open strip follows from its continuous source lift. -/
theorem continuousOn_regularCompatibleHostInwardOffsetExtension : ContinuousOn Φ S := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun z : D => Φ z.val)
  rw [F.regularCompatibleHostInwardOffsetExtension_restrict i htame hΓ ha haR hL hcover hmargin hb]
  exact F.continuous_regularCompatibleHostInwardOffset i htame hΓ ha haR hL hcover hmargin hb

/-- The physical normal expression is smooth on the whole product model. -/
theorem contMDiff_regularCompatibleHostInwardPhysical :
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d) ∞
      (F.regularCompatibleHostInwardPhysical i htame hΓ ha haR hL hcover hmargin hb) := by
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  have ht : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞
      (fun z : N × EuclideanHalfSpace 1 => z.2.val 0) :=
    ((PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0).contMDiff.comp
      (𝓡∂ 1).contMDiff).comp contMDiff_snd
  have hp : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ (fun x : N => P x.val) :=
    (F.regularCompatibleHostAtlasData i htame hΓ ha haR hL hcover hmargin hb).contMDiff_boundary_physical
  exact (hp.comp contMDiff_fst).sub
    (ht.smul ((F.contMDiff_regularCompatibleHostNormalValue i htame hΓ ha haR hL hcover hmargin hb).comp contMDiff_fst))

/-- Smoothness into the genuine host atlas is lifted from the physical
formula and continuity of the occurrence-preserving source-valued map. -/
theorem contMDiffOn_regularCompatibleHostInwardOffsetExtension :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    ContMDiffOn ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ d) ∞ Φ S := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  have hp : ContMDiffOn ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d) ∞ (P ∘ Φ) S :=
    (F.contMDiff_regularCompatibleHostInwardPhysical i htame hΓ ha haR hL hcover hmargin hb).contMDiffOn.congr
      (fun z hz => F.regularCompatibleHostInwardOffsetExtension_physical i htame hΓ ha haR hL hcover hmargin hb z hz)
  intro z hz
  exact (F.regularCompatibleHostAtlasData i htame hΓ ha haR hL hcover hmargin hb).contMDiffWithinAt_of_physical
    (F.continuousOn_regularCompatibleHostInwardOffsetExtension i htame hΓ ha haR hL hcover hmargin hb z hz)
    (hp z hz)

/-- The extension is smooth at every point of the valid open product strip. -/
theorem contMDiffAt_regularCompatibleHostInwardOffsetExtension
    (z : N × EuclideanHalfSpace 1) (hz : z∈S) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    ContMDiffAt ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ d) ∞ Φ z := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  exact (F.contMDiffOn_regularCompatibleHostInwardOffsetExtension i htame hΓ ha haR hL hcover hmargin hb z hz).contMDiffAt
    ((F.isOpen_regularCompatibleHostOffsetDomain i htame hΓ ha haR hL hcover hmargin hb).mem_nhds hz)

/-- The same formula expressed using the actual immersed host and unit normal. -/
theorem regularCompatibleHostInwardOffsetExtension_normal_formula
    (z : N × EuclideanHalfSpace 1) (hz : z∈S) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb).map (Φ z)=
      (F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb).boundaryMap z.1-
        z.2.val 0 • (F.regularCompatibleHostUnitNormal i htame hΓ ha haR hL hcover hmargin hb).map z.1 :=
  F.regularCompatibleHostInwardOffsetExtension_physical i htame hΓ ha haR hL hcover hmargin hb z hz

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOffsetStrip,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardOffsetExtension,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardOffsetExtension_of_mem,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardOffsetExtension_restrict,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardOffsetExtension_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardOffsetExtension_zero,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuousOn_regularCompatibleHostInwardOffsetExtension,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contMDiff_regularCompatibleHostInwardPhysical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contMDiffOn_regularCompatibleHostInwardOffsetExtension,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contMDiffAt_regularCompatibleHostInwardOffsetExtension,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardOffsetExtension_normal_formula] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
