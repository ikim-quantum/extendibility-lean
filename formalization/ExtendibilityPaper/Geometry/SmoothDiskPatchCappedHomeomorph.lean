import ExtendibilityPaper.Geometry.CappedDiskMap
import ExtendibilityPaper.Geometry.SmoothDiskPatchNearestCone
import ExtendibilityPaper.Geometry.SmoothDiskPatchNormalRays

/-!
# The actual metric patch neighborhood is the curved capped-disk source

Nearest-point necessity and sufficiency identify the literal physical image
of the compact capped source with the closed metric neighborhood of the
actual patch. Unique nearest feet and unique cone coefficients prove global
injectivity. Compactness then proves the inverse continuous. No ball topology
or neighborhood homeomorphism is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖ = 1)

/-- The literal curved physical map from the capped source. -/
def patchCappedMap {a : ℝ} : CappedDisk.Source (normalHyperplane n) a → Ambient d :=
  CappedDisk.physicalMap (F.stereographicBoundaryParam n hn)
    (F.stereographicNormal normal n hn) (F.patchConormal normal n hn)

@[simp] theorem patchCappedMap_apply {a : ℝ}
    (p : CappedDisk.Source (normalHyperplane n) a) :
    F.patchCappedMap normal n hn p = F.stereographicBoundaryParam n hn p.val.1 +
      p.val.2.1 • F.stereographicNormal normal n hn p.val.1 +
      p.val.2.2 • F.patchConormal normal n hn p.val.1 := rfl

variable {R : ℝ} (hc : F.toImmersedRegion.CurvatureBound normal R) (hR : 0 < R)

include hc hR in
/-- Complementary slackness makes the physical conormal term continuous
even at the disk origin. -/
theorem continuous_patchCappedMap (a : ℝ) :
    Continuous (F.patchCappedMap normal n hn : CappedDisk.Source (normalHyperplane n) a → Ambient d) :=
  CappedDisk.continuous_physicalMap _ _ _ (F.contDiff_stereographicBoundaryParam n hn).continuous
    (F.contDiff_stereographicNormal normal n hn).continuous
    (fun _ hv => (F.contDiffAt_patchConormal normal n hn hc hR hv).continuousAt) a

variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (hreach : HasReach
  (F.stereographicBoundaryParam n hn '' closedBall (0 : normalHyperplane n) 1) R)
variable {a : ℝ} (ha : 0 ≤ a) (haR : a < R)
include hc hR hTube hreach ha haR

/-- Every capped parameter has its prescribed actual canonical nearest foot. -/
theorem patchCappedMap_nearestFoot (p : CappedDisk.Source (normalHyperplane n) a) :
    NearestPoint.extension (F.isCompact_stereographicPatch n hn) R
      (F.patchCappedMap normal n hn p) = F.stereographicBoundaryParam n hn p.val.1 :=
  (F.patch_cappedDisplacement_nearest normal n hn hc hR hTube hreach p.property.1
    p.val.2.1 p.val.2.2 p.property.2.1 p.property.2.2.1 ha haR p.property.2.2.2).2.2.1

/-- The full curved capped source maps into the actual closed metric tube. -/
theorem patchCappedMap_mem_cthickening (p : CappedDisk.Source (normalHyperplane n) a) :
    F.patchCappedMap normal n hn p ∈
      cthickening a (F.stereographicBoundaryParam n hn '' closedBall (0 : normalHyperplane n) 1) := by
  have hd := (F.patch_cappedDisplacement_nearest normal n hn hc hR hTube hreach p.property.1
    p.val.2.1 p.val.2.2 p.property.2.1 p.property.2.2.1 ha haR p.property.2.2.2).1
  change dist (F.patchCappedMap normal n hn p) (F.stereographicBoundaryParam n hn p.val.1) =
    Real.sqrt (p.val.2.1^2+p.val.2.2^2) at hd
  apply mem_cthickening_of_dist_le _ (F.stereographicBoundaryParam n hn p.val.1) a
    (F.stereographicBoundaryParam n hn '' closedBall (0 : normalHyperplane n) 1)
    ⟨p.val.1,mem_closedBall_zero_iff.mpr p.property.1,rfl⟩
  rw [hd]
  exact (Real.sqrt_le_sqrt p.property.2.2.2).trans_eq (Real.sqrt_sq ha)

/-- Equal physical capped points have equal nearest feet and then equal
normal/conormal coefficients, including at the source origin. -/
theorem patchCappedMap_injective :
    Function.Injective (F.patchCappedMap normal n hn : CappedDisk.Source (normalHyperplane n) a → Ambient d) := by
  intro p q hpq
  have hbase : F.stereographicBoundaryParam n hn p.val.1 = F.stereographicBoundaryParam n hn q.val.1 := by
    rw [← F.patchCappedMap_nearestFoot normal n hn hc hR hTube hreach ha haR p,
      ← F.patchCappedMap_nearestFoot normal n hn hc hR hTube hreach ha haR q,hpq]
  have hv := F.stereographicBoundaryParam_injective n hn hbase
  have hcoeff : p.val.2.1 • F.stereographicNormal normal n hn p.val.1 +
      p.val.2.2 • F.patchConormal normal n hn p.val.1 =
      q.val.2.1 • F.stereographicNormal normal n hn p.val.1 +
      q.val.2.2 • F.patchConormal normal n hn p.val.1 := by
    simp only [patchCappedMap_apply,← hv,add_assoc] at hpq
    exact add_left_cancel hpq
  have hqcomp : q.val.2.2*(1-‖p.val.1‖) = 0 := by
    rw [hv]
    exact q.property.2.2.1
  obtain ⟨ht,hs⟩ := F.patchNormalCone_coefficients_unique normal n hn hc hR p.val.1
    p.property.2.2.1 hqcomp hcoeff
  exact Subtype.ext (Prod.ext hv (Prod.ext ht hs))

omit hTube hreach haR in
/-- Every point of the closed metric tube has actual capped parameters.
This direction needs compact nearest-point existence, but no tube injection
or reach hypothesis. -/
theorem exists_patchCappedMap_eq {z : Ambient d}
    (hz : z ∈ cthickening a
      (F.stereographicBoundaryParam n hn '' closedBall (0 : normalHyperplane n) 1)) :
    ∃ p : CappedDisk.Source (normalHyperplane n) a, F.patchCappedMap normal n hn p = z := by
  let S := F.stereographicBoundaryParam n hn '' closedBall (0 : normalHyperplane n) 1
  have hS : IsCompact S := F.isCompact_stereographicPatch n hn
  have hSnon : S.Nonempty := ⟨F.stereographicBoundaryParam n hn 0,0,by simp,rfl⟩
  obtain ⟨q,hq,hminEq⟩ := hS.exists_infDist_eq_dist hSnon z
  obtain ⟨v,hv,rfl⟩ := hq
  have hmin : ∀ y ∈ S, dist z (F.stereographicBoundaryParam n hn v) ≤ dist z y := by
    intro y hy
    rw [← hminEq]
    exact infDist_le_dist_of_mem hy
  have hnear : dist z (F.stereographicBoundaryParam n hn v) ≤ a := by
    change z ∈ cthickening a S at hz
    rw [hS.cthickening_eq_biUnion_closedBall ha] at hz
    obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp hz
    exact (hmin y hy).trans (mem_closedBall.mp hd)
  obtain ⟨t,s,hs,hcomp,hres,hnorm⟩ := F.nearest_patch_residual_cone normal n hn hc hR
    (mem_closedBall_zero_iff.mp hv) hmin
  have hsize : t^2+s^2 ≤ a^2 := by
    rw [← hnorm,← dist_eq_norm]
    exact (sq_le_sq₀ dist_nonneg ha).mpr hnear
  refine ⟨⟨(v,t,s),mem_closedBall_zero_iff.mp hv,hs,hcomp,hsize⟩,?_⟩
  change F.stereographicBoundaryParam n hn v + t • F.stereographicNormal normal n hn v +
    s • F.patchConormal normal n hn v = z
  rw [add_assoc,← hres]
  abel

/-- Exact equality with the actual closed metric patch neighborhood. -/
theorem range_patchCappedMap :
    range (F.patchCappedMap normal n hn : CappedDisk.Source (normalHyperplane n) a → Ambient d) =
      cthickening a (F.stereographicBoundaryParam n hn '' closedBall (0 : normalHyperplane n) 1) := by
  apply Subset.antisymm
  · rintro z ⟨p,rfl⟩
    exact F.patchCappedMap_mem_cthickening normal n hn hc hR hTube hreach ha haR p
  · intro z hz
    exact F.exists_patchCappedMap_eq normal n hn hc hR ha hz

/-- The same literal physical map with the proved metric-neighborhood codomain. -/
def patchCappedMapToNeighborhood (p : CappedDisk.Source (normalHyperplane n) a) :
    cthickening a (F.stereographicBoundaryParam n hn '' closedBall (0 : normalHyperplane n) 1) :=
  ⟨F.patchCappedMap normal n hn p,
    F.patchCappedMap_mem_cthickening normal n hn hc hR hTube hreach ha haR p⟩

theorem continuous_patchCappedMapToNeighborhood :
    Continuous (F.patchCappedMapToNeighborhood normal n hn hc hR hTube hreach ha haR) :=
  (F.continuous_patchCappedMap normal n hn hc hR a).subtype_mk _

theorem bijective_patchCappedMapToNeighborhood :
    Function.Bijective (F.patchCappedMapToNeighborhood normal n hn hc hR hTube hreach ha haR) := by
  constructor
  · intro p q he
    exact F.patchCappedMap_injective normal n hn hc hR hTube hreach ha haR (congrArg Subtype.val he)
  · intro z
    obtain ⟨p,hp⟩ := F.exists_patchCappedMap_eq normal n hn hc hR ha z.property
    exact ⟨p,Subtype.ext hp⟩

/-- The actual closed metric patch neighborhood is homeomorphic to the
compact curved capped-disk source, with its literal physical forward map. -/
def patchCappedHomeomorph :
    CappedDisk.Source (normalHyperplane n) a ≃ₜ
      cthickening a (F.stereographicBoundaryParam n hn '' closedBall (0 : normalHyperplane n) 1) :=
  (Equiv.ofBijective (F.patchCappedMapToNeighborhood normal n hn hc hR hTube hreach ha haR)
    (F.bijective_patchCappedMapToNeighborhood normal n hn hc hR hTube hreach ha haR)).toHomeomorphOfContinuousClosed
    (F.continuous_patchCappedMapToNeighborhood normal n hn hc hR hTube hreach ha haR)
    (F.continuous_patchCappedMapToNeighborhood normal n hn hc hR hTube hreach ha haR).isClosedMap

@[simp] theorem patchCappedHomeomorph_apply (p : CappedDisk.Source (normalHyperplane n) a) :
    (F.patchCappedHomeomorph normal n hn hc hR hTube hreach ha haR p).val =
      F.stereographicBoundaryParam n hn p.val.1 +
        p.val.2.1 • F.stereographicNormal normal n hn p.val.1 +
        p.val.2.2 • F.patchConormal normal n hn p.val.1 := rfl

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchCappedMap,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchCappedMap_apply,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_patchCappedMap,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchCappedMap_nearestFoot,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchCappedMap_mem_cthickening,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchCappedMap_injective,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_patchCappedMap_eq,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.range_patchCappedMap,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchCappedMapToNeighborhood,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_patchCappedMapToNeighborhood,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.bijective_patchCappedMapToNeighborhood,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchCappedHomeomorph,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchCappedHomeomorph_apply] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
