import ExtendibilityPaper.SectionNine.BridgeGeometricCollarSectors
import ExtendibilityPaper.Geometry.ProtectedInnerCollar

/-! A single closed readout width realizes the exact half-open quantum
registers of both collars at both endpoints. This includes arbitrary spins
on the excluded inner rims and coincident images of distinct sheets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open Geometry TameParameterSpace WorkingCollar TameStateFamily
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R a : ℝ} (H : AmbientSpinSystem (Ambient d))
  (ha : 0≤a) (haR : a<R)

theorem eventually_closed_register (p : Point b R) (S : Set N) :
    ∀ᶠ w in 𝓝[<] (R/2), (workingSource H p a ha haR).regionSites
      (original b a '' ProtectedInnerCollar.region p S w) =
      (workingSource H p a ha haR).regionSites (occurrence p a S) := by
  let s := workingSource H p a ha haR
  have small : ∀ᶠ w in 𝓝[<] (R/2), w<R/2 := self_mem_nhdsWithin
  have pt (x : s.Occurrence) : ∀ᶠ w in 𝓝[<] (R/2),
      x.val.2∈original b a '' ProtectedInnerCollar.region p S w ↔ x.val.2∈occurrence p a S := by
    by_cases mem : x.val.2∈occurrence p a S
    · obtain ⟨m,⟨z,hz,rfl⟩,hx⟩ := mem
      filter_upwards [(lt_mem_nhds hz.2).filter_mono nhdsWithin_le_nhds] with w hw
      refine ⟨fun _ => ⟨_,⟨z,hz,rfl⟩,hx⟩,fun _ => ⟨_,?_,hx⟩⟩
      rw [ProtectedInnerCollar.region_eq_chart_image]
      exact ⟨z,⟨hz.1,hw.le⟩,rfl⟩
    · filter_upwards [small] with w hw
      refine ⟨?_,fun h => (mem h).elim⟩
      rintro ⟨m,hm,eq⟩
      rw [ProtectedInnerCollar.region_eq_chart_image] at hm
      obtain ⟨z,hz,rfl⟩ := hm
      exact ⟨_,⟨z,⟨hz.1,hz.2.trans_lt hw⟩,rfl⟩,eq⟩
  filter_upwards [eventually_all.mpr pt] with w hw
  ext x
  exact ((s.mem_regionSites _ x).trans (hw x)).trans (s.mem_regionSites _ x).symm

theorem common_closed_endpoint_registers (p : Bool → Point b R) (S : Bool → Bool → Set N)
    {lo : ℝ} (hlo : lo<R/2) :
    ∃ w∈Ioo lo (R/2), ∀e i, (workingSource H (p e) a ha haR).regionSites
      (original b a '' ProtectedInnerCollar.region (p e) (S e i) w) =
      (workingSource H (p e) a ha haR).regionSites (occurrence (p e) a (S e i)) := by
  have h := eventually_all.mpr fun e => eventually_all.mpr fun i =>
    eventually_closed_register H ha haR (p e) (S e i)
  have inside : ∀ᶠ w in 𝓝[<] (R/2), w∈Ioo lo (R/2) :=
    ((lt_mem_nhds hlo).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  exact (inside.and h).exists

end ExtendibilityPaper.SectionNine.GeometricCollar
