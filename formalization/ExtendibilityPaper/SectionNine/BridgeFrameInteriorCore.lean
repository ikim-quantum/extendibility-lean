import ExtendibilityPaper.SectionNine.BridgeFrameFromFaces
import ExtendibilityPaper.Geometry.ImmersionTopology

/-! Local coordinates of an interior material tube core, shared by all
physical immersions of the source. A marked cap's physical side can be
read from these coordinates under any such immersion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M] {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f h : ImmersedRegion d M N} {a b : MarkedAnnularEnd f} {c e : MarkedAnnularEnd h} {profile : MaterialTubeProfile}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]

/-- A source chart only on a neighborhood of the core, including its two
attaching centers in the *interior* of the glued source. -/
structure InteriorCoreChart (B : MaterialBridgeChart a b profile V) where
  eval : ℝ × V → M
  domain : Set (ℝ × V)
  open_domain : IsOpen domain
  core : ∀ s∈Icc (0:ℝ) 1, (s,0)∈domain
  smooth : ContMDiffOn 𝓘(ℝ,ℝ × V) (𝓡∂ d) ∞ eval domain
  regular : ∀ z∈domain, Injective (mfderiv 𝓘(ℝ,ℝ × V) (𝓡∂ d) eval z)
  inverse : ∀ x∈B.pieces.tube, B.charts.chart x∈domain → eval (B.charts.chart x)=x
  neck : B.charts.neck⊆B.pieces.tube
  near_in : a.mark (B.nearPoint,0)∈B.pieces.tube
  far_in : b.mark (B.farPoint,0)∈B.pieces.tube
  near_coord : B.charts.chart (a.mark (B.nearPoint,0))=0
  far_coord : B.charts.chart (b.mark (B.farPoint,0))=(1,0)
  near_side : ∀ᶠ z in 𝓝 (0:ℝ × V), eval z∈a.source ↔ z.1≤0
  far_side : ∀ᶠ z in 𝓝 ((1,0) : ℝ × V), eval z∈b.source ↔ 1≤z.1

private theorem cap_occupancy_near (a : MarkedAnnularEnd h) {x : M} (hx : x∈a.source) :
    ∀ᶠ y in 𝓝 x, h.map y∈range a.annulus.map ↔ y∈a.source := by
  have hinj : InjOn h.map a.source := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ he
    rw [a.physical,a.physical] at he; exact congrArg a.mark (a.embedded he)
  obtain ⟨U,hU,hKU,inj⟩ := hinj.exists_isOpen_superset a.compact_source (fun _ _ => h.map.contMDiff.continuous.continuousAt)
    (fun x _ => by obtain ⟨U,ho,hm,hi⟩ := h.isLocallyInjective x; exact ⟨U,ho.mem_nhds hm,hi⟩)
  rw [←marked_shell_image]
  filter_upwards [hU.mem_nhds (hKU hx)] with y hy
  constructor
  · rintro ⟨z,hz,he⟩; exact inj (hKU hz) hy he ▸ hz
  · exact fun h => mem_image_of_mem _ h

theorem InteriorCoreChart.physical_sides {B : MaterialBridgeChart a b profile V} (C : InteriorCoreChart B)
    (c e : MarkedAnnularEnd h) (hn : a.mark=c.mark) (hf : b.mark=e.mark) :
    C.eval 0=c.mark (B.nearPoint,0) ∧ C.eval (1,0)=e.mark (B.farPoint,0) ∧
      (∀ᶠ z in 𝓝 (0:ℝ × V), h.map (C.eval z)∈range c.annulus.map ↔ z.1≤0) ∧
      ∀ᶠ z in 𝓝 ((1,0) : ℝ × V), h.map (C.eval z)∈range e.annulus.map ↔ 1≤z.1 := by
  have h₀ := C.core 0 (by constructor <;> norm_num)
  have h₁ := C.core 1 (by constructor <;> norm_num)
  have n : C.eval 0=c.mark (B.nearPoint,0) := by
    have h := C.inverse _ C.near_in (C.near_coord ▸ h₀)
    rw [C.near_coord] at h
    exact h.trans (by rw [hn])
  have m : C.eval (1,0)=e.mark (B.farPoint,0) := by
    have h := C.inverse _ C.far_in (C.far_coord ▸ h₁)
    rw [C.far_coord] at h
    exact h.trans (by rw [hf])
  refine ⟨n,m,?_,?_⟩
  · have cp := ((C.smooth _ h₀).contMDiffAt (C.open_domain.mem_nhds h₀)).continuousAt
    filter_upwards [cp.eventually (cap_occupancy_near c (n ▸ mem_range_self _)),C.near_side] with z hz ht
    exact hz.trans (by simpa only [MarkedAnnularEnd.source,hn] using ht)
  · have cp := ((C.smooth _ h₁).contMDiffAt (C.open_domain.mem_nhds h₁)).continuousAt
    filter_upwards [cp.eventually (cap_occupancy_near e (m ▸ mem_range_self _)),C.far_side] with z hz ht
    exact hz.trans (by simpa only [MarkedAnnularEnd.source,hf] using ht)

end ExtendibilityPaper.SectionNine.BridgeFrame
