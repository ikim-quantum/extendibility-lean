import ExtendibilityPaper.Geometry.SmoothDiskHostReadoutNearbyCollar
import ExtendibilityPaper.Geometry.WorkingCollarNearbyDeepCover

/-! The collar used for the Section 9 vacuum condition is a subset of the
material source, including depth zero and excluding depth R/2.  Nearby
Section 7 lifts keep its entire closure in a larger band on the same sheet. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {b : SmoothBoundary d M N} {R : ℝ}

def materialBand (p : Point b R) (S : Set N) (T : ℝ) : Set M :=
  p.collar.chart '' {z | z.1 ∈ S ∧ ImmersedRegion.collarParameter z < T}

abbrev halfCollar (p : Point b R) (S : Set N) := materialBand p S (R/2)

theorem isOpen_materialBand (p : Point b R) {S : Set N} (hS : IsOpen S) {T : ℝ} (hT : T≤R) :
    IsOpen (materialBand p S T) := by
  apply p.collar.chart.isOpen_image_of_subset_source
  · apply (hS.preimage continuous_fst).inter
    change IsOpen {z : N × EuclideanHalfSpace 1 | ImmersedRegion.collarParameter z < T}
    apply isOpen_lt _ continuous_const
    unfold ImmersedRegion.collarParameter
    fun_prop
  · intro z hz
    rw [p.collar.source_eq]
    exact hz.2.trans_le hT

theorem disjoint_materialBand (p : Point b R) {S D : Set N} (h : Disjoint S D)
    {T : ℝ} (hT : T≤R) : Disjoint (materialBand p S T) (materialBand p D T) := by
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
  have eq := p.collar.chart.injOn (x₁:=w) (x₂:=z)
    (by rw [p.collar.source_eq]; exact hw.2.trans_le hT)
    (by rw [p.collar.source_eq]; exact hz.2.trans_le hT) he
  exact disjoint_left.mp h hz.1 (eq ▸ hw.1)

theorem mem_materialBand {p : Point b R} {S : Set N} {T t : ℝ} {n : N}
    (hn : n∈S) (ht : 0≤t) (htT : t<T) :
    p.collar.chart (n,inwardHalf t)∈materialBand p S T :=
  ⟨(n,inwardHalf t),⟨hn,by change max 0 t < T; rwa [max_eq_right ht]⟩,rfl⟩

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]

/-- One time mesh controls the physical displacement of every point,
including the inner rim of the collar, for both labeled components. -/
theorem uniform_step (γ : C(unitInterval,Point b R)) {ε : ℝ} (hε : 0<ε) :
    ∃η>0, ∀s t : unitInterval, dist s t<η → ∀z : N × Icc (0:ℝ) (R/2),
      dist ((γ s).f.map ((γ s).inwardStrip (R/2) z))
        ((γ t).f.map ((γ t).inwardStrip (R/2) z))<ε := by
  let : CompactSpace N := b.compactSpace
  have hc := CompactSpace.uniformContinuous_of_continuous
    ((Point.continuous_inwardPhysicalContinuous (b:=b) (R:=R) (R/2)).comp γ.continuous)
  obtain ⟨η,hη,h⟩ := Metric.uniformContinuous_iff.mp hc ε hε
  refine ⟨η,hη,fun s t hst z => ?_⟩
  have hR := (γ s).positive
  rw [(γ s).map_inwardStrip (by linarith) z,(γ t).map_inwardStrip (by linarith) z]
  exact (ContinuousMap.dist_apply_le_dist (f:=(γ s).inwardPhysicalContinuous (R/2))
    (g:=(γ t).inwardPhysicalContinuous (R/2)) z).trans_lt (h hst)

/-- A Section 7 comparison of a nearby bridge into a fixed working
completion places the moving collar inside the buffered band over the
same labeled component, for every positive inward margin. -/
theorem eventually_same_component (p : Point b R) {S : Set N} (hS : IsClopen S)
    {T a c : ℝ} (hT : R/2<T) (hTR : T≤R) (hca : c≤a)
    {W : Set (Point b R)} (hp : p∈W)
    (E : W × Completion b c → Completion b a) (hE : Continuous E)
    (base : ∀x, E (⟨p,hp⟩,x)=inclusion hca x) :
    ∀ᶠ q : W in 𝓝 (⟨p,hp⟩ : W), ∀z : S × Icc (0:ℝ) (R/2),
      (E (q,original b c (q.val.inwardStrip (R/2) (z.1,z.2)))).val.1 ∈ materialBand p S T := by
  let : CompactSpace N := b.compactSpace
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS.isClosed.isCompact
  have hR := p.positive
  let L (q : W) (z : S × Icc (0:ℝ) (R/2)) :=
    (E (q,original b c (q.val.inwardStrip (R/2) (z.1,z.2)))).val.1
  have ctl : Continuous (fun qz : W × (S × Icc (0:ℝ) (R/2)) =>
      qz.1.val.inwardStrip (R/2) (qz.2.1.val,qz.2.2)) :=
    (Point.continuous_inwardStrip_joint (by linarith : 0≤R/2) (by linarith : R/2<R)).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_subtype_val.comp continuous_snd.fst).prodMk continuous_snd.snd))
  have cL : Continuous (fun qz : W × (S × Icc (0:ℝ) (R/2)) => L qz.1 qz.2) :=
    (continuous_fst.comp continuous_subtype_val).comp
      (hE.comp (continuous_fst.prodMk ((continuous_original b c).comp ctl)))
  apply eventually_mapsTo_open_of_compact L cL _ (isOpen_materialBand p hS.isOpen hTR)
  intro z
  dsimp only [L]
  rw [base]
  exact mem_materialBand z.1.property z.2.property.1 (z.2.property.2.trans_lt hT)

end ExtendibilityPaper.SectionNine.GeometricCollar
