import ExtendibilityPaper.SectionNine.BridgeCapMaterialHandleSide
import ExtendibilityPaper.Geometry.WorkingCollarLocal

/-! # The actual outer collar along an annulus–tube rim

The annulus occupies its entire physical shell. Near any compact set of
material boundary points on that sheet strictly inside the outer filling, a
positive exterior collar on the completed source must therefore lie in the
open inner filling. This tests the smooth boundary of the whole bridge
directly, including at a tangential attachment. No tube chart is used. -/
noncomputable section
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar

variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ} (p : Point b R)

/-- The same width and the same boundary neighborhood work along the entire
compact rim. The conclusion allows other physical sheets of the immersion
to meet either ball. -/
theorem exists_outer_collar_inside_filling {A : Set M} (hA : IsCompact A)
    (inj : InjOn p.f.map A) {F G : Set (Ambient d)}
    (shell : p.f.map '' A = F \ interior G) {D : Set N} (hD : IsCompact D)
    (onA : ∀ n∈D, b.inclusion n∈A) (inF : ∀ n∈D, p.f.map (b.inclusion n)∈interior F) :
    ∃ U : Set N, IsOpen U ∧ D ⊆ U ∧ ∃ ε : ℝ, 0 < ε ∧ ε < R ∧
      ∀ n∈U, ∀ t∈Ioo 0 ε, p.f.map (b.inclusion n) + t • p.normal.map n ∈ interior G := by
  let a := R/2
  have ha : 0 < a := half_pos p.positive
  have haR : a < R := half_lt_self p.positive
  let B := original b a '' A
  have compactB : IsCompact B := hA.image (continuous_original b a)
  have injB : InjOn (p.completedMap a) B := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    exact congrArg _ (inj hx hy (by simpa only [p.completedMap_original] using eq))
  obtain ⟨O,op,inc,it⟩ := exists_open_injective_neighborhood (p.continuous_completedMap a)
    (p.completedMap_isLocallyInjective a ha.le haR) compactB injB
  let z : Icc (-a) 0 := ⟨0,by constructor <;> linarith⟩
  let V := outer b a ⁻¹' (O ∩ p.completedMap a ⁻¹' interior F)
  have openV : IsOpen V := (op.inter (isOpen_interior.preimage (p.continuous_completedMap a))).preimage
    (continuous_outer b a)
  have atZero : D ×ˢ {z} ⊆ V := by
    rintro ⟨n,t⟩ ⟨hn,ht⟩
    have ht' : t=z := ht
    subst t
    change outer b a (n,z) ∈ O ∩ _
    rw [show outer b a (n,z) = original b a (b.inclusion n) from outer_zero b a ha.le n]
    exact ⟨inc (mem_image_of_mem _ (onA n hn)),by simpa using inF n hn⟩
  obtain ⟨U,J,hU,hJ,hDU,hzero,hprod⟩ := generalized_tube_lemma hD isCompact_singleton openV atZero
  obtain ⟨η,hη,ballJ⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds (hzero (mem_singleton z)))
  refine ⟨U,hU,hDU,min η a,lt_min hη ha,(min_le_right _ _).trans_lt haR,?_⟩
  intro n hn t ht
  let s : Icc (-a) 0 := ⟨-t,⟨neg_le_neg (ht.2.trans_le (min_le_right _ _)).le,neg_nonpos.mpr ht.1.le⟩⟩
  have sj : s∈J := ballJ (by
    change dist (-t) 0 < η
    simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2.trans_le (min_le_left η a))
  have win : outer b a (n,s)∈O ∧ p.completedMap a (outer b a (n,s))∈interior F :=
    hprod (Set.mk_mem_prod hn sj)
  have inward : p.completedMap a (outer b a (n,s))∈interior G := by
    by_contra h
    obtain ⟨y,hy,eq⟩ := (shell.symm ▸ (show p.completedMap a (outer b a (n,s))∈F \ interior G
      from ⟨interior_subset win.2,h⟩))
    have same : original b a y = outer b a (n,s) :=
      it (inc (mem_image_of_mem _ hy)) win.1 ((p.completedMap_original a y).trans eq)
    have depth : (0:ℝ) = -t := congrArg (fun q : Completion b a => q.val.2) same
    linarith [ht.1]
  simpa only [p.completedMap_outer, s, neg_smul, sub_neg_eq_add] using inward

/-- The actual bridge boundary near the whole rim lies in the closed inner
filling, including at nearby boundary points outside the original annulus. -/
theorem exists_boundary_neighborhood_inside_filling {A : Set M} (hA : IsCompact A)
    (inj : InjOn p.f.map A) {F G : Set (Ambient d)} (closedG : IsClosed G)
    (shell : p.f.map '' A = F \ interior G) {D : Set N} (hD : IsCompact D)
    (onA : ∀ n∈D, b.inclusion n∈A) (inF : ∀ n∈D, p.f.map (b.inclusion n)∈interior F) :
    ∃ U : Set N, IsOpen U ∧ D ⊆ U ∧ MapsTo (p.f.map ∘ b.inclusion) U G := by
  obtain ⟨U,op,inc,ε,hε,-,ray⟩ := exists_outer_collar_inside_filling p hA inj shell hD onA inF
  refine ⟨U,op,inc,fun n hn => ?_⟩
  let x := p.f.map (b.inclusion n)
  have tend : Tendsto (fun t : ℝ => x+t • p.normal.map n) (𝓝[>] 0) (𝓝 x) := by
    have c : Continuous (fun t : ℝ => x+t • p.normal.map n) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  apply closedG.mem_of_tendsto tend
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hε)] with t ht hlt
  exact interior_subset (ray n hn t ⟨ht,hlt⟩)

end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.exists_outer_collar_inside_filling
