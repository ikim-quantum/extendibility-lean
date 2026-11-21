import ExtendibilityPaper.Geometry.WorkingCollarLiftSupport

/-!
# Physical inverse charts around the original source in its working collar

The inward collar and the attached outward strip give a continuous inverse
branch across every seam point. The inverse function theorem supplies the
branch at interior points. Local injectivity upgrades these branches to open
physical charts; no manifold structure on the completion is assumed.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

namespace WorkingCollar

/-- An actual continuous physical inverse branch crossing the attachment seam. -/
theorem exists_local_section_boundary [CompactSpace N] [T2Space N]
    (u : f.InnerNormalCollar normal R) (hc : f.CurvatureBound normal R)
    (hR : 0 < R) (a : ℝ) (ha : 0 < a) (n : N) :
    ∃ (s : Set (Ambient d)) (j : Ambient d → Completion f.boundary a),
      IsOpen s ∧ f.boundaryMap n ∈ s ∧ ContinuousOn j s ∧
      (∀ y ∈ s, extendedMap f normal a (j y) = y) ∧
      j (f.boundaryMap n) = original f.boundary a (f.boundary.inclusion n) := by
  obtain ⟨g⟩ := hc.exists_uniform_boundaryGraph hR n
  let v := f.projectedBoundary normal n n
  let S := Metric.ball v (R / 8)
  have hv : v ∈ S := Metric.mem_ball_self (by positivity)
  obtain ⟨e, he0, he⟩ := g.offsetMap_isLocalHomeomorphOn hc hR (v, 0)
    ⟨hv, by constructor <;> linarith⟩
  have hec : e (v, 0) = f.boundaryMap n := by
    rw [← he]
    exact g.offsetMap_center
  have hb : 0 ≤ R / 2 := by positivity
  have hbR : R / 2 < R := by linarith
  have hab : -a ≤ R / 2 := by linarith
  let k : normalHyperplane (normal.map n) × ℝ → Completion f.boundary a :=
    fun p => signedChart u a (R / 2) (g.map p.1, projIcc (-a) (R / 2) hab (-p.2))
  let T := S ×ˢ Ioo (-R / 2) a
  have hT : IsOpen T := Metric.isOpen_ball.prod isOpen_Ioo
  have hk : ContinuousOn k T := by
    apply (continuous_signedChart u a (R / 2) hb hbR).comp_continuousOn
    apply ContinuousOn.prodMk
    · exact g.smooth.continuousOn.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    · exact (continuous_projIcc.comp continuous_snd.neg).continuousOn
  have hkformula (p : normalHyperplane (normal.map n) × ℝ) (hp : p ∈ T) :
      extendedMap f normal a (k p) = g.offsetMap p := by
    dsimp only [k]
    rw [extendedMap_signedChart u a (R / 2) hb hbR,
      projIcc_of_mem hab (show -p.2 ∈ Icc (-a) (R / 2) by
        constructor <;> linarith [hp.2.1, hp.2.2])]
    simp only [ImmersedRegion.LocalBoundaryGraph.offsetMap, neg_smul, sub_neg_eq_add]
  have hk0 : k (v, 0) = original f.boundary a (f.boundary.inclusion n) := by
    dsimp only [k]
    rw [neg_zero, projIcc_of_mem hab (show (0 : ℝ) ∈ Icc (-a) (R / 2) by
      constructor <;> linarith)]
    rw [signedChart_of_nonpos u a (R / 2) _ le_rfl, g.basepoint]
    exact outer_zero f.boundary a ha.le n
  let s := e.target ∩ e.symm ⁻¹' T
  have hs : IsOpen s := e.continuousOn_symm.isOpen_inter_preimage e.open_target hT
  have hns : f.boundaryMap n ∈ s := by
    rw [← hec]
    refine ⟨e.map_source he0, ?_⟩
    change e.symm (e (v, 0)) ∈ T
    rw [e.left_inv he0]
    exact ⟨hv, by constructor <;> linarith⟩
  refine ⟨s, k ∘ e.symm, hs, hns, ?_, ?_, ?_⟩
  · exact hk.comp (e.continuousOn_symm.mono inter_subset_left) (fun _ hy => hy.2)
  · intro y hy
    change extendedMap f normal a (k (e.symm y)) = y
    rw [hkformula _ hy.2, he]
    exact e.right_inv hy.1
  · change k (e.symm (f.boundaryMap n)) = _
    rw [← hec, e.left_inv he0]
    exact hk0

variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]

/-- Every original source point has an actual open physical inverse chart
inside the positive-width working completion. -/
theorem exists_original_openPartialHomeomorph
    (u : f.InnerNormalCollar normal R) (hc : f.CurvatureBound normal R)
    (hR : 0 < R) (a : ℝ) (ha : 0 < a) (haR : a < R) (x : M) :
    ∃ e : OpenPartialHomeomorph (Completion f.boundary a) (Ambient d),
      original f.boundary a x ∈ e.source ∧ extendedMap f normal a = e := by
  let : CompactSpace N := f.boundary.compactSpace
  let : T2Space N := f.boundary.embedding.t2Space
  have hi := extendedMap_isLocallyInjective u hc hR a ha.le haR
  by_cases hx : x ∈ range f.boundary.inclusion
  · obtain ⟨n, rfl⟩ := hx
    obtain ⟨s, j, hs, hns, hj, hr, hjn⟩ := exists_local_section_boundary u hc hR a ha n
    apply exists_openPartialHomeomorph_of_local_section
      (continuous_extendedMap f normal a) (hi _) hs
    · simpa only [extendedMap_original, ImmersedRegion.boundaryMap, ContMDiffMap.comp_apply] using hns
    · exact hj
    · exact hr
    · simpa only [extendedMap_original, ImmersedRegion.boundaryMap, ContMDiffMap.comp_apply] using hjn
  · obtain ⟨s, g, hs, hxs, hg, hr, hgx⟩ := f.exists_local_section_of_interior x hx
    apply exists_openPartialHomeomorph_of_local_section
      (continuous_extendedMap f normal a) (hi _) hs (g := original f.boundary a ∘ g)
    · simpa only [extendedMap_original] using hxs
    · exact (continuous_original f.boundary a).comp_continuousOn hg
    · intro y hy
      simpa only [Function.comp_apply, extendedMap_original] using hr y hy
    · simp only [Function.comp_apply, extendedMap_original, hgx]

/-- Physical ball charts may be chosen entirely inside any positive smaller
outward width. Their existence is derived from curvature and the inward collar. -/
theorem exists_original_ball_chart
    (u : f.InnerNormalCollar normal R) (hc : f.CurvatureBound normal R)
    (hR : 0 < R) (a : ℝ) (ha : 0 < a) (haR : a < R)
    (δ : ℝ) (hδ : 0 < δ) (x : M) :
    ∃ r : ℝ, 0 < r ∧
      ∃ e : OpenPartialHomeomorph (Completion f.boundary a) (Ambient d),
        original f.boundary a x ∈ e.source ∧ extendedMap f normal a = e ∧
        e.target = Metric.ball (f.map x) r ∧ e.source ⊆ {z | -δ < z.val.2} := by
  obtain ⟨e, hxe, he⟩ := exists_original_openPartialHomeomorph u hc hR a ha haR x
  have hU : IsOpen {z : Completion f.boundary a | -δ < z.val.2} :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
  have hxU : original f.boundary a x ∈ {z : Completion f.boundary a | -δ < z.val.2} := by
    change -δ < 0
    linarith
  obtain ⟨r, hr, q, hxq, hqe, hqt, hqU⟩ :=
    OpenPartialHomeomorph.exists_ball_restriction e hxe hU hxU
  refine ⟨r, hr, q, hxq, he.trans hqe.symm, ?_, hqU⟩
  rw [hqt, ← he, extendedMap_original]

end WorkingCollar

namespace TameParameterSpace.Point

variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N}

/-- Each original source point of a tame parameter has a physical open-ball
chart in its completed source, with any requested positive collar margin. -/
theorem exists_original_ball_chart (p : Point b R)
    (a : ℝ) (ha : 0 < a) (haR : a < R) (δ : ℝ) (hδ : 0 < δ) (x : M) :
    ∃ r : ℝ, 0 < r ∧
      ∃ e : OpenPartialHomeomorph (WorkingCollar.Completion b a) (Ambient d),
        WorkingCollar.original b a x ∈ e.source ∧ p.completedMap a = e ∧
        e.target = Metric.ball (p.f.map x) r ∧ e.source ⊆ {z | -δ < z.val.2} := by
  rcases p with ⟨f, h, n, hr, hc, hu⟩
  cases h
  exact WorkingCollar.exists_original_ball_chart hu.some hc hr a ha haR δ hδ x

end TameParameterSpace.Point
end ExtendibilityPaper.Geometry
