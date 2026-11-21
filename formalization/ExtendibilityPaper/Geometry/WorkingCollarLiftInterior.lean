import ExtendibilityPaper.Geometry.WorkingCollarLift

/-!
# Physical inverse charts throughout the interior of the working completion

Every point strictly above the outer cutoff has a genuine open physical
chart. This includes the entire closed completion at any narrower width.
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

namespace ImmersedRegion.LocalBoundaryGraph

/-- The inverse function theorem applies at every offset strictly inside R. -/
theorem offsetMap_exists_openPartialHomeomorph {y : N} {r : ℝ} (g : f.LocalBoundaryGraph normal y r)
    (hc : f.CurvatureBound normal R) (p : normalHyperplane (normal.map y) × ℝ)
    (hp : p.1 ∈ Metric.ball (f.projectedBoundary normal y y) r) (ht : |p.2| < R) :
    ∃ e : OpenPartialHomeomorph (normalHyperplane (normal.map y) × ℝ) (Ambient d),
      p ∈ e.source ∧ g.offsetMap = e := by
  let S := Metric.ball (f.projectedBoundary normal y y) r
  let A := f.ambientGraphDerivative normal y g.map S p.1
  let B := f.normalGraphDerivative normal y g.map S p.1
  have hA : HasFDerivAt (f.boundaryMap ∘ g.map) A p.1 :=
    (f.ambientGraph_hasFDerivWithinAt normal y g.smooth hp).hasFDerivAt
      (Metric.isOpen_ball.mem_nhds hp)
  have hB : HasFDerivAt (normal.map ∘ g.map) B p.1 :=
    (f.normalGraph_hasFDerivWithinAt normal y g.smooth hp).hasFDerivAt
      (Metric.isOpen_ball.mem_nhds hp)
  have hproj := f.ambientGraphDerivative_projection_eq_id normal y
    Metric.isOpen_ball.uniqueDiffOn g.smooth g.projection hp
  have hAi : Function.Injective A := by
    intro v w hvw
    have hh := congrArg (projectionToHyperplane (normal.map y) (normal.norm_one y)) hvw
    change ((projectionToHyperplane (normal.map y) (normal.norm_one y)).comp A) v =
      ((projectionToHyperplane (normal.map y) (normal.norm_one y)).comp A) w at hh
    rw [hproj] at hh
    exact hh
  have hAtan : ∀ v, inner ℝ (normal.map (g.map p.1)) (A v) = 0 :=
    f.ambientGraphDerivative_orthogonal normal y g.map S p.1
  have hBtan : ∀ v, inner ℝ (normal.map (g.map p.1)) (B v) = 0 :=
    unit_derivative_orthogonal hB (fun v => normal.norm_one (g.map v))
  have hD := hasFDerivAt_normalOffset hA hB (p := p)
  have hDi := joint_normalOffset_injective A B (normal.map (g.map p.1)) hAi
    (normal.norm_one _) hAtan hBtan ht (fun v => hc (g.map p.1) _)
  have hG : ContDiffAt ℝ ∞ g.offsetMap p :=
    ((g.offsetMap_contDiffOn univ) p ⟨hp, mem_univ _⟩).contDiffAt
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
  let e : (normalHyperplane (normal.map y) × ℝ) ≃L[ℝ] Ambient d :=
    ((jointNormalDerivative A B (normal.map (g.map p.1)) p.2).toLinearMap.linearEquivOfInjective
      hDi (normalFrame (normal.map y) (normal.norm_one y)).toLinearEquiv.finrank_eq).toContinuousLinearEquiv
  have he : HasFDerivAt g.offsetMap e.toContinuousLinearMap p := by
    convert! hD using 1
  exact ⟨hG.toOpenPartialHomeomorph g.offsetMap he (by simp),
    hG.mem_toOpenPartialHomeomorph_source he (by simp), rfl⟩

end ImmersedRegion.LocalBoundaryGraph

namespace WorkingCollar

/-- Each attached-strip point strictly before the outer cutoff has a
continuous physical inverse crossing the signed collar. -/
theorem exists_outer_openPartialHomeomorph
    [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
    (u : f.InnerNormalCollar normal R) (hc : f.CurvatureBound normal R)
    (hR : 0 < R) (a : ℝ) (ha : 0 < a) (haR : a < R)
    (n : N) (t : Icc (-a) 0) (ht : -a < t.val) :
    ∃ e : OpenPartialHomeomorph (Completion f.boundary a) (Ambient d),
      outer f.boundary a (n,t) ∈ e.source ∧ extendedMap f normal a = e := by
  let : CompactSpace N := f.boundary.compactSpace
  let : T2Space N := f.boundary.embedding.t2Space
  obtain ⟨g⟩ := hc.exists_uniform_boundaryGraph hR n
  let v := f.projectedBoundary normal n n
  let S := Metric.ball v (R / 8)
  have hv : v ∈ S := Metric.mem_ball_self (by positivity)
  obtain ⟨e, he0, he⟩ := g.offsetMap_exists_openPartialHomeomorph hc (v, -t.val) hv
    (by rw [abs_of_nonneg (neg_nonneg.mpr t.property.2)]; linarith)
  have hec : e (v, -t.val) = extendedMap f normal a (outer f.boundary a (n,t)) := by
    rw [← he, extendedMap_outer]
    simp only [ImmersedRegion.LocalBoundaryGraph.offsetMap, v, g.basepoint, neg_smul, sub_eq_add_neg]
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
  have hk0 : k (v, -t.val) = outer f.boundary a (n,t) := by
    dsimp only [k]
    rw [neg_neg, projIcc_of_mem hab (show t.val ∈ Icc (-a) (R / 2) from
      ⟨t.property.1, t.property.2.trans hb⟩)]
    rw [signedChart_of_nonpos u a (R / 2) _ t.property.2, g.basepoint]
  let s := e.target ∩ e.symm ⁻¹' T
  have hs : IsOpen s := e.continuousOn_symm.isOpen_inter_preimage e.open_target hT
  have hns : extendedMap f normal a (outer f.boundary a (n,t)) ∈ s := by
    rw [← hec]
    refine ⟨e.map_source he0, ?_⟩
    change e.symm (e (v, -t.val)) ∈ T
    rw [e.left_inv he0]
    exact ⟨hv, by constructor <;> linarith [t.property.2]⟩
  have hj : ContinuousOn (k ∘ e.symm) s :=
    hk.comp (e.continuousOn_symm.mono inter_subset_left) (fun _ hy => hy.2)
  have hright (y : Ambient d) (hy : y ∈ s) :
      extendedMap f normal a ((k ∘ e.symm) y) = y := by
    change extendedMap f normal a (k (e.symm y)) = y
    rw [hkformula _ hy.2, he]
    exact e.right_inv hy.1
  have hjn : (k ∘ e.symm) (extendedMap f normal a (outer f.boundary a (n,t))) =
      outer f.boundary a (n,t) := by
    change k (e.symm (extendedMap f normal a (outer f.boundary a (n,t)))) = _
    rw [← hec, e.left_inv he0]
    exact hk0
  exact exists_openPartialHomeomorph_of_local_section (continuous_extendedMap f normal a)
    (extendedMap_isLocallyInjective u hc hR a ha.le haR _) hs hns _ hj hright hjn

variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]

/-- Every point strictly inside the outer cutoff has an open inverse chart. -/
theorem exists_interior_openPartialHomeomorph
    (u : f.InnerNormalCollar normal R) (hc : f.CurvatureBound normal R)
    (hR : 0 < R) (a : ℝ) (ha : 0 < a) (haR : a < R)
    (z : Completion f.boundary a) (hz : -a < z.val.2) :
    ∃ e : OpenPartialHomeomorph (Completion f.boundary a) (Ambient d),
      z ∈ e.source ∧ extendedMap f normal a = e := by
  obtain ⟨z, rfl⟩ := cover_surjective f.boundary a z
  cases z with
  | inl x => exact exists_original_openPartialHomeomorph u hc hR a ha haR x
  | inr z => exact exists_outer_openPartialHomeomorph u hc hR a ha haR z.1 z.2 hz

end WorkingCollar

namespace TameParameterSpace.Point
variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N}

/-- The whole strict interior of the actual completion is covered by physical charts. -/
theorem exists_interior_openPartialHomeomorph (p : Point b R)
    (a : ℝ) (ha : 0 < a) (haR : a < R)
    (z : WorkingCollar.Completion b a) (hz : -a < z.val.2) :
    ∃ e : OpenPartialHomeomorph (WorkingCollar.Completion b a) (Ambient d),
      z ∈ e.source ∧ p.completedMap a = e := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  exact WorkingCollar.exists_interior_openPartialHomeomorph hu.some hc hR a ha haR z hz

end TameParameterSpace.Point
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.offsetMap_exists_openPartialHomeomorph,
      ``ExtendibilityPaper.Geometry.WorkingCollar.exists_outer_openPartialHomeomorph,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_interior_openPartialHomeomorph] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
