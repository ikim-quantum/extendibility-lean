import ExtendibilityPaper.Geometry.RawNormalTubeSmoothInverse
import ExtendibilityPaper.SectionEight.SeamCover

/-! The signed height differential on any immersed seam sheet has norm one.
Only a chart on the chosen sheet is used, even at self-intersections of the
physical immersion. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open Geometry Geometry.ImmersedRegion Geometry.WorkingCollar Set Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

variable {d : ℕ} [NeZero d]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡 (d-1)) ∞ N]
  {f : ImmersedRegion d M N} {n : f.UnitNormal} {R r : ℝ} {y : N}

/-- In a local inverse of the signed tube, the vertical coordinate has
differential given by the unit conormal to the sheet at its foot. -/
theorem inverse_height_derivative (g : f.LocalBoundaryGraph n y r)
    (hc : f.CurvatureBound n R) (p : normalHyperplane (n.map y) × ℝ)
    (hp : p.1 ∈ Metric.ball (f.projectedBoundary n y y) r) (ht : |p.2| < R) :
    ∃ e : OpenPartialHomeomorph (normalHyperplane (n.map y) × ℝ) (Ambient d),
      p ∈ e.source ∧ g.offsetMap = e ∧
      HasFDerivAt (fun z => (e.symm z).2) (innerSL ℝ (n.map (g.map p.1))) (g.offsetMap p) := by
  obtain ⟨e,he,eq,hd⟩ := g.offsetMap_exists_smooth_inverse hc p hp ht
  refine ⟨e,he,eq,?_⟩
  let S := Metric.ball (f.projectedBoundary n y y) r
  let A := f.ambientGraphDerivative n y g.map S p.1
  let B := f.normalGraphDerivative n y g.map S p.1
  let a := n.map (g.map p.1)
  have hA : HasFDerivAt (f.boundaryMap ∘ g.map) A p.1 :=
    (f.ambientGraph_hasFDerivWithinAt n y g.smooth hp).hasFDerivAt (Metric.isOpen_ball.mem_nhds hp)
  have hB : HasFDerivAt (n.map ∘ g.map) B p.1 :=
    (f.normalGraph_hasFDerivWithinAt n y g.smooth hp).hasFDerivAt (Metric.isOpen_ball.mem_nhds hp)
  let D := jointNormalDerivative A B a p.2
  have hD : HasFDerivAt g.offsetMap D p := hasFDerivAt_normalOffset hA hB
  have horth (v : normalHyperplane (n.map y) × ℝ) : inner ℝ a (D v) = v.2 := by
    change inner ℝ a (jointNormalDerivative A B a p.2 v) = _
    simp only [jointNormalDerivative_apply,inner_add_right,inner_smul_right]
    rw [show inner ℝ a (A v.1) = 0 from f.ambientGraphDerivative_orthogonal n y g.map S p.1 v.1,
      show inner ℝ a (B v.1) = 0 from unit_derivative_orthogonal hB (fun z => n.norm_one (g.map z)) v.1,
      real_inner_self_eq_norm_sq, show ‖a‖ = 1 from n.norm_one _]
    ring
  let u := g.offsetMap p
  let K := fderiv ℝ e.symm u
  have hK : HasFDerivAt e.symm K u := (hd.differentiableAt (by simp)).hasFDerivAt
  have hu : u ∈ e.target := by simpa only [u,eq] using e.map_source he
  have hback : e.symm u = p := by simpa only [u,eq] using e.left_inv he
  have hID := (hback ▸ hD : HasFDerivAt g.offsetMap D (e.symm u)).comp u hK
  have hright : g.offsetMap ∘ e.symm =ᶠ[𝓝 u] id := by
    filter_upwards [e.open_target.mem_nhds hu] with q hq
    exact eq ▸ e.right_inv hq
  have hi := hID.unique ((hasFDerivAt_id u).congr_of_eventuallyEq hright)
  have H := (hasFDerivAt_snd (p := e.symm u)).comp u hK
  convert H using 1 <;> try rfl
  ext v
  have hv := congrArg (fun L : Ambient d →L[ℝ] Ambient d => L v) hi
  change D (K v) = v at hv
  change inner ℝ a v = (K v).2
  exact (congrArg (inner ℝ a) hv).symm.trans (horth _)

/-- A physical representative of height is valid on a whole source
neighborhood and uses only the chosen boundary sheet. -/
theorem sheet_height_local [CompactSpace N] [T2Space N]
    (hc : f.CurvatureBound n R) (hR : 0 < R) (y : N) (t : ℝ) (ht : |t| < R) :
    ∃ H : Ambient d → ℝ, HasFDerivAt H (innerSL ℝ (n.map y)) (normalTube f n (y,t)) ∧
      ∀ᶠ q in 𝓝 (y,t), H (normalTube f n q) = q.2 := by
  obtain ⟨g⟩ := hc.exists_uniform_boundaryGraph hR y
  let A := Metric.ball (f.projectedBoundary n y y) (R/8)
  let v : A := ⟨f.projectedBoundary n y y,Metric.mem_ball_self (by positivity)⟩
  let p := (v.val,t)
  obtain ⟨e,he,eq,hd⟩ := inverse_height_derivative g hc p v.property ht
  have hv : g.map v.val = y := g.basepoint
  refine ⟨fun z => (e.symm z).2,?_,?_⟩
  · change HasFDerivAt _ (innerSL ℝ (n.map (g.map v.val))) (normalTube f n (g.map v.val,t)) at hd
    rwa [hv] at hd
  · let m : A × ℝ → N × ℝ := Prod.map (fun z : A => g.map z.val) id
    let i : A × ℝ → normalHyperplane (n.map y) × ℝ := Prod.map Subtype.val id
    have hm : IsOpenMap m := (g.open_embedding.prodMap IsOpenEmbedding.id).isOpenMap
    have hi : Continuous i := continuous_subtype_val.prodMap continuous_id
    have hmem : (y,t) ∈ m '' (i ⁻¹' e.source) := ⟨(v,t),he,Prod.ext hv rfl⟩
    filter_upwards [(hm _ (e.open_source.preimage hi)).mem_nhds hmem] with z hz
    obtain ⟨w,hw,rfl⟩ := hz
    change (e.symm (g.offsetMap (i w))).2 = w.2
    rw [eq,e.left_inv hw]
    rfl

end ExtendibilityPaper.SectionEight
