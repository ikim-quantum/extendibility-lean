import ExtendibilityPaper.Geometry.WorkingCollarChart
import ExtendibilityPaper.Geometry.WorkingCollarLocalDerivative
import ExtendibilityPaper.Geometry.TameGrowthOffsetChart
import ExtendibilityPaper.Geometry.ImmersionTopology
import ExtendibilityPaper.Geometry.TameParameterCollar

/-!
# Local injectivity and finite occurrences of the completed immersion

The full joint normal derivative is injective at every strict signed depth
inside the curvature radius. Actual signed charts transfer these local
inverse neighborhoods to the compact attached source.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Topology

namespace ExtendibilityPaper.Geometry

section LocalTransfer
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Restrict a local injective neighborhood along a continuous injection. -/
theorem injOn_open_preimage {F : Y → Z} {e : X → Y} (he : Continuous e)
    (hei : Function.Injective e) {x : X}
    (h : ∃ U, IsOpen U ∧ e x ∈ U ∧ Set.InjOn F U) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ Set.InjOn (F ∘ e) U := by
  obtain ⟨U, ho, hx, hi⟩ := h
  exact ⟨e ⁻¹' U, ho.preimage he, hx, fun _ hp _ hq hh => hei (hi hp hq hh)⟩

/-- An open source chart transfers a proved injective neighborhood to its image. -/
theorem injOn_open_image {F : Y → Z} {e : X → Y} (he : IsOpenEmbedding e) {x : X}
    (h : ∃ U, IsOpen U ∧ x ∈ U ∧ Set.InjOn (F ∘ e) U) :
    ∃ U, IsOpen U ∧ e x ∈ U ∧ Set.InjOn F U := by
  obtain ⟨U, ho, hx, hi⟩ := h
  refine ⟨e '' U, he.isOpenMap U ho, ⟨x, hx, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
  exact congrArg e (hi hp hq hpq)

end LocalTransfer

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

namespace ImmersedRegion.LocalBoundaryGraph

/-- Local physical injectivity holds at every offset strictly inside the
curvature radius; no global injectivity of different source sheets is asserted. -/
theorem offsetMap_injOn_open {y : N} {r : ℝ} (g : f.LocalBoundaryGraph normal y r)
    (hc : f.CurvatureBound normal R) (p : normalHyperplane (normal.map y) × ℝ)
    (hp : p.1 ∈ Metric.ball (f.projectedBoundary normal y y) r) (ht : |p.2| < R) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ Set.InjOn g.offsetMap U := by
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
  exact exists_injOn_open_of_contDiffAt_injective hG hD hDi
    (normalFrame (normal.map y) (normal.norm_one y)).toLinearEquiv.finrank_eq

end ImmersedRegion.LocalBoundaryGraph

namespace WorkingCollar

/-- The actual normal formula on the source boundary and a real outward depth. -/
def normalTube (f : ImmersedRegion d M N) (normal : f.UnitNormal) (p : N × ℝ) : Ambient d :=
  f.boundaryMap p.1 + p.2 • normal.map p.1

theorem normalTube_injOn_open [CompactSpace N] [T2Space N]
    (hc : f.CurvatureBound normal R) (hR : 0 < R) (n : N) (t : ℝ) (ht : |t| < R) :
    ∃ U, IsOpen U ∧ (n, t) ∈ U ∧ Set.InjOn (normalTube f normal) U := by
  obtain ⟨g⟩ := hc.exists_uniform_boundaryGraph hR n
  let S := Metric.ball (f.projectedBoundary normal n n) (R / 8)
  let v : S := ⟨f.projectedBoundary normal n n, Metric.mem_ball_self (by positivity)⟩
  let j : S × ℝ → normalHyperplane (normal.map n) × ℝ := fun p => (p.1.val, p.2)
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hji : Function.Injective j := by
    intro p q hpq
    exact Prod.ext
      (Subtype.ext (congrArg (fun z : normalHyperplane (normal.map n) × ℝ => z.1) hpq))
      (congrArg (fun z : normalHyperplane (normal.map n) × ℝ => z.2) hpq)
  have hlocal := injOn_open_preimage hj hji
    (g.offsetMap_injOn_open hc (j (v, t)) v.property ht)
  let e : S × ℝ → N × ℝ := fun p => (g.map p.1.val, p.2)
  have he : IsOpenEmbedding e := g.open_embedding.prodMap IsOpenEmbedding.id
  have hout := injOn_open_image (F := normalTube f normal) he (x := (v, t)) hlocal
  simpa only [e, v, g.basepoint] using hout

theorem signedNormalTube_injOn_open [CompactSpace N] [T2Space N]
    (hc : f.CurvatureBound normal R) (hR : 0 < R) (n : N) (t : ℝ) (ht : |t| < R) :
    ∃ U, IsOpen U ∧ (n, t) ∈ U ∧
      Set.InjOn (fun p : N × ℝ => f.boundaryMap p.1 - p.2 • normal.map p.1) U := by
  let e : N × ℝ → N × ℝ := fun p => (p.1, -p.2)
  have he : Continuous e := continuous_fst.prodMk continuous_snd.neg
  have hei : Function.Injective e := by
    intro p q hpq
    change (p.1, -p.2) = (q.1, -q.2) at hpq
    exact Prod.ext (Prod.mk.inj hpq).1 (neg_injective (Prod.mk.inj hpq).2)
  have hh := injOn_open_preimage he hei (x := (n, t))
    (normalTube_injOn_open hc hR n (-t) (by simpa only [abs_neg] using ht))
  simpa only [normalTube, Function.comp_def, e, neg_smul, sub_eq_add_neg] using hh

variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]

/-- Curvature and the actual inward collar prove local injectivity on the
whole completed source, including its new outer boundary. -/
theorem extendedMap_isLocallyInjective (u : f.InnerNormalCollar normal R)
    (hc : f.CurvatureBound normal R) (hR : 0 < R) (a : ℝ) (ha : 0 ≤ a) (haR : a < R) :
    IsLocallyInjective (extendedMap f normal a) := by
  let : CompactSpace N := f.boundary.compactSpace
  let : T2Space N := f.boundary.embedding.t2Space
  intro z
  have hb : 0 ≤ R / 2 := by positivity
  have hbR : R / 2 < R := by linarith
  have hc0 : 0 < R / 4 := by positivity
  have hcb : R / 4 ≤ R / 2 := by linarith
  have hz : z ∈ openBand u a (R / 4) ∪
      original f.boundary a '' (range f.boundary.inclusion)ᶜ := by
    rw [openBand_union_original_interior u a (R / 4) hc0]
    trivial
  rcases hz with hz | hz
  · rw [← signedChart_image_lt u a (R / 2) (R / 4) ha hc0 hcb] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    let q : {p : N × Icc (-a) (R / 2) // p.2.val < R / 4} := ⟨p, hp⟩
    let j : {p : N × Icc (-a) (R / 2) // p.2.val < R / 4} → N × ℝ :=
      fun v => (v.val.1, v.val.2.val)
    have hj : Continuous j := by
      exact (continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    have hji : Function.Injective j := by
      intro v w hvw
      apply Subtype.ext
      exact Prod.ext (congrArg (fun z : N × ℝ => z.1) hvw)
        (Subtype.ext (congrArg (fun z : N × ℝ => z.2) hvw))
    have ht : |p.2.val| < R := abs_lt.mpr
      ⟨by linarith [p.2.property.1], by linarith [p.2.property.2]⟩
    have hlocal := injOn_open_preimage hj hji (x := q)
      (signedNormalTube_injOn_open hc hR p.1 p.2.val ht)
    have hcomp : (fun v => f.boundaryMap (j v).1 - (j v).2 • normal.map (j v).1) =
        extendedMap f normal a ∘ openSignedChart u a (R / 2) (R / 4) := by
      funext v
      exact (extendedMap_openSignedChart u a (R / 2) (R / 4) hb hbR v).symm
    change ∃ U, IsOpen U ∧ q ∈ U ∧ Set.InjOn
      (fun v => f.boundaryMap (j v).1 - (j v).2 • normal.map (j v).1) U at hlocal
    rw [hcomp] at hlocal
    exact injOn_open_image (openSignedChart_isOpenEmbedding u a (R / 2) (R / 4) ha hc0 hcb hbR)
      hlocal
  · obtain ⟨x, hx, rfl⟩ := hz
    let e : {x : M // x ∉ range f.boundary.inclusion} → Completion f.boundary a :=
      fun x => original f.boundary a x.val
    have he : IsOpenEmbedding e := by
      refine ⟨(original_isClosedEmbedding f.boundary a).isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
      have hr : range e = original f.boundary a '' (range f.boundary.inclusion)ᶜ := by
        ext z
        simp only [e, mem_range, mem_image, mem_compl_iff]
        exact ⟨fun ⟨v, hv⟩ => ⟨v.val, v.property, hv⟩,
          fun ⟨v, hv, heq⟩ => ⟨⟨v, hv⟩, heq⟩⟩
      rw [hr]
      exact isOpen_original_interior a
    have hlocal := injOn_open_preimage (e := fun x : {x : M // x ∉ range f.boundary.inclusion} => x.val)
      continuous_subtype_val Subtype.val_injective (x := ⟨x, hx⟩) (f.isLocallyInjective x)
    have hcomp : (f.map : M → Ambient d) ∘ Subtype.val = extendedMap f normal a ∘ e := by
      funext v
      exact (extendedMap_original f normal a v.val).symm
    rw [hcomp] at hlocal
    exact injOn_open_image he hlocal

/-- Finite physical labels and finite fibers give a finite set of spin
occurrences on the completed source, retaining distinct immersed sheets. -/
theorem finite_completed_occurrences (u : f.InnerNormalCollar normal R)
    (hc : f.CurvatureBound normal R) (hR : 0 < R) (a : ℝ) (ha : 0 ≤ a) (haR : a < R)
    (H : AmbientSpinSystem (Ambient d)) : Finite (H.Occurrence (extendedMap f normal a)) :=
  H.finite_occurrences (continuous_extendedMap f normal a)
    (extendedMap_isLocallyInjective u hc hR a ha haR)

end WorkingCollar

namespace TameParameterSpace.Point

variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N}

/-- The shared completed-source map of a tame parameter is locally injective. -/
theorem completedMap_isLocallyInjective (p : Point b R) (a : ℝ)
    (ha : 0 ≤ a) (haR : a < R) : IsLocallyInjective (p.completedMap a) := by
  rcases p with ⟨f, h, n, hr, hc, hu⟩
  cases h
  exact WorkingCollar.extendedMap_isLocallyInjective hu.some hc hr a ha haR

theorem finite_completed_occurrences (p : Point b R) (a : ℝ)
    (ha : 0 ≤ a) (haR : a < R) (H : AmbientSpinSystem (Ambient d)) :
    Finite (H.Occurrence (p.completedMap a)) :=
  H.finite_occurrences (p.continuous_completedMap a)
    (p.completedMap_isLocallyInjective a ha haR)

end TameParameterSpace.Point
end ExtendibilityPaper.Geometry
