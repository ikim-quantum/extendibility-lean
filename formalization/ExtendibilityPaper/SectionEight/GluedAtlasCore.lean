import ExtendibilityPaper.SectionEight.GluedSource
import ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlasPullback
import ExtendibilityPaper.Geometry.ImmersedHalfSpaceRegion
import ExtendibilityPaper.Geometry.WorkingCollarLiftInterior

/-! Physical coordinates on the open signed collar. The graph inverse
function theorem supplies an actual Euclidean chart across the seam. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.ImmersedRegion Geometry.WorkingCollar
open scoped Manifold ContDiff

variable {D X Y Z : Type*} [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- Transport physical coordinates through overlapping open embeddings. -/
theorem transport_physical_chart {e : D → X} {m : D → Y} (he : IsOpenEmbedding e)
    (hm : IsOpenEmbedding m) {F : X → Z} {G : Y → Z} (agree : ∀ v, F (e v) = G (m v))
    (v : D) (s : OpenPartialHomeomorph Y Z) (hs : m v ∈ s.source)
    (hf : EqOn G s s.source) :
    ∃ c : OpenPartialHomeomorph X Z, e v ∈ c.source ∧ EqOn F c c.source := by
  letI : Nonempty D := ⟨v⟩
  let a := he.toOpenPartialHomeomorph e
  let b := hm.toOpenPartialHomeomorph m
  let c := a.symm.trans (b.trans s)
  have hv : a.symm (e v) = v := he.toOpenPartialHomeomorph_left_inv e
  refine ⟨c, ?_, ?_⟩
  · change e v ∈ a.target ∧ a.symm (e v) ∈ b.source ∧ b (a.symm (e v)) ∈ s.source
    rw [hv]
    exact ⟨a.map_source (show v ∈ a.source from mem_univ _), mem_univ _, hs⟩
  · rintro x ⟨hx,_,hy⟩
    change F x = s (m (a.symm x))
    calc
      F x = F (e (a.symm x)) := congrArg F (a.right_inv hx).symm
      _ = G (m (a.symm x)) := agree _
      _ = s (m (a.symm x)) := hf hy

variable {d : ℕ} [NeZero d]
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S] [IsManifold (𝓡 (d-1)) ∞ S]
  [CompactSpace S] [T2Space S] {f : ImmersedRegion d M S} {n : f.UnitNormal} {R : ℝ}

/-- The normal tube gives open ambient physical coordinates on the genuine
boundary sheet at every strict depth. -/
theorem normalTube_physical_chart (hc : f.CurvatureBound n R) (hR : 0 < R)
    (z : S) (t : ℝ) (ht : |t| < R) :
    ∃ c : OpenPartialHomeomorph (S × ℝ) (Ambient d),
      (z,t) ∈ c.source ∧ EqOn (normalTube f n) c c.source := by
  obtain ⟨g⟩ := hc.exists_uniform_boundaryGraph hR z
  let A := Metric.ball (f.projectedBoundary n z z) (R/8)
  let v : A := ⟨f.projectedBoundary n z z, Metric.mem_ball_self (by positivity)⟩
  let e : A × ℝ → S × ℝ := Prod.map (fun x : A => g.map x.val) id
  let m : A × ℝ → normalHyperplane (n.map z) × ℝ := Prod.map Subtype.val id
  obtain ⟨s,hs,he⟩ := g.offsetMap_exists_openPartialHomeomorph hc (v.val,t) v.property ht
  have h := transport_physical_chart (e := e) (m := m)
    (g.open_embedding.prodMap IsOpenEmbedding.id)
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
    (F := normalTube f n) (G := g.offsetMap) (fun _ => rfl) (v,t) s hs
    (fun _ _ => congrFun he _)
  simpa only [e, v, Prod.map_apply, id_eq, g.basepoint] using h

variable {M' S' N : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace S'] [ChartedSpace (Ambient (d-1)) S']
  {g : ImmersedRegion d M' S'} {n' : g.UnitNormal}
  [TopologicalSpace N] [CompactSpace N] [T2Space N] [T2Space M] [T2Space M']
variable (u : f.InnerNormalCollar n R) (v : g.InnerNormalCollar n' R)
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
variable {r : ℝ} (hr : 0 < r) (hrR : r < R)
variable (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
  (opposite : ∀ z, n'.map (j' z) = -n.map (j z))

include u v hj hj' hr hrR opposite in
/-- At each glued point, the actual physical map is an open homeomorphism
on a neighborhood across both original sides. -/
theorem seam_physical_chart (hc : f.CurvatureBound n R) (z : N) :
    let l := boundaryMark (f := f) j
    let k := boundaryMark (f := g) j'
    let F := Glued.physicalMap l k f.map g.map agree
    ∃ c : OpenPartialHomeomorph (Glued l k) (Ambient d),
      Glued.left l k (l z) ∈ c.source ∧ EqOn F c c.source := by
  intro l k F
  let c := immersedCollars u v j j' hj.continuous hj'.continuous hr.le hrR
  let D := N × Set.Ioo (-r) r
  let lift : D → Slab N r := Prod.map id (Set.inclusion Ioo_subset_Icc_self)
  let e : D → Glued l k := c.chart ∘ lift
  let m : D → S × ℝ := Prod.map j Subtype.val
  have hl := (f.boundary.inclusion.contMDiff.continuous.comp hj.continuous).isClosedEmbedding l.injective
  have hk := (g.boundary.inclusion.contMDiff.continuous.comp hj'.continuous).isClosedEmbedding k.injective
  have hi : IsEmbedding lift := IsEmbedding.id.prodMap (Topology.IsEmbedding.inclusion _)
  have he : IsOpenEmbedding e := by
    refine ⟨(c.closedEmbedding hl hk).isEmbedding.comp hi, ?_⟩
    have eq : range e = c.openBand := by
      ext x
      constructor
      · rintro ⟨p,rfl⟩
        exact ⟨lift p, abs_lt.mpr p.2.property,rfl⟩
      · rintro ⟨p,hp,rfl⟩
        exact ⟨(p.1,⟨p.2.val,abs_lt.mp hp⟩),rfl⟩
    rw [eq]
    exact immersedCollars_isOpen_band u v j j' hj hj' hr.le hrR
  let w : D := (z,⟨0,neg_lt_zero.mpr hr,hr⟩)
  have hm : IsOpenEmbedding m := hj.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal
  obtain ⟨s,hs,hf⟩ := normalTube_physical_chart hc (hr.trans hrR) (j z) 0
    (by simpa using hr.trans hrR)
  have H := transport_physical_chart he hm (F := F) (G := normalTube f n)
    (fun p => immersedCollars_physical u v j j' hj.continuous hj'.continuous hr.le hrR agree opposite (lift p))
    w s hs hf
  have hw : e w = Glued.left l k (l z) :=
    (c.chart_lower ⟨lift w,show (0 : ℝ) ≤ 0 from le_rfl⟩).trans
      (congrArg (Glued.left l k) (c.low_edge ⟨lift w,show (0 : ℝ) ≤ 0 from le_rfl⟩ rfl))
  rwa [hw] at H

end ExtendibilityPaper.SectionEight
