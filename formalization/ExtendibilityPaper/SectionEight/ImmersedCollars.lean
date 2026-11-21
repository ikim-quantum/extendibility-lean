import ExtendibilityPaper.SectionEight.CollarRealization
import ExtendibilityPaper.Geometry.WorkingCollarLocal

/-! Realize the signed collar of the quotient using the actual inner normal
collars supplied by tameness of the two manuscript regions. -/

noncomputable section
namespace ExtendibilityPaper.SectionEight
open Geometry Geometry.ImmersedRegion Geometry.WorkingCollar Set Topology
open scoped Manifold ContDiff

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {S : Type*} [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S]
variable {f : ImmersedRegion d M S} {n : f.UnitNormal} {R : ℝ} (u : f.InnerNormalCollar n R)

private def inward (z : S) (t : ℝ) : M := u.chart (z, inwardHalf t)

private theorem in_source (z : S) {t : ℝ} (ht : 0 ≤ t) (hR : t < R) :
    (z, inwardHalf t) ∈ u.chart.source := by
  rw [u.source_eq]
  exact (max_eq_right ht).trans_lt hR

private theorem inward_continuous {X : Type*} [TopologicalSpace X] (b : X → S) (t : X → ℝ)
    (hb : Continuous b) (ht : Continuous t) (h₀ : ∀ x, 0 ≤ t x) (hR : ∀ x, t x < R) :
    Continuous (fun x => inward u (b x) (t x)) :=
  u.chart.continuousOn.comp_continuous (hb.prodMk (continuous_inwardHalf.comp ht))
    (fun x => in_source u _ (h₀ x) (hR x))

private theorem inward_eq {x y : S} {s t : ℝ} (hs : 0 ≤ s) (hsR : s < R)
    (ht : 0 ≤ t) (htR : t < R) (he : inward u x s = inward u y t) :
    x = y ∧ s = t := by
  have hp := u.chart.injOn (in_source u x hs hsR) (in_source u y ht htR) he
  refine ⟨congrArg Prod.fst hp, ?_⟩
  have h := congrArg (fun p : S × EuclideanHalfSpace 1 => p.2.val 0) hp
  simpa only [inwardHalf_coord, max_eq_right hs, max_eq_right ht] using h

private theorem inward_zero (x : S) : inward u x 0 = f.boundary.inclusion x := by
  change u.chart (x, inwardHalf 0) = _
  rw [inwardHalf_eq_zero le_rfl, u.boundary_eq]

private theorem inward_formula (x : S) {t : ℝ} (ht : 0 ≤ t) (hR : t < R) :
    f.map (inward u x t) = f.boundaryMap x - t • n.map x := by
  simpa only [inward, collarParameter, inwardHalf_coord, max_eq_right ht] using
    u.normal_formula _ (in_source u x ht hR)

def boundaryMark {N : Type*} (j : N ↪ S) : N ↪ M :=
  ⟨fun x => f.boundary.inclusion (j x), f.boundary.embedding.injective.comp j.injective⟩

variable {M' S' N : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
variable [TopologicalSpace S'] [ChartedSpace (Ambient (d-1)) S']
variable {g : ImmersedRegion d M' S'} {n' : g.UnitNormal} (v : g.InnerNormalCollar n' R)
variable [TopologicalSpace N] [CompactSpace N] [T2Space N] [T2Space M] [T2Space M']
variable (j : N ↪ S) (j' : N ↪ S') (hj : Continuous j) (hj' : Continuous j')
variable {r : ℝ} (hr : 0 ≤ r) (hrR : r < R)

/-- Use the genuine collars on both sides. The marking maps may select
several components and may include the boundary reparametrization. -/
def immersedCollars : Collars (r := r) (boundaryMark (f := f) j) (boundaryMark (f := g) j') where
  low p := inward u (j p.val.1) (-p.val.2.val)
  high p := inward v (j' p.val.1) p.val.2.val
  low_continuous := inward_continuous u _ _ (hj.comp (continuous_fst.comp continuous_subtype_val))
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).neg)
    (fun p => neg_nonneg.mpr p.property) (fun p => by linarith [p.val.2.property.1])
  high_continuous := inward_continuous v _ _ (hj'.comp (continuous_fst.comp continuous_subtype_val))
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    (fun p => p.property) (fun p => p.val.2.property.2.trans_lt hrR)
  low_injective := by
    intro p q he
    obtain ⟨hb,ht⟩ := inward_eq u (neg_nonneg.mpr p.property) (by linarith [p.val.2.property.1])
      (neg_nonneg.mpr q.property) (by linarith [q.val.2.property.1]) he
    exact Subtype.ext (Prod.ext (j.injective hb) (Subtype.ext (neg_injective ht)))
  high_injective := by
    intro p q he
    obtain ⟨hb,ht⟩ := inward_eq v p.property (p.val.2.property.2.trans_lt hrR)
      q.property (q.val.2.property.2.trans_lt hrR) he
    exact Subtype.ext (Prod.ext (j'.injective hb) (Subtype.ext ht))
  low_edge := by intro p hz; rw [hz, neg_zero]; exact inward_zero _ _
  high_edge := by intro p hz; rw [hz]; exact inward_zero _ _
  low_on_boundary := by
    intro p z he
    change inward u _ _ = f.boundary.inclusion (j z) at he
    rw [← inward_zero u] at he
    obtain ⟨hb,ht⟩ := inward_eq u (neg_nonneg.mpr p.property) (by linarith [p.val.2.property.1])
      le_rfl (hr.trans_lt hrR) he
    exact ⟨j.injective hb, neg_eq_zero.mp ht⟩
  high_on_boundary := by
    intro p z he
    change inward v _ _ = g.boundary.inclusion (j' z) at he
    rw [← inward_zero v] at he
    obtain ⟨hb,ht⟩ := inward_eq v p.property (p.val.2.property.2.trans_lt hrR) le_rfl (hr.trans_lt hrR) he
    exact ⟨j'.injective hb, ht⟩

/-- No marked inward strip contains a boundary point of an unmarked face. -/
theorem inward_avoids_unmarked {z : S} (hz : z ∉ Set.range j) (w : N) {t : ℝ}
    (ht : 0 ≤ t) (htR : t < R) :
    u.chart (j w,inwardHalf t) ≠ f.boundary.inclusion z := by
  intro he
  have hi : inward u (j w) t = inward u z 0 := he.trans (inward_zero u z).symm
  exact hz ⟨w,(inward_eq u ht htR le_rfl (ht.trans_lt htR) hi).1⟩

/-- The map induced by the two immersions on this source chart is exactly
the smooth normal tube of the first marked boundary, on both sides. -/
theorem immersedCollars_physical (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
    (opposite : ∀ z, n'.map (j' z) = -n.map (j z)) (p : Slab N r) :
    Glued.physicalMap (boundaryMark (f := f) j) (boundaryMark (f := g) j') f.map g.map agree
      ((immersedCollars u v j j' hj hj' hr hrR).chart p) =
      f.boundaryMap (j p.1) + p.2.val • n.map (j p.1) := by
  apply Collars.physical_normal _ _ _ _ (fun z => n.map (j z)) (fun z => n'.map (j' z)) opposite
  · intro q
    change f.map (inward u (j q.val.1) (-q.val.2.val)) = f.boundaryMap _ + _
    rw [inward_formula u _ (neg_nonneg.mpr q.property) (by linarith [q.val.2.property.1]), neg_smul, sub_neg_eq_add]
  · intro q
    change g.map (inward v (j' q.val.1) q.val.2.val) = g.boundaryMap _ + _
    rw [inward_formula v _ q.property (q.val.2.property.2.trans_lt hrR), neg_smul, sub_eq_add_neg]

end ExtendibilityPaper.SectionEight
