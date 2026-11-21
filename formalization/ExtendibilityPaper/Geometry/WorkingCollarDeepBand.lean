import ExtendibilityPaper.Geometry.WorkingCollarDeepCut

/-!
# Fixed shallow bands and deep-core exclusion

These are statements about the actual signed collar and completion. A
point close to the original source but outside a deep core has bounded
signed coordinates. Conversely, a signed band of smaller inward depth
cannot meet the original deep core. Outer completion width and inward
depth remain separate parameters.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- A point above outer height `-s` and outside the original depth-`k`
core has actual signed coordinates in the closed band `[-s,k]`. -/
theorem mem_signedChart_image_band_of_not_mem_deepOriginal
    (u : f.InnerNormalCollar normal R) (a k s : ℝ)
    (ha : 0 ≤ a) (hk : 0 < k) (hkR : k < R)
    {z : Completion f.boundary a} (hheight : -s < z.val.2)
    (hnot : z ∉ original f.boundary a '' deepOriginal u k) :
    z ∈ signedChart u a k '' {v | v.2.val ∈ Icc (-s) k} := by
  have hopen : z ∈ openBand u a k := by
    by_contra hz
    apply hnot
    rw [← cutRegion_neg_eq_original_image u a k k ha hk le_rfl hkR,
      cutRegion_neg_eq_compl_openBand u a k k ha hk le_rfl hkR]
    exact hz
  obtain ⟨v,hv,hvz⟩ : z ∈ signedChart u a k '' {v | v.2.val < k} := by
    rw [signedChart_image_lt u a k k ha hk le_rfl]
    exact hopen
  have ht : -s < min v.2.val 0 := by
    rw [← hvz] at hheight
    exact hheight
  exact ⟨v,⟨(ht.trans_le (min_le_left _ _)).le,hv.le⟩,hvz⟩

/-- Set-level shallow-band containment for a source set in a strict outer
witness, restricted to the complement of the original deep core. -/
theorem diff_deepOriginal_subset_signedChart_band
    (u : f.InnerNormalCollar normal R) (a k s : ℝ)
    (ha : 0 ≤ a) (hk : 0 < k) (hkR : k < R)
    {A : Set (Completion f.boundary a)}
    (hA : A ⊆ witnessRegion f.boundary a s) :
    A \ (original f.boundary a '' deepOriginal u k) ⊆
      signedChart u a k '' {v | v.2.val ∈ Icc (-s) k} := by
  intro z hz
  exact mem_signedChart_image_band_of_not_mem_deepOriginal u a k s ha hk hkR
    (hA hz.1) hz.2

/-- The original depth-`k` core is disjoint from an entire signed band
whose maximum inward depth is strictly less than `k`. -/
theorem original_deep_disjoint_signedChart_range
    (u : f.InnerNormalCollar normal R) (a b k : ℝ)
    (hk : 0 < k) (hbk : b < k) :
    Disjoint (original f.boundary a '' deepOriginal u k)
      (Set.range (signedChart u a b)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,rfl⟩ ⟨v,hv⟩
  apply hx
  refine ⟨(v.1,inwardHalf v.2.val),?_,?_⟩
  · change max 0 v.2.val < k
    exact max_lt hk (v.2.property.2.trans_lt hbk)
  · exact congrArg (fun z : Completion f.boundary a => z.val.1) hv

/-- Restricting the signed parameter band retains deep-core disjointness. -/
theorem original_deep_disjoint_signedChart_image
    (u : f.InnerNormalCollar normal R) (a b k : ℝ)
    (hk : 0 < k) (hbk : b < k) (A : Set (N × Icc (-a) b)) :
    Disjoint (original f.boundary a '' deepOriginal u k) (signedChart u a b '' A) :=
  (original_deep_disjoint_signedChart_range u a b k hk hbk).mono_right
    (image_subset_range _ _)

/-- The fixed reference completion: all shallow points above outer depth
`r` have signed coordinates in `[-r,3r]`, despite outer width `8r`. -/
theorem mem_signedChart_eight_three_band
    (u : f.InnerNormalCollar normal R) {r : ℝ} (hr : 0 < r) (hR : 3*r < R)
    {z : Completion f.boundary (8*r)} (hheight : -r < z.val.2)
    (hnot : z ∉ original f.boundary (8*r) '' deepOriginal u (3*r)) :
    z ∈ signedChart u (8*r) (3*r) '' {v | v.2.val ∈ Icc (-r) (3*r)} :=
  mem_signedChart_image_band_of_not_mem_deepOriginal u (8*r) (3*r) r
    (by positivity) (by positivity) hR hheight hnot

/-- The nearby completion: its depth-`5r` original core misses the tube
with signed depths `[-2r,4r]` placed in outer width `4r`. -/
theorem original_deep_five_disjoint_signed_four_band
    (u : f.InnerNormalCollar normal R) {r : ℝ} (hr : 0 < r) :
    Disjoint (original f.boundary (4*r) '' deepOriginal u (5*r))
      (signedChart u (4*r) (4*r) '' {v | v.2.val ∈ Icc (-2*r) (4*r)}) :=
  original_deep_disjoint_signedChart_image u (4*r) (4*r) (5*r)
    (by positivity) (by linarith) _

end ExtendibilityPaper.Geometry.WorkingCollar

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.WorkingCollar.mem_signedChart_image_band_of_not_mem_deepOriginal,
      ``ExtendibilityPaper.Geometry.WorkingCollar.diff_deepOriginal_subset_signedChart_band,
      ``ExtendibilityPaper.Geometry.WorkingCollar.original_deep_disjoint_signedChart_range,
      ``ExtendibilityPaper.Geometry.WorkingCollar.original_deep_disjoint_signedChart_image,
      ``ExtendibilityPaper.Geometry.WorkingCollar.mem_signedChart_eight_three_band,
      ``ExtendibilityPaper.Geometry.WorkingCollar.original_deep_five_disjoint_signed_four_band] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
