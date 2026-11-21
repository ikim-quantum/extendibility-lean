import ExtendibilityPaper.Geometry.WorkingCollarTransportedSigned
import ExtendibilityPaper.Geometry.WorkingCollarDeepBand

/-! Bridges between the actual Point signed strip and the fixed-source deep
core. These retain the source occurrence and its exact completion coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
open WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- Restricting the original signed chart to `[-s,T]` gives exactly the
Point signed strip, including the literal boundary identification. -/
theorem signedChart_image_band_eq_signedStrip_range (p : Point b R)
    (a s T : ℝ) (hsa : s ≤ a) :
    (p.boundary_eq ▸ (signedChart p.collar a T ''
      {v | v.2.val ∈ Icc (-s) T})) = range (p.signedStrip a s T hsa) := by
  rcases p with ⟨f,h,n,hr,hK,hu⟩
  cases h
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨(v.1,⟨v.2.val,hv⟩),Subtype.ext rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨(v.1,⟨v.2.val,(neg_le_neg hsa).trans v.2.property.1,v.2.property.2⟩),
      v.2.property,Subtype.ext rfl⟩

/-- Every shallow point above outer depth `s` belongs to the actual signed
strip of the reference Point. No outer-width/inward-depth relation is needed. -/
theorem mem_signedStrip_range_of_not_mem_deepOriginal (p : Point b R)
    (a k s : ℝ) (ha : 0 ≤ a) (hk : 0 < k) (hkR : k < R) (hsa : s ≤ a)
    {z : Completion b a} (hheight : -s < z.val.2)
    (hnot : z ∉ original b a '' deepOriginal p.collar k) :
    z ∈ range (p.signedStrip a s k hsa) := by
  rcases p with ⟨f,h,n,hr,hK,hu⟩
  cases h
  obtain ⟨v,hv,hvz⟩ := mem_signedChart_image_band_of_not_mem_deepOriginal
    hu.some a k s ha hk hkR hheight hnot
  exact ⟨(v.1,⟨v.2.val,hv⟩),(Subtype.ext rfl).trans hvz⟩

/-- The entire smaller signed strip misses the original deeper core. -/
theorem original_deep_disjoint_signedStrip_range (p : Point b R)
    (c s T k : ℝ) (hsc : s ≤ c) (hk : 0 < k) (hTk : T < k) :
    Disjoint (original b c '' deepOriginal p.collar k)
      (range (p.signedStrip c s T hsc)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,rfl⟩ ⟨v,hv⟩
  apply hx
  refine ⟨(v.1,inwardHalf v.2.val),?_,?_⟩
  · change max 0 v.2.val < k
    exact max_lt hk (v.2.property.2.trans_lt hTk)
  · exact congrArg (fun z : Completion b c => z.val.1) hv

theorem signedStrip_not_mem_original_deep (p : Point b R)
    (c s T k : ℝ) (hsc : s ≤ c) (hk : 0 < k) (hTk : T < k)
    (z : N × Icc (-s) T) :
    p.signedStrip c s T hsc z ∉ original b c '' deepOriginal p.collar k := by
  intro hz
  exact Set.disjoint_left.mp (p.original_deep_disjoint_signedStrip_range c s T k hsc hk hTk)
    hz (mem_range_self z)

theorem mem_signedStrip_eight_three_range (p : Point b R) {r : ℝ}
    (hr : 0 < r) (hR : 3*r < R) {z : Completion b (8*r)}
    (hheight : -r < z.val.2)
    (hnot : z ∉ original b (8*r) '' deepOriginal p.collar (3*r)) :
    z ∈ range (p.signedStrip (8*r) r (3*r) (by linarith)) :=
  p.mem_signedStrip_range_of_not_mem_deepOriginal (8*r) (3*r) r
    (by positivity) (by positivity) hR (by linarith) hheight hnot

theorem original_deep_five_disjoint_signedStrip_four_range (p : Point b R)
    {r : ℝ} (hr : 0 < r) :
    Disjoint (original b (4*r) '' deepOriginal p.collar (5*r))
      (range (p.signedStrip (4*r) (2*r) (4*r) (by linarith))) :=
  p.original_deep_disjoint_signedStrip_range (4*r) (2*r) (4*r) (5*r)
    (by linarith) (by positivity) (by linarith)

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.signedChart_image_band_eq_signedStrip_range,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.mem_signedStrip_range_of_not_mem_deepOriginal,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.original_deep_disjoint_signedStrip_range,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.signedStrip_not_mem_original_deep,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.mem_signedStrip_eight_three_range,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.original_deep_five_disjoint_signedStrip_four_range] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
