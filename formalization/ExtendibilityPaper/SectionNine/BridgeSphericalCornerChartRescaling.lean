import ExtendibilityPaper.SectionNine.BridgeSphericalCornerChart
import ExtendibilityPaper.SectionNine.BridgeCompactRimRescaling

/-! Rescaling a rounding of the capped handle along both spherical rims.

The explicit corner chart over the two rim spheres satisfies every
hypothesis of the compact rim rescaling, with the capped handle as the
unrounded body. A rounding which agrees with the capped handle off the
unit disk bundle of the chart, or off the explicit window it contains, is
therefore confined to any neighborhood of the two rims by one
diffeomorphism which preserves the capped handle. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open _root_.ExtendibilityPaper.Geometry SphericalCorner
variable {n : ℕ}
local notation "P" => ℝ × Ambient (n+1)
local notation "D" => Ambient 2
local notation "Y" => sphere (0 : Ambient (n+1)) 1 ⊕ sphere (0 : Ambient (n+1)) 1

attribute [local instance] SphericalCorner.finrankFact

/-- The compact rim rescaling for the capped handle at both rims. -/
theorem spherical_rim_rescaling (rounded : Set P)
    (agree : ∀ p ∉ chart n '' (univ ×ˢ closedBall (0 : D) 1),
      p ∈ rounded ↔ p ∈ handleBody (n+1))
    {U : Set P} (op : IsOpen U) (rims : attachingRims (n+1) ⊆ U) :
    ∃ (k : ℝ) (H : P ≃ₘ[ℝ] P), 0 < k ∧ k ≤ 1 ∧
      chart n '' (univ ×ˢ closedBall (0 : D) k) ⊆ U ∧
      (∀ p ∉ chart n '' (univ ×ˢ closedBall (0 : D) 2), H p = p) ∧
      H '' handleBody (n+1) = handleBody (n+1) ∧
      (∀ (c : Y) (z : D), ‖z‖ ≤ 1 → H (chart n (c,z)) = chart n (c,k • z)) ∧
      (∀ (c : Y) (z : D), ‖z‖ ≤ 1 →
        (chart n (c,k • z) ∈ H '' rounded ↔ chart n (c,z) ∈ rounded)) ∧
      ∀ p ∉ chart n '' (univ ×ˢ closedBall (0 : D) k),
        p ∈ H '' rounded ↔ p ∈ handleBody (n+1) :=
  compact_rim_rescaling (I:=𝓡 n) (chart n) contMDiffOn_chart contMDiffOn_chart_symm
    closedBall_subset_source (handleBody (n+1)) rounded
    (fun c _ hz _ ht ht1 => chart_cone c hz ht ht1) agree op
    (fun c => rims (image_zero_section (n:=n) ▸ mem_image_of_mem _ ⟨mem_univ c,rfl⟩))

/-- The same with hypotheses and support stated in the ambient
coordinates: the rounding agrees with the capped handle off an explicit
window at the rims, and the diffeomorphism is the identity off a larger
explicit window. -/
theorem spherical_rim_rescaling_of_window (rounded : Set P)
    (agree : ∀ p : P, ¬ (abs (|p.1| - 3) ≤ 1/1000 ∧ abs (‖p.2‖^2 - 1) ≤ 3/1000) →
      (p ∈ rounded ↔ p ∈ handleBody (n+1)))
    {U : Set P} (op : IsOpen U) (rims : attachingRims (n+1) ⊆ U) :
    ∃ (k : ℝ) (H : P ≃ₘ[ℝ] P), 0 < k ∧ k ≤ 1 ∧
      chart n '' (univ ×ˢ closedBall (0 : D) k) ⊆ U ∧
      (∀ p : P, ¬ (abs (|p.1| - 3) ≤ 1/25 ∧ abs (‖p.2‖^2 - 1) ≤ 1/10) → H p = p) ∧
      H '' handleBody (n+1) = handleBody (n+1) ∧
      (∀ (c : Y) (z : D), ‖z‖ ≤ 1 → H (chart n (c,z)) = chart n (c,k • z)) ∧
      (∀ (c : Y) (z : D), ‖z‖ ≤ 1 →
        (chart n (c,k • z) ∈ H '' rounded ↔ chart n (c,z) ∈ rounded)) ∧
      ∀ p ∉ chart n '' (univ ×ˢ closedBall (0 : D) k),
        p ∈ H '' rounded ↔ p ∈ handleBody (n+1) := by
  obtain ⟨k,H,hk,k1,fits,off,raw,scale,test,out⟩ := spherical_rim_rescaling rounded
    (fun p hp => agree p fun h => hp (window_subset_image_unit h.1 h.2)) op rims
  exact ⟨k,H,hk,k1,fits,fun p hp => off p fun h => hp (image_closedBall_two_subset h),raw,scale,
    test,out⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open Lean Elab Command in
run_cmd do
  for decl in [``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.spherical_rim_rescaling,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.spherical_rim_rescaling_of_window] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
