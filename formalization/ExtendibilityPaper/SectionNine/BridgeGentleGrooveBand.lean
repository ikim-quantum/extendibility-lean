import ExtendibilityPaper.SectionNine.BridgeGentleGrooveAtlas

/-! The band of a groove in an arbitrary face chart at both rims.

`disk_of_rim_chart_groove` asks that the points of the chart with
`U ≤ 0 < V < U + b` lie near the rims. Here this is derived by
compactness from a condition which does not mention the band: on a closed
metric neighborhood of the rims inside the domain of the chart, the two
functions have no common zero off the rims. Then for every `η > 0` there
is a band `b₀ > 0` such that the points of that neighborhood at which both
functions are smaller than `b₀` in absolute value lie within `η` of the
rims.

Consequently, for such a chart restricted to the neighborhood, the grooved
bodies of all profiles of small tilt and band are disks which agree with
the capped handle off any prescribed neighborhood of the rims.

The condition on the common zeros is a hypothesis. For the wall function
and the cap function it is replaced by the explicit estimate `near_rims`
of `BridgeGentleGroovePhysical`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry DiagonalCorner
namespace GentleGroove
variable {n : ℕ}
local notation "X" => ℝ × Ambient (n+1)

/-- The band of a chart without common zeros off the rims. -/
theorem exists_band_of_isolated_zeros {O : Set X} {U V : X → ℝ} {ρ : ℝ}
    (inO : cthickening ρ (attachingRims (n+1)) ⊆ O) (cU : ContinuousOn U O)
    (cV : ContinuousOn V O)
    (zeros : ∀ q ∈ cthickening ρ (attachingRims (n+1)), U q = 0 → V q = 0 →
      q ∈ attachingRims (n+1)) {η : ℝ} (hη : 0 < η) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ q ∈ cthickening ρ (attachingRims (n+1)), |U q| < b₀ → |V q| < b₀ →
      q ∈ thickening η (attachingRims (n+1)) := by
  have compact : IsCompact
      (cthickening ρ (attachingRims (n+1)) ∩ (thickening η (attachingRims (n+1)))ᶜ) :=
    (ReferenceFillet.isCompact_attachingRims (m:=n+1)).cthickening.inter_right
      isOpen_thickening.isClosed_compl
  have cont : ContinuousOn (fun q : X => |U q| + |V q|)
      (cthickening ρ (attachingRims (n+1)) ∩ (thickening η (attachingRims (n+1)))ᶜ) :=
    ((cU.abs.add cV.abs).mono inO).mono inter_subset_left
  obtain ⟨c,hc,lower⟩ := FaceTransition.exists_pos_lower compact cont (fun q hq => by
    by_contra h
    have le : |U q| + |V q| ≤ 0 := not_lt.mp h
    have u0 : U q = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg (V q)])
    have v0 : V q = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg (U q)])
    exact hq.2 (self_subset_thickening hη _ (zeros q hq.1 u0 v0)))
  refine ⟨c / 2,half_pos hc,fun q hq hU hV => ?_⟩
  by_contra off
  have := lower q ⟨hq,off⟩
  linarith

/-- Grooves in an arbitrary face chart at both rims. The chart is defined
on an open set `O` containing the closed metric neighborhood of the rims
of radius `ρ`, on which `U` and `V` have no common zero off the rims.
There is a tilt `ε` of the chart such that for every `η > 0` there is a
band `b₀ > 0` for which the body grooved along `U` in the chart restricted
to the open neighborhood of radius `ρ`, with any groove profile of tilt at
most `ε` and band at most `b₀`, is closed, agrees with the capped handle
off the neighborhood of radius `η` of the rims, and is the image of the
closed unit ball under a global diffeomorphism. -/
theorem exists_rim_chart_grooves {O : Set X} {U V : X → ℝ} (openO : IsOpen O)
    (sU : ContDiffOn ℝ ∞ U O) (sV : ContDiffOn ℝ ∞ V O)
    (same : ∀ q ∈ O, (q ∈ handleBody (n+1) ↔ U q ≤ 0 ∨ V q ≤ 0))
    (zero : ∀ p ∈ attachingRims (n+1), U p = 0 ∧ V p = 0)
    (regular : ∀ p ∈ attachingRims (n+1), fderiv ℝ U p ≠ 0 ∧ fderiv ℝ V p ≠ 0) {ρ : ℝ}
    (hρ : 0 < ρ) (inO : cthickening ρ (attachingRims (n+1)) ⊆ O)
    (zeros : ∀ q ∈ cthickening ρ (attachingRims (n+1)), U q = 0 → V q = 0 →
      q ∈ attachingRims (n+1)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ (P : ℝ → ℝ) (b ε' : ℝ), GrooveProfile P b ε' → ε' ≤ ε → b ≤ b₀ →
      IsClosed (grooveBody n (O ∩ thickening ρ (attachingRims (n+1))) (grooveFun P U V)) ∧
      (∀ p, p ∉ thickening η (attachingRims (n+1)) →
        (p ∈ grooveBody n (O ∩ thickening ρ (attachingRims (n+1))) (grooveFun P U V) ↔
          p ∈ handleBody (n+1))) ∧
      ∃ Z : Ambient ((n+1)+1) ≃ₘ[ℝ] X, Z '' closedBall 0 1 =
        grooveBody n (O ∩ thickening ρ (attachingRims (n+1))) (grooveFun P U V) := by
  obtain ⟨δ,ε,hδ,hε,-,main⟩ := disk_of_rim_chart_groove (n:=n)
    (O:=O ∩ thickening ρ (attachingRims (n+1))) (U:=U) (V:=V)
    (openO.inter isOpen_thickening)
    (fun p hp => ⟨inO (self_subset_cthickening _ hp),self_subset_thickening hρ _ hp⟩)
    (sU.mono inter_subset_left) (sV.mono inter_subset_left) (fun q hq => same q hq.1) zero regular
  refine ⟨ε,hε,fun η hη => ?_⟩
  have hη' : 0 < min η (δ / 2) := lt_min hη (half_pos hδ)
  obtain ⟨b₀,hb₀,band⟩ := exists_band_of_isolated_zeros inO sU.continuousOn sV.continuousOn
    zeros hη'
  refine ⟨b₀,hb₀,fun P b ε' H le small => ?_⟩
  obtain ⟨closed,agree,disk⟩ := main P b ε' (min η (δ / 2)) H le
    ((min_le_right _ _).trans_lt (half_lt_self hδ))
    (fun q hq u v lt => band q (thickening_subset_cthickening _ _ hq.2)
      (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩))
  exact ⟨closed,fun p hp => agree p (fun h => hp (thickening_mono (min_le_left _ _) _ h)),disk⟩

end GentleGroove
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open Lean Elab Command in
run_cmd do
  for decl in [``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.GentleGroove.exists_band_of_isolated_zeros,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.GentleGroove.exists_rim_chart_grooves] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
