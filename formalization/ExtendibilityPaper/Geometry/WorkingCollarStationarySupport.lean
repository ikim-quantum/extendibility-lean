import ExtendibilityPaper.Geometry.WorkingCollarNearbyCoherence

/-!
# Conditional compact uniqueness for stationary source points

One parameter neighborhood suffices for every point of the compact source.
Within that neighborhood, agreement of physical values implies agreement of
source values, without requiring the physical maps to agree everywhere.
-/

noncomputable section
open Set Filter Topology

namespace ExtendibilityPaper.Geometry

/-- Compact local uniqueness remains uniform when physical equality is
only known at the particular source points that must remain stationary. -/
theorem eventually_eq_of_compact_lifts_of_comp_eq
    {P A X Y : Type*} [TopologicalSpace P] [TopologicalSpace A]
    [CompactSpace A] [TopologicalSpace X]
    (F : X → Y) (hF : IsLocallyInjective F)
    (g h : P → A → X)
    (hg : Continuous (fun qx : P × A => g qx.1 qx.2))
    (hh : Continuous (fun qx : P × A => h qx.1 qx.2))
    (p : P) (hbase : ∀ x, g p x = h p x) :
    ∀ᶠ q in 𝓝 p, ∀ x, F (g q x) = F (h q x) → g q x = h q x := by
  have he : ∀ᶠ q in 𝓝 p, ∀ x ∈ (univ : Set A),
      F (g q x) = F (h q x) → g q x = h q x := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    obtain ⟨V,hVo,hxV,hVi⟩ := hF (g p x)
    have hgV : ∀ᶠ qx : P × A in 𝓝 (p,x), g qx.1 qx.2 ∈ V :=
      hg.continuousAt (hVo.mem_nhds hxV)
    have hhV : ∀ᶠ qx : P × A in 𝓝 (p,x), h qx.1 qx.2 ∈ V :=
      hh.continuousAt (hVo.mem_nhds (by rwa [← hbase x]))
    filter_upwards [hgV,hhV] with qx hgx hhx
    exact hVi hgx hhx
  filter_upwards [he] with q hq x
  exact hq x (mem_univ _)

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.eventually_eq_of_compact_lifts_of_comp_eq do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Conditional compact lift uniqueness depends on forbidden axiom {ax}"
