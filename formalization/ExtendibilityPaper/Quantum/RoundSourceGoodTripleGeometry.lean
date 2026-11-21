import ExtendibilityPaper.Quantum.RoundGoodTripleGeometry
import ExtendibilityPaper.Quantum.SourceFiniteRecovery

/-!
# Good-triple geometry on the actual immersed source

Only the physical readout occurrences in the actual smooth host are used.
The host is not identified with an independently constructed topological
double, and no equality of physical maps at unused seam points is required.
The copied G factors coincide and the two C copies are distinct in the
actual host. All fields are geometric, before any quantum state is supplied.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Set Topology Metric
open scoped Manifold ContDiff

namespace ExtendibilityPaper.RoundSourceGoodTripleGeometry
open Geometry Geometry.RoundAnnulus Geometry.TameRelative WorkingCollar
open TameStateFamily ImmersedConstraints FiniteLocalAxioms RoundGoodTripleGeometry
universe u
variable {d : ℕ} [NeZero d]
variable (H : AmbientSpinSystem.{0,u} (Ambient d))
variable (center : Ambient d) (L R : ℝ) (hR : 0<R) (hL : 4*R≤L)
variable {r : ℝ} (hr : 0<r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
variable (U : Set (Ambient d)) (cfg : Configuration H.Site)

/-- Actual completed subannuli and the source occurrences needed for the
two readouts. No globally physical identification with a native double is
an input; all quantum states and agreements are constructed later. -/
structure Data where
  terminal_buffer : (terminalPoint d center L R hR hL).HasDataBuffer U (8*r)
  host : BufferedRegion (terminalReference d center L R hR hL) (8*r) U
  host_path : Path host ⟨Region.basePoint (terminalReference d center L R hR hL),terminal_buffer⟩
  left : RoundGoodTripleGeometry.Subannulus H center L R hR hL hr hscale U terminal_buffer host
  right : RoundGoodTripleGeometry.Subannulus H center L R hR hL hr hscale U terminal_buffer host
  copies : SourceFiniteRecovery.CopyGeometry H (originalSource H host.val.val)
    cfg (windowSites H center L)
  support_subset : cfg.support ⊆ windowSites H center L
  left_labels : ∀ i ∈ (windowSites H center L \ cfg.support) ∪ (cfg.B ∪ cfg.C),
    H.position i ∈ (originalSource H left.point.val.val).map '' univ
  right_labels : ∀ i ∈ (windowSites H center L \ cfg.support) ∪ (cfg.C ∪ cfg.D),
    H.position i ∈ (originalSource H right.point.val.val).map '' univ
  left_copy : ∀ (i : ↥((windowSites H center L \ cfg.support) ∪ (cfg.B ∪ cfg.C)))
      (x : Geometry.RoundAnnulus.Source d), left.point.val.val.f.map x = H.position i.val →
    SelectedOriginalSubsource.originalMap left.embedding x =
      copies.leftMap ⟨H.position i.val,copies.left i.val i.property⟩
  right_copy : ∀ (i : ↥((windowSites H center L \ cfg.support) ∪ (cfg.C ∪ cfg.D)))
      (x : Geometry.RoundAnnulus.Source d), right.point.val.val.f.map x = H.position i.val →
    SelectedOriginalSubsource.originalMap right.embedding x =
      copies.rightMap ⟨H.position i.val,copies.right i.val i.property⟩

namespace Data
variable (g : Data H center L R hR hL hr hscale U cfg)

include g in
/-- The original exterior spectator and BC are in the same physical window. -/
theorem left_labels_subset : (windowSites H center L \ cfg.support) ∪ (cfg.B ∪ cfg.C) ⊆
    windowSites H center L :=
  Finset.union_subset Finset.sdiff_subset (cfg.output_subset.trans g.support_subset)

include g in
/-- The second readout has the identical complete exterior spectator. -/
theorem right_labels_subset : (windowSites H center L \ cfg.support) ∪ (cfg.C ∪ cfg.D) ⊆
    windowSites H center L :=
  Finset.union_subset Finset.sdiff_subset (cfg.cd_subset.trans g.support_subset)

end Data
end ExtendibilityPaper.RoundSourceGoodTripleGeometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.left_labels_subset,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.right_labels_subset] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
