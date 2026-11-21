import ExtendibilityPaper.Quantum.SourceGoodTripleReadout
import ExtendibilityPaper.Quantum.SourceSubannulusCopyGeometry

/-! # Actual copy geometry from the two good-triple subsources

The selected physical embeddings imply physical injectivity of each original
subsource. Their original source embeddings then construct the copied finite
occurrences. Only literal label coverage, agreement on G, and distinct source
points over C are supplied; no quantum readout identities are assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SourceGoodTripleRecovery
open Geometry Geometry.TameParameterSpace Geometry.TameRelative WorkingCollar
open TameStateFamily ImmersedConstraints
universe u vX wX vL wL vR wR
variable {d:ℕ} [NeZero d]
variable {MX:Type vX} [TopologicalSpace MX] [ChartedSpace (EuclideanHalfSpace d) MX]
variable {NX:Type wX} [TopologicalSpace NX] [ChartedSpace (Ambient (d-1)) NX]
variable [IsManifold (𝓡∂ d) ∞ MX] [IsManifold (𝓡 (d-1)) ∞ NX]
variable [CompactSpace MX] [T2Space MX]
variable {ML:Type vL} [TopologicalSpace ML] [ChartedSpace (EuclideanHalfSpace d) ML]
variable {NL:Type wL} [TopologicalSpace NL] [ChartedSpace (Ambient (d-1)) NL]
variable [IsManifold (𝓡∂ d) ∞ ML] [IsManifold (𝓡 (d-1)) ∞ NL]
variable [CompactSpace ML] [T2Space ML]
variable {bX:SmoothBoundary d MX NX} {bL:SmoothBoundary d ML NL}
variable {R r:ℝ} {fixedX:Set NX} {fixedL:Set NL}
variable {H:AmbientSpinSystem.{0,u} (Ambient d)}
variable {FX:Reference bX R fixedX} {pX:Region FX} {FL:Reference bL R fixedL}
variable {hr:0<r} {hwide:8*r<R} {V:Set (Ambient d)}

namespace ReadoutGeometry
variable (E:ReadoutGeometry H FX pX FL hr hwide V)

include E in
/-- Every original source point lies in the selected witness, so the
retained selected physical injectivity gives actual original injectivity. -/
theorem original_physical_injective : Function.Injective (originalSource H FL.base).map := by
  intro x y hxy
  exact DoubledOriginalSubsourceReadout.original_injOn fixedL r E.physical_injective
    (mem_univ x) (mem_univ y) hxy

end ReadoutGeometry

variable {MR:Type vR} [TopologicalSpace MR] [ChartedSpace (EuclideanHalfSpace d) MR]
variable {NR:Type wR} [TopologicalSpace NR] [ChartedSpace (Ambient (d-1)) NR]
variable [IsManifold (𝓡∂ d) ∞ MR] [IsManifold (𝓡 (d-1)) ∞ NR]
variable [CompactSpace MR] [T2Space MR]
variable {bR:SmoothBoundary d MR NR} {fixedR:Set NR} {FR:Reference bR R fixedR}
variable (EL:ReadoutGeometry H FX pX FL hr hwide V)
variable (ER:ReadoutGeometry H FX pX FR hr hwide V)
variable (cfg:FiniteLocalAxioms.Configuration H.Site) (W:Finset H.Site)
variable (hleft:∀i∈(W\cfg.support)∪(cfg.B∪cfg.C),
  H.position i∈(originalSource H FL.base).map '' univ)
variable (hright:∀i∈(W\cfg.support)∪(cfg.C∪cfg.D),
  H.position i∈(originalSource H FR.base).map '' univ)
variable (hshared:∀i∈W\cfg.support,∀xL:ML,∀xR:MR,
  FL.base.f.map xL=H.position i → FR.base.f.map xR=H.position i →
  SelectedOriginalSubsource.originalMap EL.embedding xL=
    SelectedOriginalSubsource.originalMap ER.embedding xR)
variable (hseparate:∀i∈cfg.C,∀xL:ML,∀xR:MR,
  FL.base.f.map xL=H.position i → FR.base.f.map xR=H.position i →
  SelectedOriginalSubsource.originalMap EL.embedding xL≠
    SelectedOriginalSubsource.originalMap ER.embedding xR)

/-- The host is the original X source. Its two C factors are actual distinct
occurrences, and G remains exactly the original finite window minus support. -/
def copyGeometry : SourceFiniteRecovery.CopyGeometry H (originalSource H pX.val) cfg W :=
  SourceSubannulusCopyGeometry.ofEmbeddings
    (SelectedOriginalSubsource.embedding EL.embedding EL.visible)
    (SelectedOriginalSubsource.embedding ER.embedding ER.visible)
    EL.original_physical_injective ER.original_physical_injective
    cfg W hleft hright hshared hseparate

/-- The left copy is precisely the retained original subsource map. -/
theorem copyGeometry_left_copy
    (i:↥((W\cfg.support)∪(cfg.B∪cfg.C))) (x:ML)
    (hx:FL.base.f.map x=H.position i.val) :
    SelectedOriginalSubsource.originalMap EL.embedding x=
      (copyGeometry EL ER cfg W hleft hright hshared hseparate).leftMap
        ⟨H.position i.val,(copyGeometry EL ER cfg W hleft hright hshared hseparate).left i.val i.property⟩ :=
  SourceSubannulusCopyGeometry.ofEmbeddings_left_copy
    (SelectedOriginalSubsource.embedding EL.embedding EL.visible)
    (SelectedOriginalSubsource.embedding ER.embedding ER.visible)
    EL.original_physical_injective ER.original_physical_injective
    cfg W hleft hright hshared hseparate i x hx

/-- The right copy retains its own source point even above a shared physical C label. -/
theorem copyGeometry_right_copy
    (i:↥((W\cfg.support)∪(cfg.C∪cfg.D))) (x:MR)
    (hx:FR.base.f.map x=H.position i.val) :
    SelectedOriginalSubsource.originalMap ER.embedding x=
      (copyGeometry EL ER cfg W hleft hright hshared hseparate).rightMap
        ⟨H.position i.val,(copyGeometry EL ER cfg W hleft hright hshared hseparate).right i.val i.property⟩ :=
  SourceSubannulusCopyGeometry.ofEmbeddings_right_copy
    (SelectedOriginalSubsource.embedding EL.embedding EL.visible)
    (SelectedOriginalSubsource.embedding ER.embedding ER.visible)
    EL.original_physical_injective ER.original_physical_injective
    cfg W hleft hright hshared hseparate i x hx

end ExtendibilityPaper.SourceGoodTripleRecovery
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SourceGoodTripleRecovery.ReadoutGeometry.original_physical_injective,
      ``ExtendibilityPaper.SourceGoodTripleRecovery.copyGeometry,
      ``ExtendibilityPaper.SourceGoodTripleRecovery.copyGeometry_left_copy,
      ``ExtendibilityPaper.SourceGoodTripleRecovery.copyGeometry_right_copy] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
