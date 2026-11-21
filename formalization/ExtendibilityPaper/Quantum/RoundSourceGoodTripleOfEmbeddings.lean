import ExtendibilityPaper.Quantum.RoundSourceGoodTripleGeometry
import ExtendibilityPaper.Quantum.SourceSubannulusCopyGeometry

/-!
# Direct-source good triples from the actual original embeddings

The completed subannuli supply their original physical injectivity and
their original inclusions in the common host. Agreement over the exterior
labels and separation over C then construct all finite copy data and the
pointwise copy equations. No independently constructed double is used.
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
variable (hbuffer : (terminalPoint d center L R hR hL).HasDataBuffer U (8*r))
variable (host : BufferedRegion (terminalReference d center L R hR hL) (8*r) U)
variable (host_path : Path host
  ⟨Region.basePoint (terminalReference d center L R hR hL),hbuffer⟩)
variable (left right : RoundGoodTripleGeometry.Subannulus
  H center L R hR hL hr hscale U hbuffer host)
variable (hsupport : cfg.support ⊆ windowSites H center L)
variable (hleft : ∀ i ∈ (windowSites H center L \ cfg.support) ∪ (cfg.B ∪ cfg.C),
  H.position i ∈ (originalSource H left.point.val.val).map '' univ)
variable (hright : ∀ i ∈ (windowSites H center L \ cfg.support) ∪ (cfg.C ∪ cfg.D),
  H.position i ∈ (originalSource H right.point.val.val).map '' univ)
variable (hshared : ∀ i ∈ windowSites H center L \ cfg.support,
  ∀ xL xR : Geometry.RoundAnnulus.Source d,
  left.point.val.val.f.map xL = H.position i →
  right.point.val.val.f.map xR = H.position i →
  SelectedOriginalSubsource.originalMap left.embedding xL =
    SelectedOriginalSubsource.originalMap right.embedding xR)
variable (hseparate : ∀ i ∈ cfg.C, ∀ xL xR : Geometry.RoundAnnulus.Source d,
  left.point.val.val.f.map xL = H.position i →
  right.point.val.val.f.map xR = H.position i →
  SelectedOriginalSubsource.originalMap left.embedding xL ≠
    SelectedOriginalSubsource.originalMap right.embedding xR)

/-- Construct a good triple directly from actual subannulus inclusions.
The only cross-copy hypotheses concern actual host points over G and C. -/
def ofEmbeddings : Data H center L R hR hL hr hscale U cfg where
  terminal_buffer := hbuffer
  host := host
  host_path := host_path
  left := left
  right := right
  copies := SourceSubannulusCopyGeometry.ofEmbeddings
    left.originalEmbedding right.originalEmbedding
    left.original_physical_injective right.original_physical_injective
    cfg (windowSites H center L) hleft hright hshared hseparate
  support_subset := hsupport
  left_labels := hleft
  right_labels := hright
  left_copy := SourceSubannulusCopyGeometry.ofEmbeddings_left_copy
    left.originalEmbedding right.originalEmbedding
    left.original_physical_injective right.original_physical_injective
    cfg (windowSites H center L) hleft hright hshared hseparate
  right_copy := SourceSubannulusCopyGeometry.ofEmbeddings_right_copy
    left.originalEmbedding right.originalEmbedding
    left.original_physical_injective right.original_physical_injective
    cfg (windowSites H center L) hleft hright hshared hseparate

/-- The resulting host is exactly the supplied original host. -/
@[simp] theorem ofEmbeddings_host :
    (ofEmbeddings H center L R hR hL hr hscale U cfg hbuffer host host_path
      left right hsupport hleft hright hshared hseparate).host = host := rfl

/-- The left completed subannulus is retained unchanged. -/
@[simp] theorem ofEmbeddings_left :
    (ofEmbeddings H center L R hR hL hr hscale U cfg hbuffer host host_path
      left right hsupport hleft hright hshared hseparate).left = left := rfl

/-- The right completed subannulus is retained unchanged. -/
@[simp] theorem ofEmbeddings_right :
    (ofEmbeddings H center L R hR hL hr hscale U cfg hbuffer host host_path
      left right hsupport hleft hright hshared hseparate).right = right := rfl

end ExtendibilityPaper.RoundSourceGoodTripleGeometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.RoundSourceGoodTripleGeometry.ofEmbeddings,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.ofEmbeddings_host,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.ofEmbeddings_left,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.ofEmbeddings_right] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
