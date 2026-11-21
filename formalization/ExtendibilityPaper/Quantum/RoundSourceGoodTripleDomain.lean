import ExtendibilityPaper.Quantum.RoundSourceGoodTripleGeometry

/-!
# Enlarging the admitted domain of one actual good triple

The host, subannuli, source inclusions, and finite copy factors stay unchanged.
Only the proofs admitting full completion buffers and the corresponding
subtype-valued paths are enlarged. Thus geometry constructed in a fixed guard
can be reused in every containing finite data domain, before states are chosen.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.TameRelative.BufferedRegion
universe v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ} {fixed : Set N}
variable {F : Reference b R fixed} {a : ℝ} {U V W : Set (Ambient d)}

/-- The same relative point with its full buffer admitted in a larger domain. -/
def enlargeDomain (hUV : U⊆V) (p : BufferedRegion F a U) : BufferedRegion F a V :=
  ⟨p.val,p.property.mono hUV⟩

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]

theorem continuous_enlargeDomain (hUV : U⊆V) :
    Continuous (enlargeDomain (F:=F) (a:=a) hUV) :=
  continuous_subtype_val.subtype_mk _

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] in
@[simp] theorem enlargeDomain_val (hUV : U⊆V) (p : BufferedRegion F a U) :
    (enlargeDomain hUV p).val = p.val := rfl

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] in
@[simp] theorem enlargeDomain_trans (hUV : U⊆V) (hVW : V⊆W) (p : BufferedRegion F a U) :
    enlargeDomain hVW (enlargeDomain hUV p) = enlargeDomain (hUV.trans hVW) p := rfl

/-- The path has precisely the same underlying immersions at every time. -/
def enlargePath (hUV : U⊆V) {p q : BufferedRegion F a U} (γ : Path p q) :
    Path (enlargeDomain hUV p) (enlargeDomain hUV q) :=
  γ.map (continuous_enlargeDomain hUV)

@[simp] theorem enlargePath_val (hUV : U⊆V) {p q : BufferedRegion F a U}
    (γ : Path p q) (t : unitInterval) : (enlargePath hUV γ t).val = (γ t).val := rfl

end ExtendibilityPaper.Geometry.TameRelative.BufferedRegion

namespace ExtendibilityPaper.RoundGoodTripleGeometry.Subannulus
open Geometry Geometry.RoundAnnulus Geometry.TameRelative
universe u
variable {d : ℕ} [NeZero d]
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {center : Ambient d} {L R : ℝ} {hR : 0<R} {hL : 4*R≤L}
variable {r : ℝ} {hr : 0<r}
variable {hscale : r ≤ (MainScales.constants d).macroscopic*R}
variable {U V : Set (Ambient d)}
variable {hbuffer : (terminalPoint d center L R hR hL).HasDataBuffer U (8*r)}
variable {host : BufferedRegion (terminalReference d center L R hR hL) (8*r) U}
variable (Y : Subannulus H center L R hR hL hr hscale U hbuffer host)

/-- All actual subannulus geometry is retained when the admitted domain grows. -/
def enlarge (hUV : U⊆V) :
    Subannulus H center L R hR hL hr hscale V (hbuffer.mono hUV)
      (BufferedRegion.enlargeDomain hUV host) where
  point := BufferedRegion.enlargeDomain hUV Y.point
  path := BufferedRegion.enlargePath hUV Y.path
  embedding := Y.embedding
  isEmbedding := Y.isEmbedding
  visible := Y.visible
  selected := Y.selected
  collar := Y.collar
  physical_injective := Y.physical_injective
  physical_window := Y.physical_window

@[simp] theorem enlarge_point_val (hUV : U⊆V) : (Y.enlarge hUV).point.val = Y.point.val := rfl

@[simp] theorem enlarge_embedding (hUV : U⊆V) : (Y.enlarge hUV).embedding = Y.embedding := rfl

@[simp] theorem enlarge_path_val (hUV : U⊆V) (t : unitInterval) :
    ((Y.enlarge hUV).path t).val = (Y.path t).val := rfl

end ExtendibilityPaper.RoundGoodTripleGeometry.Subannulus

namespace ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data
open Geometry Geometry.RoundAnnulus Geometry.TameRelative
universe u
variable {d : ℕ} [NeZero d]
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {center : Ambient d} {L R : ℝ} {hR : 0<R} {hL : 4*R≤L}
variable {r : ℝ} {hr : 0<r}
variable {hscale : r ≤ (MainScales.constants d).macroscopic*R}
variable {U V W : Set (Ambient d)} {cfg : FiniteLocalAxioms.Configuration H.Site}
variable (g : Data H center L R hR hL hr hscale U cfg)

/-- One fixed geometry package works for every larger admitted domain.
Neither source occurrences nor the physical finite configuration change. -/
def enlarge (hUV : U⊆V) : Data H center L R hR hL hr hscale V cfg where
  terminal_buffer := g.terminal_buffer.mono hUV
  host := BufferedRegion.enlargeDomain hUV g.host
  host_path := BufferedRegion.enlargePath hUV g.host_path
  left := g.left.enlarge hUV
  right := g.right.enlarge hUV
  copies := g.copies
  support_subset := g.support_subset
  left_labels := g.left_labels
  right_labels := g.right_labels
  left_copy := g.left_copy
  right_copy := g.right_copy

@[simp] theorem enlarge_host_val (hUV : U⊆V) : (g.enlarge hUV).host.val = g.host.val := rfl

@[simp] theorem enlarge_left_point_val (hUV : U⊆V) :
    (g.enlarge hUV).left.point.val = g.left.point.val := rfl

@[simp] theorem enlarge_right_point_val (hUV : U⊆V) :
    (g.enlarge hUV).right.point.val = g.right.point.val := rfl

@[simp] theorem enlarge_copies (hUV : U⊆V) : (g.enlarge hUV).copies = g.copies := rfl

@[simp] theorem enlarge_left_embedding (hUV : U⊆V) :
    (g.enlarge hUV).left.embedding = g.left.embedding := rfl

@[simp] theorem enlarge_right_embedding (hUV : U⊆V) :
    (g.enlarge hUV).right.embedding = g.right.embedding := rfl

@[simp] theorem enlarge_host_path_val (hUV : U⊆V) (t : unitInterval) :
    ((g.enlarge hUV).host_path t).val = (g.host_path t).val := rfl

@[simp] theorem enlarge_refl : g.enlarge (Subset.refl U) = g := rfl

@[simp] theorem enlarge_trans (hUV : U⊆V) (hVW : V⊆W) :
    (g.enlarge hUV).enlarge hVW = g.enlarge (hUV.trans hVW) := rfl

end ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.TameRelative.BufferedRegion.enlargeDomain,
      ``ExtendibilityPaper.Geometry.TameRelative.BufferedRegion.continuous_enlargeDomain,
      ``ExtendibilityPaper.Geometry.TameRelative.BufferedRegion.enlargeDomain_val,
      ``ExtendibilityPaper.Geometry.TameRelative.BufferedRegion.enlargeDomain_trans,
      ``ExtendibilityPaper.Geometry.TameRelative.BufferedRegion.enlargePath,
      ``ExtendibilityPaper.Geometry.TameRelative.BufferedRegion.enlargePath_val,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Subannulus.enlarge,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Subannulus.enlarge_point_val,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Subannulus.enlarge_embedding,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Subannulus.enlarge_path_val,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.enlarge,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.enlarge_host_val,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.enlarge_left_point_val,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.enlarge_right_point_val,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.enlarge_copies,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.enlarge_left_embedding,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.enlarge_right_embedding,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.enlarge_host_path_val,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.enlarge_refl,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.enlarge_trans] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
