import ExtendibilityPaper.Geometry.TameRelativeBuffer
import ExtendibilityPaper.Quantum.TameSelectedQuantumChart

/-! Literal coordinate bridges between the manuscript's reference parameter
space and the selected-witness atlas parameter space. Every bridge keeps the
underlying tame immersion unchanged. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameRelativePointBridge
open Geometry Geometry.TameParameterSpace Geometry.TameRelative
open TameSelectedAnchoredChannel TameSelectedQuantumChart
universe v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ} {fixed : Set N}
variable (F : Reference b R fixed)

def stationary (p : Region F) : stationaryRegion F.base fixed :=
  ⟨p.val,fun n hn => ⟨p.property.1 n hn,p.property.2 hn⟩⟩

def relative (p : stationaryRegion F.base fixed) : Region F :=
  ⟨p.val,(fun n hn => (p.property n hn).1),(fun n hn => (p.property n hn).2)⟩

def stationaryHomeomorph : Region F ≃ₜ stationaryRegion F.base fixed where
  toFun := stationary F
  invFun := relative F
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def buffered (a : ℝ) (U : Set (Ambient d)) (p : BufferedRegion F a U) :
    BufferedRelativePoint F.base fixed a U :=
  ⟨p.val.val,(stationary F p.val).property,p.property⟩

def fromBuffered (a : ℝ) (U : Set (Ambient d))
    (p : BufferedRelativePoint F.base fixed a U) : BufferedRegion F a U :=
  ⟨relative F ⟨p.val,p.property.1⟩,p.property.2⟩

def bufferedHomeomorph (a : ℝ) (U : Set (Ambient d)) :
    BufferedRegion F a U ≃ₜ BufferedRelativePoint F.base fixed a U where
  toFun := buffered F a U
  invFun := fromBuffered F a U
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.subtype_mk _) : Continuous
      (fun p : BufferedRelativePoint F.base fixed a U =>
        relative F ⟨p.val,p.property.1⟩)).subtype_mk _

/-- The global-data inclusion adds only a tautological data buffer. -/
def global (a : ℝ) (p : Region F) : BufferedRelativePoint F.base fixed a univ :=
  buffered F a univ (BufferedRegion.ofGlobal F a p)

theorem continuous_global (a : ℝ) : Continuous (global F a) :=
  (bufferedHomeomorph F a univ).continuous.comp (BufferedRegion.continuous_ofGlobal F a)

@[simp] theorem global_val (a : ℝ) (p : Region F) : (global F a p).val = p.val := rfl

@[simp] theorem buffered_val (a : ℝ) (U : Set (Ambient d)) (p : BufferedRegion F a U) :
    (buffered F a U p).val = p.val.val := rfl

end ExtendibilityPaper.TameRelativePointBridge

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameRelativePointBridge.stationaryHomeomorph,
      ``ExtendibilityPaper.TameRelativePointBridge.bufferedHomeomorph,
      ``ExtendibilityPaper.TameRelativePointBridge.continuous_global] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
