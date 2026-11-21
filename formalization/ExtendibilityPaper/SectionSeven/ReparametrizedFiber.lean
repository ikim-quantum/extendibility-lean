import ExtendibilityPaper.Quantum.TameReparametrizationRecovery
import ExtendibilityPaper.Quantum.TameTrivialAncilla

/-! Reversible channels on ordinary information convexes under a smooth
change of the material coordinates. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionSeven
open Geometry Geometry.TameParameterSpace TameStateFamily TameReparametrization

universe u
variable {d : ℕ} [NeZero d]
variable {M M' N N' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (EuclideanHalfSpace d) M']
  [ChartedSpace (Ambient (d-1)) N] [ChartedSpace (Ambient (d-1)) N']
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M']
  [IsManifold (𝓡 (d-1)) ∞ N] [IsManifold (𝓡 (d-1)) ∞ N']
  [CompactSpace M] [T2Space M] [CompactSpace M'] [T2Space M']
variable {b : SmoothBoundary d M N} {b' : SmoothBoundary d M' N'}
variable {R r a : ℝ} {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}

def reparametrizedFiber (e : SmoothBoundaryReparametrization b' b) (p : Point b R)
    (data : BallDataOn H U R) (ha : 0 ≤ a) (haR : a < R)
    (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < a) :
    ChannelIso (stateSet data a ha haR hr hrR hw (e.point p))
      (stateSet data a ha haR hr hrR hw p) := by
  apply ChannelIso.ofTrivialAncilla (toTarget e p a ha haR) (fromTarget e p a ha haR)
    (mem_stateSet_iff_trivialAncilla data a ha haR hr hrR hw (e.point p))
    (mem_stateSet_iff_trivialAncilla data a ha haR hr hrR hw p)
  · intro ρ hρ
    have h := stateSetWithAncilla_toTarget_iff e p a ha haR data ∅ hr hrR hw PUnit.{1} ρ
    simp only [preimage_empty, TameSelectedStateFamily.stateSetWithAncilla_empty] at h
    exact h.mp hρ
  · intro ρ hρ
    have h := stateSetWithAncilla_fromTarget_iff e p a ha haR data ∅ hr hrR hw PUnit.{1} ρ
    simp only [preimage_empty, TameSelectedStateFamily.stateSetWithAncilla_empty] at h
    exact h.mp hρ
  · exact fun ρ _ => fromTarget_toTarget e p a ha haR _ ρ
  · exact fun ρ _ => toTarget_fromTarget e p a ha haR _ ρ

end ExtendibilityPaper.SectionSeven
