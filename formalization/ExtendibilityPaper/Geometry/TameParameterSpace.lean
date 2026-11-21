import ExtendibilityPaper.Geometry.SmoothRegion
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.CompactOpen

/-!
# Tame immersions with their genuine compact-open C¹ topology

A point contains geometric data only. Its topology observes the immersion,
normal, and their actual tangent maps, and ignores arbitrary totalizations of
collar charts. No local quantum comparisons are assumed.

The family continuity criterion below is a helper. `TameParameterCanonical`
proves that a tame immersion determines its parameter uniquely, and
`OutwardNormalFamilyLift` proves continuity of raw jointly smooth tame
families in this topology, deriving normal smoothness without additional
family regularity assumptions.
-/

noncomputable section
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.TameParameterSpace
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

structure Point (b : SmoothBoundary d M N) (R : ℝ) where
  f : ImmersedRegion d M N
  boundary_eq : f.boundary = b
  normal : f.UnitNormal
  positive : 0 < R
  curvature : f.CurvatureBound normal R
  collar_exists : Nonempty (f.InnerNormalCollar normal R)

namespace Point
variable {b : SmoothBoundary d M N} {R : ℝ}

def collar (p : Point b R) : p.f.InnerNormalCollar p.normal R := p.collar_exists.some

theorem isTame (p : Point b R) : p.f.IsTame R :=
  ⟨p.positive, p.normal, p.curvature, p.collar_exists⟩

def mapContinuous (p : Point b R) : C(M, Ambient d) :=
  ⟨p.f.map, p.f.map.contMDiff.continuous⟩

def normalContinuous (p : Point b R) : C(N, Ambient d) :=
  ⟨p.normal.map, p.normal.map.contMDiff.continuous⟩

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]

def tangentContinuous (p : Point b R) :
    C(TangentBundle (𝓡∂ d) M, TangentBundle (𝓡 d) (Ambient d)) :=
  ⟨tangentMap (𝓡∂ d) (𝓡 d) p.f.map,
    p.f.map.contMDiff.continuous_tangentMap (by simp)⟩

def normalTangentContinuous (p : Point b R) :
    C(TangentBundle (𝓡 (d - 1)) N, TangentBundle (𝓡 d) (Ambient d)) :=
  ⟨tangentMap (𝓡 (d - 1)) (𝓡 d) p.normal.map,
    p.normal.map.contMDiff.continuous_tangentMap (by simp)⟩

/-- The four compact-open coordinates giving the C¹ topology. -/
def encode (p : Point b R) :=
  (p.mapContinuous, p.tangentContinuous, p.normalContinuous, p.normalTangentContinuous)

instance : TopologicalSpace (Point b R) := TopologicalSpace.induced encode inferInstance

theorem continuous_encode : Continuous (encode : Point b R → _) := continuous_induced_dom

theorem continuous_mapContinuous : Continuous (mapContinuous : Point b R → _) :=
  continuous_encode.fst

theorem continuous_tangentContinuous : Continuous (tangentContinuous : Point b R → _) :=
  continuous_encode.snd.fst

theorem continuous_normalContinuous : Continuous (normalContinuous : Point b R → _) :=
  continuous_encode.snd.snd.fst

theorem continuous_normalTangentContinuous :
    Continuous (normalTangentContinuous : Point b R → _) := continuous_encode.snd.snd.snd

/-- Sufficient continuity criterion on the actual jointly evaluated maps and
first derivatives. It does not assert that raw smooth families already lift. -/
theorem continuous_of_uncurry {P : Type*} [TopologicalSpace P] (p : P → Point b R)
    (hf : Continuous (fun q : P × M => (p q.1).mapContinuous q.2))
    (hdf : Continuous (fun q : P × TangentBundle (𝓡∂ d) M => (p q.1).tangentContinuous q.2))
    (hn : Continuous (fun q : P × N => (p q.1).normalContinuous q.2))
    (hdn : Continuous (fun q : P × TangentBundle (𝓡 (d - 1)) N =>
      (p q.1).normalTangentContinuous q.2)) : Continuous p := by
  apply continuous_induced_rng.mpr
  exact (ContinuousMap.continuous_of_continuous_uncurry _ hf).prodMk
    ((ContinuousMap.continuous_of_continuous_uncurry _ hdf).prodMk
      ((ContinuousMap.continuous_of_continuous_uncurry _ hn).prodMk
        (ContinuousMap.continuous_of_continuous_uncurry _ hdn)))

end Point
end ExtendibilityPaper.Geometry.TameParameterSpace

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.TameParameterSpace.Point.collar,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.isTame,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_encode,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_of_uncurry] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
