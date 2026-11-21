import ExtendibilityPaper.Geometry.TameParameterSpace
import ExtendibilityPaper.Geometry.OutwardNormal

/-!
# Tame parameters contain no extra choice of outward orientation

The genuine inward collar determines the normal uniquely. A tame immersion
therefore determines a unique parameter, even when its collar charts are
constructed in different ways.
-/

noncomputable section
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}

theorem eq_of_immersion_eq (p q : Point b R) (h : p.f = q.f) : p = q := by
  rcases p with ⟨f, hf, n, hR, hn, hu⟩
  rcases q with ⟨g, hg, m, hR', hm, hv⟩
  change f = g at h
  subst g
  have hnm : n = m := ImmersedRegion.UnitNormal.eq_of_innerCollars hR hR' hu hv
  subst m
  rfl

theorem immersion_injective : Function.Injective (fun p : Point b R => p.f) :=
  fun p q h => eq_of_immersion_eq p q h

/-- Pointwise genuine tameness supplies all the geometric parameter data. -/
def ofTame (f : ImmersedRegion d M N) (hb : f.boundary = b) (h : f.IsTame R) : Point b R :=
  { f := f
    boundary_eq := hb
    normal := h.2.choose
    positive := h.1
    curvature := h.2.choose_spec.1
    collar_exists := h.2.choose_spec.2 }

@[simp] theorem ofTame_f (f : ImmersedRegion d M N) (hb : f.boundary = b) (h : f.IsTame R) :
    (ofTame f hb h).f = f := rfl

@[simp] theorem ofTame_self (p : Point b R) : ofTame p.f p.boundary_eq p.isTame = p :=
  eq_of_immersion_eq _ _ rfl

/-- Different witnesses of genuine tameness produce exactly the same parameter. -/
theorem ofTame_eq (f : ImmersedRegion d M N) (hb : f.boundary = b)
    (h h' : f.IsTame R) : ofTame f hb h = ofTame f hb h' :=
  eq_of_immersion_eq _ _ rfl

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.TameParameterSpace.Point.eq_of_immersion_eq,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.ofTame,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.ofTame_self] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
