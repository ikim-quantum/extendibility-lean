import ExtendibilityPaper.Geometry.WorkingCollarLiftInterior
import ExtendibilityPaper.Geometry.WorkingCollarNearby
import ExtendibilityPaper.Geometry.WorkingCollarRestriction

/-!
# Nearby maps of entire completed witnesses

A narrower closed completion lies strictly inside a wider completion's
physical chart domain. Its whole physical map therefore lifts nearby,
jointly continuously, retaining every source sheet and a strict outer margin.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

namespace WorkingCollar

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace M] [T2Space M] in
/-- A closed completion has no height below its actual outer endpoint. -/
theorem height_lower_bound {c : ℝ} (hc : 0 ≤ c) (z : Completion b c) :
    -c ≤ z.val.2 := by
  rcases z.property with h | h
  · rw [h]
    exact neg_nonpos.mpr hc
  · exact h.2.1

def inclusionContinuous {c a : ℝ} (hca : c ≤ a) : C(Completion b c, Completion b a) :=
  ⟨inclusion hca, continuous_inclusion hca⟩

end WorkingCollar

namespace TameParameterSpace.Point

/-- Lift the entire smaller witness completion, including its closed outer
boundary, into a wider source. The only margin premise is geometric width. -/
theorem nonempty_nearbyCompletionLift (p : Point b R)
    (a c : ℝ) (hc : 0 ≤ c) (hca : c < a) (haR : a < R)
    (δ : ℝ) (hcδ : c < δ) :
    Nonempty (NearbyMapLift (p.completedMap a) (WorkingCollar.inclusionContinuous hca.le)
      (p.completedContinuous c) {z | -δ < z.val.2}) := by
  have ha : 0 < a := hc.trans_lt hca
  apply nonempty_nearbyMapLift (p.completedMap a) (p.continuous_completedMap a)
    (p.completedMap_isLocallyInjective a ha.le haR)
    (WorkingCollar.inclusionContinuous hca.le) (p.completedContinuous c)
  · intro x
    exact p.completedMap_inclusion hca.le x
  · intro x
    exact p.exists_interior_openPartialHomeomorph a ha haR _
      (lt_of_lt_of_le (neg_lt_neg hca) (WorkingCollar.height_lower_bound hc x))
  · exact isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
  · intro x
    exact lt_of_lt_of_le (neg_lt_neg hcδ) (WorkingCollar.height_lower_bound hc x)

def nearbyCompletionLift (p : Point b R)
    (a c : ℝ) (hc : 0 ≤ c) (hca : c < a) (haR : a < R)
    (δ : ℝ) (hcδ : c < δ) :
    NearbyMapLift (p.completedMap a) (WorkingCollar.inclusionContinuous hca.le)
      (p.completedContinuous c) {z | -δ < z.val.2} :=
  Classical.choice (p.nonempty_nearbyCompletionLift a c hc hca haR δ hcδ)

/-- Raw tame parameters near p admit one jointly continuous physical lift
of the whole narrower completion, with no assumption of a quantum witness. -/
theorem exists_open_completed_lift (p : Point b R)
    (a c : ℝ) (hc : 0 ≤ c) (hca : c < a) (haR : a < R)
    (δ : ℝ) (hcδ : c < δ) :
    ∃ (U : Set (Point b R)) (_hU : IsOpen U) (hp : p ∈ U)
      (lift : U × WorkingCollar.Completion b c → WorkingCollar.Completion b a),
      Continuous lift ∧
      (∀ q : U, ∀ x, p.completedMap a (lift (q, x)) = q.val.completedMap c x) ∧
      (∀ x, lift (⟨p, hp⟩, x) = WorkingCollar.inclusion hca.le x) ∧
      (∀ q : U, ∀ x, -δ < (lift (q, x)).val.2) := by
  let L := p.nearbyCompletionLift a c hc hca haR δ hcδ
  let U : Set (Point b R) := (fun q => q.completedContinuous c) ⁻¹' L.maps
  have hU : IsOpen U := L.open_maps.preimage (continuous_completedContinuous hc)
  have hp : p ∈ U := L.base_mem
  let φ : U → L.maps := fun q => ⟨q.val.completedContinuous c, q.property⟩
  have hφ : Continuous φ :=
    ((continuous_completedContinuous hc).comp continuous_subtype_val).subtype_mk _
  let lift : U × WorkingCollar.Completion b c → WorkingCollar.Completion b a :=
    fun qx => L.lift (φ qx.1, qx.2)
  refine ⟨U, hU, hp, lift,
    L.continuous_lift.comp ((hφ.comp continuous_fst).prodMk continuous_snd), ?_, ?_, ?_⟩
  · intro q x
    exact L.physical (φ q,x)
  · intro x
    exact L.base_lift x
  · intro q x
    exact L.map_margin (φ q) x

end TameParameterSpace.Point
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.TameParameterSpace.Point.nonempty_nearbyCompletionLift,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_completed_lift] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
