import ExtendibilityPaper.Geometry.TamePointReparametrizationTopology
import ExtendibilityPaper.Geometry.TameReferenceReparametrization

/-! # Relative tame-region homeomorphisms from smooth source coordinates

Fixed physical boundary positions and normals are equivalent in the old
and new coordinates. Restricting the genuine C¹ point homeomorphism gives
the relative-region homeomorphism over the transported full closed collar.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization
open TameParameterSpace TameRelative
variable {d : ℕ} [NeZero d]
variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (EuclideanHalfSpace d) M']
variable {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace (Ambient (d-1)) N] [ChartedSpace (Ambient (d-1)) N']
variable {b' : SmoothBoundary d M' N'} {b : SmoothBoundary d M N}
variable [T2Space M]
variable (e : SmoothBoundaryReparametrization b' b) {R : ℝ} {K : Set N}
variable (F : Reference b R K)

/-- The relative-region predicate is exactly invariant in the transported
boundary coordinates; no fixed-map or fixed-normal certificate is added. -/
theorem region_property_iff (p : Point b R) :
    ((∀ n ∈ K, p.f.map (b.inclusion n) = F.base.f.map (b.inclusion n)) ∧
      EqOn p.normal.map F.base.normal.map K) ↔
    ((∀ n ∈ e.boundary ⁻¹' K,
      (e.point p).f.map (b'.inclusion n) = (e.reference F).base.f.map (b'.inclusion n)) ∧
      EqOn (e.point p).normal.map (e.reference F).base.normal.map (e.boundary ⁻¹' K)) := by
  constructor
  · rintro ⟨hb,hn⟩
    constructor
    · intro n hnK
      simpa only [reference_base,point_map,e.commute] using hb (e.boundary n) hnK
    · intro n hnK
      exact hn hnK
  · rintro ⟨hb,hn⟩
    constructor
    · intro n hnK
      have hpre : e.boundary.symm n ∈ e.boundary ⁻¹' K := by
        simpa only [mem_preimage,e.boundary.apply_symm_apply] using hnK
      have h := hb (e.boundary.symm n) hpre
      simpa only [reference_base,point_map,e.commute,e.boundary.apply_symm_apply] using h
    · intro n hnK
      have hpre : e.boundary.symm n ∈ e.boundary ⁻¹' K := by
        simpa only [mem_preimage,e.boundary.apply_symm_apply] using hnK
      have h := hn hpre
      simpa only [reference_base,point_normal,e.boundary.apply_symm_apply] using h

/-- The actual same physical relative region in the new smooth source coordinates. -/
def region (p : Region F) : Region (e.reference F) :=
  ⟨e.point p.val,(e.region_property_iff F p.val).mp p.property⟩

@[simp] theorem region_val (p : Region F) : (e.region F p).val = e.point p.val := rfl

@[simp] theorem region_basePoint :
    e.region F (Region.basePoint F) = Region.basePoint (e.reference F) := rfl

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M']
variable [IsManifold (𝓡 (d-1)) ∞ N] [IsManifold (𝓡 (d-1)) ∞ N']

theorem continuous_region : Continuous (e.region F) :=
  (e.continuous_point.comp continuous_subtype_val).subtype_mk _

/-- The inverse restricts the inverse point map directly, avoiding casts of
iterated reference fixed sets or choices of closed collar parametrizations. -/
def regionHomeomorph : Region F ≃ₜ Region (e.reference F) :=
  e.pointHomeomorph.subtype (e.region_property_iff F)

@[simp] theorem regionHomeomorph_apply (p : Region F) :
    e.regionHomeomorph F p = e.region F p := rfl

@[simp] theorem regionHomeomorph_symm_val (p : Region (e.reference F)) :
    ((e.regionHomeomorph F).symm p).val = e.symm.point p.val := rfl

@[simp] theorem regionHomeomorph_basePoint :
    e.regionHomeomorph F (Region.basePoint F) = Region.basePoint (e.reference F) := rfl

end ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.region_property_iff,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.region,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.region_val,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.region_basePoint,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.continuous_region,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.regionHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.regionHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.regionHomeomorph_symm_val,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.regionHomeomorph_basePoint] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
