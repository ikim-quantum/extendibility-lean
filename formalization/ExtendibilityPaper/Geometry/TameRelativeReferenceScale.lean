import ExtendibilityPaper.Geometry.TameRelativeParameters
import ExtendibilityPaper.Geometry.RoundBallFixedScale

/-!
# Restriction of a relative reference to a smaller tame scale

The immersion, normal and every completed physical map remain unchanged.
The closed fixed collar is the literal truncation of the original closed
collar, including its endpoint at the new radius.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry
open TameParameterSpace WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [T2Space M] {b : SmoothBoundary d M N} {R Q : ℝ}

namespace TameParameterSpace.Point

/-- The chosen smaller collar agrees with the original actual collar on its source. -/
theorem restrictScale_collar_apply (p : Point b R) (hQ : 0 < Q) (hQR : Q ≤ R)
    (n : N) {t : ℝ} (ht : 0 ≤ t) (htQ : t < Q) :
    (p.restrictScale hQ hQR).collar.chart (n,inwardHalf t) =
      p.collar.chart (n,inwardHalf t) := by
  let q := p.restrictScale hQ hQR
  let : PreconnectedSpace (Icc (0 : ℝ) t) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have heq : (fun s : Icc (0 : ℝ) t => q.inwardStrip t (n,s)) =
      (fun s => p.inwardStrip t (n,s)) := by
    refine (T2Space.isSeparatedMap p.f.map).eq_of_comp_eq p.f.isLocallyInjective
      ((q.continuous_inwardStrip htQ).comp (continuous_const.prodMk continuous_id))
      ((p.continuous_inwardStrip (htQ.trans_le hQR)).comp
        (continuous_const.prodMk continuous_id)) ?_ ⟨0,le_rfl,ht⟩ ?_
    · funext s
      exact (q.map_inwardStrip htQ (n,s)).trans
        (p.map_inwardStrip (htQ.trans_le hQR) (n,s)).symm
    · exact (q.inwardStrip_zero ht n).trans (p.inwardStrip_zero ht n).symm
  exact congrFun heq ⟨t,ht,le_rfl⟩

end TameParameterSpace.Point

namespace ClosedFixedNormalCollar

/-- Truncate the actual closed collar, without changing any source point. -/
def restrictScale {p : Point b R} {K : Set N} (c : ClosedFixedNormalCollar p K)
    (hQ : 0 < Q) (hQR : Q ≤ R) : ClosedFixedNormalCollar (p.restrictScale hQ hQR) K where
  map z := c.map (z.1,⟨z.2.val,z.2.property.1,z.2.property.2.trans hQR⟩)
  continuous_map := c.continuous_map.comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  agrees_inner z hz := (c.agrees_inner _ (hz.trans_le hQR)).trans
    (p.restrictScale_collar_apply hQ hQR z.1.val z.2.property.1 hz).symm
  boundary_eq n := c.boundary_eq n
  normal_formula _z := c.normal_formula _

@[simp] theorem restrictScale_map {p : Point b R} {K : Set N}
    (c : ClosedFixedNormalCollar p K) (hQ : 0 < Q) (hQR : Q ≤ R)
    (z : K × Icc (0 : ℝ) Q) :
    (c.restrictScale hQ hQR).map z =
      c.map (z.1,⟨z.2.val,z.2.property.1,z.2.property.2.trans hQR⟩) := rfl

theorem restrictScale_region_subset {p : Point b R} {K : Set N}
    (c : ClosedFixedNormalCollar p K) (hQ : 0 < Q) (hQR : Q ≤ R) :
    (c.restrictScale hQ hQR).region ⊆ c.region := by
  rintro _ ⟨z,rfl⟩
  exact ⟨_,rfl⟩

end ClosedFixedNormalCollar

namespace TameRelative.Reference
variable {fixed : Set N}

/-- A smaller reference retains the same physical geometry and literal closed collar. -/
def restrictScale (F : TameRelative.Reference b R fixed) (hQ : 0 < Q) (hQR : Q ≤ R) :
    TameRelative.Reference b Q fixed where
  base := F.base.restrictScale hQ hQR
  fixed_clopen := F.fixed_clopen
  collar := F.collar.restrictScale hQ hQR
  physical_isEmbedding := by
    have hi : IsEmbedding (Set.inclusion (Icc_subset_Icc_right hQR) : Icc (0:ℝ) Q → Icc (0:ℝ) R) :=
      IsEmbedding.inclusion _
    exact F.physical_isEmbedding.comp (IsEmbedding.id.prodMap hi)

@[simp] theorem restrictScale_base (F : TameRelative.Reference b R fixed)
    (hQ : 0 < Q) (hQR : Q ≤ R) :
    (F.restrictScale hQ hQR).base = F.base.restrictScale hQ hQR := rfl

@[simp] theorem restrictScale_completedMap (F : TameRelative.Reference b R fixed)
    (hQ : 0 < Q) (hQR : Q ≤ R) (a : ℝ) :
    (F.restrictScale hQ hQR).base.completedMap a = F.base.completedMap a := rfl

@[simp] theorem restrictScale_collar_map (F : TameRelative.Reference b R fixed)
    (hQ : 0 < Q) (hQR : Q ≤ R) (z : fixed × Icc (0 : ℝ) Q) :
    (F.restrictScale hQ hQR).collar.map z =
      F.collar.map (z.1,⟨z.2.val,z.2.property.1,z.2.property.2.trans hQR⟩) := rfl

end TameRelative.Reference
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.restrictScale_collar_apply,
    ``ExtendibilityPaper.Geometry.ClosedFixedNormalCollar.restrictScale,
    ``ExtendibilityPaper.Geometry.ClosedFixedNormalCollar.restrictScale_region_subset,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.restrictScale,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.restrictScale_completedMap,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.restrictScale_collar_map] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
