import ExtendibilityPaper.Geometry.TameGrowthSourceGate

/-!
# Signed vertical support bounds for shifted physical gates

The support stays close to its starting height, rather than merely in a
symmetric interval about zero. This proves that repeated outward growth
leaves the deep inner core untouched.
-/

noncomputable section
open Set Metric
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry
namespace TameGrowth

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

theorem physicalGraphGate_support_height
    (e : (X × ℝ) ≃ₜ Y) (hinverse : LipschitzWith 2 e.symm)
    {U : Set X} {micro depth start : ℝ} (hmicro : 0 ≤ micro)
    {lower upper : X → ℝ}
    (hlower : ∀ x ∈ U, |lower x - start| ≤ depth)
    (hupper : ∀ x ∈ U, |upper x - start| ≤ depth)
    {p : X × ℝ} (hp : e p ∈ (physicalGraphGate e U lower upper micro).support) :
    |p.2 - start| ≤ depth + 2*micro := by
  have hsheet (h : X → ℝ) (hh : ∀ x ∈ U, |h x - start| ≤ depth)
      (hp : e p ∈ thickening micro (e '' graphSheet U h)) :
      |p.2 - start| ≤ depth + 2*micro := by
    obtain ⟨z,⟨q,hq,rfl⟩,hpq⟩ := mem_thickening_iff.mp hp
    have hinv := hinverse.dist_le_mul (e p) (e q)
    simp only [e.symm_apply_apply, NNReal.coe_ofNat] at hinv
    have hdist : dist p q < 2*micro := hinv.trans_lt (by linarith)
    have hsnd : |p.2-q.2| ≤ dist p q := le_max_right _ _
    have hheight : |q.2-start| ≤ depth := hq.2 ▸ hh q.1 hq.1
    have htri : |p.2-start| ≤ |p.2-q.2|+|q.2-start| := by
      convert abs_add_le (p.2-q.2) (q.2-start) using 1 <;> ring_nf
    linarith
  rcases hp with (hband | hlo) | hhi
  · obtain ⟨q,hq,heq⟩ := hband
    have hqp : q = p := e.injective heq
    subst q
    have hlo := (abs_le.mp (hlower p.1 hq.1)).1
    have hhi := (abs_le.mp (hupper p.1 hq.1)).2
    apply abs_le.mpr
    constructor <;> linarith [hq.2.1,hq.2.2]
  · exact hsheet lower hlower hlo
  · exact hsheet upper hupper hhi

end TameGrowth

namespace ImmersedRegion.LocalBoundaryGraph

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R : ℝ}

/-- A copied source gate lies in the same signed vertical strip as its
physical coordinate gate. -/
theorem sourceGraphGate_support_height (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {s micro depth start : ℝ} (hmicro : 0 ≤ micro)
    {lower upper : normalHyperplane (normal.map y) → ℝ}
    (hlower : ∀ x ∈ closedBall (f.projectedBoundary normal y y) s, |lower x-start| ≤ depth)
    (hupper : ∀ x ∈ closedBall (f.projectedBoundary normal y y) s, |upper x-start| ≤ depth)
    {p : N × ℝ} (hp : p ∈ (g.sourceGraphGate hc hR s lower upper micro).support) :
    |p.2-start| ≤ depth+2*micro := by
  obtain ⟨z,hz,rfl⟩ := hp
  exact TameGrowth.physicalGraphGate_support_height _
    (g.offsetCoordinateHomeomorph_symm_lipschitz hc hR) hmicro hlower hupper hz

/-- Keeping the lower edge of the support strip strictly above a core
height makes that entire core disjoint from the gate. -/
theorem sourceGraphGate_disjoint_core (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {s micro depth start core : ℝ} (hmicro : 0 ≤ micro)
    {lower upper : normalHyperplane (normal.map y) → ℝ}
    (hlower : ∀ x ∈ closedBall (f.projectedBoundary normal y y) s, |lower x-start| ≤ depth)
    (hupper : ∀ x ∈ closedBall (f.projectedBoundary normal y y) s, |upper x-start| ≤ depth)
    (hcore : core < start-depth-2*micro) :
    Disjoint {p : N × ℝ | p.2 ≤ core} (g.sourceGraphGate hc hR s lower upper micro).support := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  have h := (abs_le.mp (g.sourceGraphGate_support_height hc hR hmicro hlower hupper hq)).1
  change p.2 ≤ core at hp
  linarith

end ImmersedRegion.LocalBoundaryGraph
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameGrowth.physicalGraphGate_support_height,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceGraphGate_disjoint_core] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
