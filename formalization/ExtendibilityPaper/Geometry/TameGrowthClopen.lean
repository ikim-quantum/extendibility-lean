import ExtendibilityPaper.Geometry.TameGrowthMacroCircuit
import Mathlib.Topology.Connected.Clopen

/-!
# Actual source gates stay within whole boundary components

A finite intrinsic boundary distance gives a continuous source path, hence
cannot cross a clopen subset. The source gates already have finite intrinsic
support bounds, so each entire gate belongs to its center's component.
These statements preserve the original gates; none is clipped or replaced.
-/

noncomputable section
open Set
open scoped Manifold ContDiff ENNReal Bundle

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]

/-- A finite intrinsic distance cannot join opposite sides of a clopen
boundary subset. Ambient self-intersections do not affect this statement. -/
theorem mem_clopen_iff_of_boundaryEDist_lt_top (f : ImmersedRegion d M N)
    {K : Set N} (hK : IsClopen K) {x y : N} (hxy : f.boundaryEDist x y < ⊤) :
    x ∈ K ↔ y ∈ K := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (d - 1)) : N → Type) :=
    f.boundaryRiemannianBundle
  have hdist : Manifold.riemannianEDist (𝓡 (d - 1)) x y < ⊤ := hxy
  obtain ⟨γ,h0,h1,hγ,_⟩ := Manifold.exists_lt_of_riemannianEDist_lt hdist
  have hconn : IsPreconnected (γ '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image γ hγ.continuousOn
  have hx : x ∈ γ '' Icc (0 : ℝ) 1 := ⟨0,⟨le_rfl,zero_le_one⟩,h0⟩
  have hy : y ∈ γ '' Icc (0 : ℝ) 1 := ⟨1,⟨zero_le_one,le_rfl⟩,h1⟩
  exact ⟨fun hxK => hconn.subset_isClopen hK ⟨x,hx,hxK⟩ hy,
    fun hyK => hconn.subset_isClopen hK ⟨y,hy,hyK⟩ hx⟩

/-- Different clopen components are at infinite intrinsic distance. -/
theorem boundaryEDist_eq_top_of_mem_clopen (f : ImmersedRegion d M N)
    {K : Set N} (hK : IsClopen K) {x y : N} (hx : x ∈ K) (hy : y ∉ K) :
    f.boundaryEDist x y = ⊤ := by
  by_contra h
  exact hy ((f.mem_clopen_iff_of_boundaryEDist_lt_top hK (lt_top_iff_ne_top.mpr h)).mp hx)

/-- The same conclusion applies to any source support with an established
finite intrinsic bound. This is the interface for retained circuit gates. -/
theorem support_mem_clopen_iff (f : ImmersedRegion d M N) {K : Set N}
    (hK : IsClopen K) {y : N} {S : Set (N × ℝ)}
    (hfinite : ∀ z ∈ S, f.boundaryEDist y z.1 < ⊤) {z : N × ℝ} (hz : z ∈ S) :
    z.1 ∈ K ↔ y ∈ K :=
  (f.mem_clopen_iff_of_boundaryEDist_lt_top hK (hfinite z hz)).symm

theorem support_subset_clopen (f : ImmersedRegion d M N) {K : Set N}
    (hK : IsClopen K) {y : N} {S : Set (N × ℝ)}
    (hfinite : ∀ z ∈ S, f.boundaryEDist y z.1 < ⊤) (hy : y ∈ K) :
    S ⊆ Prod.fst ⁻¹' K :=
  fun _ hz => (f.support_mem_clopen_iff hK hfinite hz).mpr hy

theorem support_disjoint_clopen (f : ImmersedRegion d M N) {K : Set N}
    (hK : IsClopen K) {y : N} {S : Set (N × ℝ)}
    (hfinite : ∀ z ∈ S, f.boundaryEDist y z.1 < ⊤) (hy : y ∉ K) :
    Disjoint S (Prod.fst ⁻¹' K) := by
  apply Set.disjoint_left.mpr
  intro z hz hzK
  exact hy ((f.support_mem_clopen_iff hK hfinite hz).mp hzK)

/-- Either retain the entire gate or discard the entire gate when selecting
whole boundary components. No new support or recipe is introduced. -/
theorem support_clopen_dichotomy (f : ImmersedRegion d M N) {K : Set N}
    (hK : IsClopen K) {y : N} {S : Set (N × ℝ)}
    (hfinite : ∀ z ∈ S, f.boundaryEDist y z.1 < ⊤) :
    S ⊆ Prod.fst ⁻¹' K ∨ Disjoint S (Prod.fst ⁻¹' K) := by
  by_cases hy : y ∈ K
  · exact Or.inl (f.support_subset_clopen hK hfinite hy)
  · exact Or.inr (f.support_disjoint_clopen hK hfinite hy)

/-- Existing finite-radius support certificates immediately supply the
clopen confinement needed by a genuine layer filter. -/
theorem support_clopen_dichotomy_of_bound (f : ImmersedRegion d M N)
    {K : Set N} (hK : IsClopen K) {y : N} {S : Set (N × ℝ)} {radius : ℝ}
    (hbound : S ⊆ {x | f.boundaryEDist y x < ENNReal.ofReal radius} ×ˢ Set.univ) :
    S ⊆ Prod.fst ⁻¹' K ∨ Disjoint S (Prod.fst ⁻¹' K) :=
  f.support_clopen_dichotomy hK (fun _ hz => ((hbound hz).1).trans ENNReal.ofReal_lt_top)

variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R : ℝ}

/-- Every point of an actual graph-gate support has the same component
membership as the chosen source-chart center. -/
theorem LocalBoundaryGraph.sourceGraphGate_support_clopen_iff
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {a micro depth : ℝ} (ha : 0 < a) (hmicro : 0 ≤ micro) (hmicroa : micro < a)
    (hsmall : 2*a + 2*micro < R/8)
    {lower upper : normalHyperplane (normal.map y) → ℝ}
    (hlower : ∀ x ∈ Metric.closedBall (f.projectedBoundary normal y y) (2*a), |lower x| ≤ depth)
    (hupper : ∀ x ∈ Metric.closedBall (f.projectedBoundary normal y y) (2*a), |upper x| ≤ depth)
    {K : Set N} (hK : IsClopen K) {z : N × ℝ}
    (hz : z ∈ (g.sourceGraphGate hc hR (2*a) lower upper micro).support) :
    z.1 ∈ K ↔ y ∈ K := by
  have hbound := g.sourceGraphGate_support_subset_eight hc hR ha hmicro hmicroa hsmall hlower hupper
  exact f.support_mem_clopen_iff hK
    (fun _ hp => ((hbound hp).1).trans ENNReal.ofReal_lt_top) hz

open TameGrowth
variable {I : Type*} [Fintype I] {m : ℕ}

/-- Actual shifted gates used in every macro pass remain in the clopen
component of their retained center. The signed starting height is arbitrary. -/
theorem shiftedCoordinateSourceGate_support_clopen_iff
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) {a growth micro start : ℝ}
    (ha : 0 < a) (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro) (hmicroa : micro < a)
    (hsmall : 2*a + 2*micro < R/8)
    (htotal : ∀ x, a ≤ weightTotal (coordinateTentFamily center graph (2*a)) x)
    {K : Set N} (hK : IsClopen K) (i : I) {z : N × ℝ}
    (hz : z ∈ (shiftedCoordinateSourceGate hc hR center graph color a growth micro start i).support) :
    z.1 ∈ K ↔ center i ∈ K := by
  let q := coordinateTentFamily center graph (2*a)
  have hq : ∀ i x, 0 ≤ q i x := coordinateFamily_nonneg center graph (by linarith)
  have hheights (v : normalHyperplane (normal.map (center i))) :=
    normalized_surfaces_abs_le q hq color (color i).isLt.le hgrowth hmicro
      ((graph i).map v) (ha.trans_le (htotal _))
  apply (graph i).sourceGraphGate_support_clopen_iff hc hR ha hmicro hmicroa hsmall
    (depth := |start| + (growth + 4*m*micro + 2*micro)) _ _ hK hz
  · intro v _
    exact (abs_add_le _ _).trans (add_le_add le_rfl (hheights v).1)
  · intro v _
    exact (abs_add_le _ _).trans (add_le_add le_rfl (hheights v).2)

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.mem_clopen_iff_of_boundaryEDist_lt_top,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.boundaryEDist_eq_top_of_mem_clopen,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.support_clopen_dichotomy,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.support_clopen_dichotomy_of_bound,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceGraphGate_support_clopen_iff,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.shiftedCoordinateSourceGate_support_clopen_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
