import ExtendibilityPaper.Geometry.TameGrowthMacroGeometry

/-!
# Prefix of a colored growth pass

Manuscript reference: proof of Theorem `thm:geom_circuit_local` (the sums
`w_k = sum_{j<=k} ...` of Eq. `eq:wk_local`), built on the layer assembly of
Theorem `thm:geom_circuit` and Lemmas `lem:gcirc1`, `lem:gcirc2`.

Executing only the first `k` color layers of a colored pass is itself a
genuine chronological circuit. Its output region is the subgraph of the
`k`-th intermediate height, which is the partial normalized color sum times
the amplitude, minus the cumulative erosion. This is the mechanism for the
truncated (local) construction: giving the gate centers outside the
truncation the late colors, and stopping before those colors, keeps the
normalization over the *whole* net while growing only over the retained one.
-/

noncomputable section

open Set Finset
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace ExtendibilityPaper.Geometry

variable {X I : Type*} [Fintype I] {n : ℕ}

namespace GateFamily

variable (gate : I → Gate X) (color : I → Fin n)
variable (hdisjoint : ∀ i j, i ≠ j → color i = color j →
  Disjoint (gate i).support (gate j).support)

/-- The first `k` color layers of the colored circuit. -/
def coloredPrefix {k : ℕ} (hk : k ≤ n) : Circuit X :=
  List.ofFn (fun j : Fin k => colorLayer gate color hdisjoint (Fin.castLE hk j))

@[simp] theorem coloredPrefix_length {k : ℕ} (hk : k ≤ n) :
    (coloredPrefix gate color hdisjoint hk).length = k := by
  simp [coloredPrefix]

/-- Prescribed region steps for the first `k` colors compose to a prefix run. -/
theorem coloredPrefix_transforms {k : ℕ} (hk : k ≤ n) (Y : ℕ → Set X)
    (hstep : ∀ j : Fin n, j.val < k →
      (colorLayer gate color hdisjoint j).Transforms (Y j.val) (Y (j.val + 1))) :
    (coloredPrefix gate color hdisjoint hk).Transforms (Y 0) (Y k) := by
  apply Circuit.transforms_ofFn k _ Y
  intro j
  exact hstep (Fin.castLE hk j) j.isLt

/-- Any property of the gates whose color is among the first `k` holds for
every gate of the prefix circuit. -/
theorem coloredPrefix_gate_property {k : ℕ} (hk : k ≤ n) {P : Gate X → Prop}
    (hP : ∀ i, (color i).val < k → P (gate i)) {L : Layer X}
    (hL : L ∈ coloredPrefix gate color hdisjoint hk) (j : Fin L.count) : P (L.gate j) := by
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hL
  obtain ⟨i, hi, hgate⟩ := colorLayer_gate_eq gate color hdisjoint (Fin.castLE hk t) j
  rw [hgate]
  apply hP i
  rw [hi]
  exact t.isLt

end GateFamily
end ExtendibilityPaper.Geometry

namespace ExtendibilityPaper.Geometry.ImmersedRegion

open TameGrowth

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
variable {I : Type*} [Fintype I] {m : ℕ}

/-- The first `k` color layers of a signed-height pass, with their exact
intermediate output region and gate provenance (each gate is an actual
shifted coordinate gate of a disk whose color is below `k`). -/
theorem exists_shifted_source_coordinate_prefix_circuit
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) {a growth micro start : ℝ}
    (ha : 0 < a) (hgrowth : 0 ≤ growth) (hmicro : 0 < micro)
    (hsmall : 2*a < R/8) (hmicroa : micro < a)
    (hsize : 2*a + 2*micro ≤ R/32)
    (hslope : (growth + 4*m*micro) * (8*(m:ℝ)/a) ≤ 1/48)
    (hdepth : |start| + growth + 4*m*micro + 4*micro ≤ R/32) (haR : 8*a ≤ R)
    (htotal : ∀ x, a ≤ weightTotal (coordinateTentFamily center graph (2*a)) x)
    (hoverlap : ∀ x, (activeWeights (coordinateTentFamily center graph (2*a)) x).card ≤ m)
    (hsep : ∀ i j, i ≠ j → color i = color j →
      16*a ≤ @dist N (f.boundaryMetric R hR).toDist (center i) (center j))
    {k : ℕ} (hk : k ≤ m) :
    ∃ C : Circuit (N × ℝ), C.length = k ∧
      C.Transforms {p | p.2 ≤ start}
        (subgraph (fun x ↦ start + height m growth micro
          (normalizedLayerWeight (coordinateTentFamily center graph (2*a)) color) k x)) ∧
      ∀ L ∈ C, ∀ j : Fin L.count, ∃ i, (color i).val < k ∧
        L.gate j = shiftedCoordinateSourceGate hc hR center graph color a growth micro start i ∧
        Set.InjOn (f.sourceOffsetMap normal) (L.gate j).support ∧
        (L.gate j).support ⊆ {x | f.boundaryEDist (center i) x < ENNReal.ofReal (8*a)} ×ˢ Set.univ := by
  let q := coordinateTentFamily center graph (2*a)
  let Y := fun k ↦ subgraph (fun x ↦ start + height m growth micro (normalizedLayerWeight q color) k x)
  let gate := shiftedCoordinateSourceGate hc hR center graph color a growth micro start
  have hprops := shiftedCoordinateSourceGate_properties hc hR center graph color ha hgrowth hmicro hsmall hmicroa
    hsize hslope hdepth htotal hoverlap
  have hdisjoint : ∀ i j, i ≠ j → color i = color j → Disjoint (gate i).support (gate j).support := by
    intro i j hij hcolor
    exact source_supports_disjoint_of_separated hR ha haR
      (hprops i).2.2.1 (hprops j).2.2.1 (hsep i j hij hcolor)
  have hrun : (GateFamily.coloredPrefix gate color hdisjoint hk).Transforms (Y 0) (Y k) := by
    apply GateFamily.coloredPrefix_transforms gate color hdisjoint hk Y
    intro j _
    apply GateFamily.colorLayer_transforms gate color hdisjoint j
    · intro i hi
      subst hi
      exact (hprops i).1
    · intro i hi
      subst hi
      exact (hprops i).2.1
    · exact shifted_source_growth_difference_subset_ownColor_supports center graph hc hR
        (by positivity) hsmall color start hgrowth hmicro.le j
  have hzero : Y 0 = {p : N × ℝ | p.2 ≤ start} := by
    ext p
    simp [Y, subgraph]
  refine ⟨GateFamily.coloredPrefix gate color hdisjoint hk,
    GateFamily.coloredPrefix_length gate color hdisjoint hk, ?_, ?_⟩
  · rwa [hzero] at hrun
  · intro L hL j
    apply GateFamily.coloredPrefix_gate_property gate color hdisjoint hk
      (P := fun G : Gate (N × ℝ) ↦ ∃ i, (color i).val < k ∧ G = gate i ∧
        Set.InjOn (f.sourceOffsetMap normal) G.support ∧
        G.support ⊆ {x | f.boundaryEDist (center i) x < ENNReal.ofReal (8*a)} ×ˢ Set.univ) _ hL j
    intro i hi
    exact ⟨i, hi, rfl, (hprops i).2.2.2, (hprops i).2.2.1⟩

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.GateFamily.coloredPrefix_transforms,
      ``ExtendibilityPaper.Geometry.GateFamily.coloredPrefix_gate_property,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.exists_shifted_source_coordinate_prefix_circuit] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
