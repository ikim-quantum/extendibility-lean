import ExtendibilityPaper.Geometry.TameGrowthClopen
import ExtendibilityPaper.Geometry.TameGrowthMacroGeometry
import ExtendibilityPaper.Geometry.CircuitFilter

/-!
# The actual macro circuit on the moving boundary components

The fixed components retain their original height-zero sublevel. Every
surviving gate is literally an original standard gate, with its full
support and reference-ball realization. Filtering preserves parallel depth,
source diameter bounds, and the untouched deep core.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff ENNReal

namespace ExtendibilityPaper.Geometry
namespace Layer
variable {X : Type*}

/-- Filtering can only remove activations in one backwards layer. -/
theorem outside_backward_subset (L : Layer X) (F S : Set X) :
    (L.outside F).backward S ⊆ L.backward S := by
  rintro x (hx | ⟨i,hxi,y,hyi,hyS⟩)
  · exact Or.inl hx
  · obtain ⟨j,hgate,_⟩ := L.outside_gate_provenance F i
    exact Or.inr ⟨j,hgate ▸ hxi,y,hgate ▸ hyi,hyS⟩
end Layer

namespace Circuit
variable {X : Type*}

/-- The exact retained circuit has no larger backwards cone than the
original circuit, for every target source set. -/
theorem outside_cone_subset (C : Circuit X) (F S : Set X) :
    (C.outside F).cone S ⊆ C.cone S := by
  induction C with
  | nil => exact subset_rfl
  | cons L C ih =>
    exact (L.outside_backward_subset F (Circuit.cone (Circuit.outside C F) S)).trans
      (L.backward_mono ih)
end Circuit

namespace TameGrowth

variable {N : Type*}

/-- All signed heights over the fixed boundary components. -/
def fixedCylinder (K : Set N) : Set (N × ℝ) := Prod.fst ⁻¹' K

/-- The moving components use height `t`; the fixed components keep their
entire original sublevel. -/
def selectedSublevel (K : Set N) (t : ℝ) : Set (N × ℝ) :=
  ({z | z.2 ≤ t} \ fixedCylinder K) ∪ ({z | z.2 ≤ 0} ∩ fixedCylinder K)

@[simp] theorem mem_selectedSublevel (K : Set N) (t : ℝ) (z : N × ℝ) :
    z ∈ selectedSublevel K t ↔ (z.2 ≤ t ∧ z.1 ∉ K) ∨ (z.2 ≤ 0 ∧ z.1 ∈ K) := Iff.rfl

@[simp] theorem selectedSublevel_zero (K : Set N) :
    selectedSublevel K 0 = {z : N × ℝ | z.2 ≤ 0} := by
  ext z
  simp only [mem_selectedSublevel,mem_ofPred_eq]
  tauto

end TameGrowth

namespace ImmersedRegion
open TameGrowth

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- A source support of diameter below the metric truncation radius stays
within one side of every clopen partition. This consumes the actual diameter
certificate already retained by the standard macro theorem. -/
theorem support_clopen_dichotomy_of_boundaryMetric_bound (f : ImmersedRegion d M N)
    (hR : 0 < R) {K : Set N} (hK : IsClopen K) {S : Set (N × ℝ)} {δ : ℝ}
    (hδ : δ < R)
    (hbound : letI : MetricSpace N := f.boundaryMetric R hR
      ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ δ) :
    S ⊆ fixedCylinder K ∨ Disjoint S (fixedCylinder K) := by
  let : MetricSpace N := f.boundaryMetric R hR
  by_cases hmeet : (S ∩ fixedCylinder K).Nonempty
  · obtain ⟨x,hx,hxK⟩ := hmeet
    left
    intro y hy
    have hdist : dist x.1 y.1 < R :=
      (le_max_left _ _).trans_lt ((hbound x hx y hy).trans_lt hδ)
    have hedist : f.boundaryEDist x.1 y.1 < ENNReal.ofReal R :=
      (f.boundaryMetric_dist_lt_iff R hR hR.le le_rfl _ _).mp hdist
    exact (f.mem_clopen_iff_of_boundaryEDist_lt_top hK
      (hedist.trans ENNReal.ofReal_lt_top)).mp hxK
  · right
    exact Set.disjoint_left.mpr (fun x hx hxK => hmeet ⟨x,hx,hxK⟩)

/-- Any existing bounded source circuit restricts to the moving components
without changing its surviving gates. The endpoints may be arbitrary
signed heights, including the reconstruction schedule. -/
theorem selectedCircuit_transforms_of_supportBound (f : ImmersedRegion d M N)
    (hR : 0 < R) (K : Set N) (hK : IsClopen K) (C : Circuit (N × ℝ))
    {δ s t : ℝ} (hδ : δ < R)
    (hbound : letI : MetricSpace N := f.boundaryMetric R hR
      ∀ L ∈ C, L.SupportBound δ)
    (hRun : C.Transforms {z | z.2 ≤ s} {z | z.2 ≤ t}) :
    (C.outside (fixedCylinder K)).Transforms (selectedSublevel K s) (selectedSublevel K t) := by
  apply Circuit.outside_transforms (fixedCylinder K)
    ({z : N × ℝ | z.2 ≤ 0} ∩ fixedCylinder K) inter_subset_right _ hRun
  intro L hL j
  exact f.support_clopen_dichotomy_of_boundaryMetric_bound hR hK hδ (hbound L hL j)

omit [TopologicalSpace N] [T3Space N] in
/-- Every retained layer and gate has an exact original index and is
completely disjoint from the fixed boundary cylinder. -/
theorem selectedCircuit_gate_provenance (C : Circuit (N × ℝ)) (K : Set N)
    {L : Layer (N × ℝ)} (hL : L ∈ C.outside (fixedCylinder K)) (j : Fin L.count) :
    ∃ L₀ ∈ C, ∃ j₀ : Fin L₀.count,
      L.gate j = L₀.gate j₀ ∧ Disjoint (L₀.gate j₀).support (fixedCylinder K) := by
  obtain ⟨L₀,hL₀,rfl⟩ := C.outside_layer_provenance (fixedCylinder K) hL
  obtain ⟨j₀,hgate,hdis⟩ := L₀.outside_gate_provenance (fixedCylinder K) j
  exact ⟨L₀,hL₀,j₀,hgate,hdis⟩

/-- The actual original standard macro circuit, filtered to moving whole
components. The raw circuit is retained explicitly; no gate or recipe is
replaced, and the dimension-only depth is exactly unchanged. -/
theorem CurvatureBound.exists_selected_standard_macro_circuit [CompactSpace N]
    (hc : f.CurvatureBound normal R) {r micro : ℝ}
    (hr : 0 < r) (hscale : 256*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r / (294912 * (packingBound d 32 : ℝ)^2))
    (K : Set N) (hK : IsClopen K) :
    let hR : 0 < R := by linarith
    ∃ C₀ : Circuit (N × ℝ),
      let C := C₀.outside (fixedCylinder K)
      C.length = 61440*(packingBound d 32)^2 ∧
      C.Transforms (selectedSublevel K (-2*r)) (selectedSublevel K (3*r)) ∧
      (∀ L ∈ C, ∀ j, f.StandardBallRealization normal micro r (L.gate j)) ∧
      (∀ L ∈ C, ∀ j, (L.gate j).support ⊆
        Set.univ ×ˢ Icc (-2*r-r/2) (3*r+r/2)) ∧
      (∀ L ∈ C, ∀ j, Disjoint {z : N × ℝ | z.2 ≤ -3*r} (L.gate j).support) ∧
      (∀ L ∈ C, ∀ j, Disjoint (L.gate j).support (fixedCylinder K)) ∧
      (letI : MetricSpace N := f.boundaryMetric R hR
        ∀ L ∈ C, L.SupportBound (16*macroNetScale r)) ∧
      C₀.length = 61440*(packingBound d 32)^2 ∧
      C₀.Transforms {z | z.2 ≤ -2*r} {z | z.2 ≤ 3*r} ∧
      (∀ L ∈ C₀, ∀ j, f.StandardBallRealization normal micro r (L.gate j)) ∧
      (∀ L ∈ C₀, ∀ j, (L.gate j).support ⊆
        Set.univ ×ˢ Icc (-2*r-r/2) (3*r+r/2)) ∧
      (∀ L ∈ C₀, ∀ j, Disjoint {z : N × ℝ | z.2 ≤ -3*r} (L.gate j).support) ∧
      (letI : MetricSpace N := f.boundaryMetric R hR
        ∀ L ∈ C₀, L.SupportBound (16*macroNetScale r)) := by
  dsimp only
  have hR : 0 < R := by linarith
  obtain ⟨C₀,hlen,hRun,hrecipe,hband,hcore,hbound⟩ :=
    hc.exists_standard_macro_circuit hr hscale hmicro hmicroMax
  have hδ : 16*macroNetScale r < R := by
    unfold macroNetScale
    linarith
  refine ⟨C₀,?_,f.selectedCircuit_transforms_of_supportBound hR K hK C₀ hδ hbound hRun,
    ?_,?_,?_,?_,?_,hlen,hRun,hrecipe,hband,hcore,hbound⟩
  · rw [Circuit.outside_length,hlen]
  · intro L hL j
    obtain ⟨L₀,hL₀,j₀,hgate,_⟩ := selectedCircuit_gate_provenance C₀ K hL j
    rw [hgate]
    exact hrecipe L₀ hL₀ j₀
  · intro L hL j
    obtain ⟨L₀,hL₀,j₀,hgate,_⟩ := selectedCircuit_gate_provenance C₀ K hL j
    rw [hgate]
    exact hband L₀ hL₀ j₀
  · intro L hL j
    obtain ⟨L₀,hL₀,j₀,hgate,_⟩ := selectedCircuit_gate_provenance C₀ K hL j
    rw [hgate]
    exact hcore L₀ hL₀ j₀
  · intro L hL j
    obtain ⟨L₀,hL₀,j₀,hgate,hdis⟩ := selectedCircuit_gate_provenance C₀ K hL j
    rwa [hgate]
  · let : MetricSpace N := f.boundaryMetric R hR
    intro L hL j
    obtain ⟨L₀,hL₀,j₀,hgate,_⟩ := selectedCircuit_gate_provenance C₀ K hL j
    rw [hgate]
    exact hbound L₀ hL₀ j₀

end ImmersedRegion
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.Layer.outside_backward_subset,
      ``ExtendibilityPaper.Geometry.Circuit.outside_cone_subset,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.support_clopen_dichotomy_of_boundaryMetric_bound,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.selectedCircuit_transforms_of_supportBound,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.selectedCircuit_gate_provenance,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_selected_standard_macro_circuit] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
