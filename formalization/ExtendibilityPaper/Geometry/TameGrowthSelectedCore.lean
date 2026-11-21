import ExtendibilityPaper.Geometry.TameGrowthSelectedCircuit
import ExtendibilityPaper.Geometry.WorkingCollarSelectedCut

/-! # The retained selected macro circuit protects the selected deep core

These are properties of supplied gates and circuits. Filtering and completion
transfer retain the same gate choices; no new macro circuit is selected.
-/
noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.WorkingCollar
open TameGrowth
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- A retained gate avoids the entire fixed collar band, including the
original fixed collar, because its source labels avoid the fixed cylinder. -/
theorem transferGate_disjoint_fixedBand (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0≤b) (hbR : b<R) (K : Set N) {g : Gate (N×ℝ)}
    (hkeep : Disjoint g.support (fixedCylinder K)) :
    Disjoint (fixedBand u a b K) (transferGate u a b g).support := by
  apply Set.disjoint_left.mpr
  rintro z ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  have heq := outwardPlacement_injective u a b hb hbR he
  subst q
  exact Set.disjoint_left.mp hkeep hq hp

/-- Raw deep-core avoidance plus retained-component avoidance implies
avoidance of the literal selected completion cut. -/
theorem transferGate_disjoint_selectedCut (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0≤b) (hbR : b<R) (K : Set N) {t : ℝ} {g : Gate (N×ℝ)}
    (hcore : Disjoint {z : N×ℝ | z.2≤t} g.support)
    (hkeep : Disjoint g.support (fixedCylinder K)) :
    Disjoint (selectedCut u a b K t) (transferGate u a b g).support := by
  rw [selectedCut_eq_placed u a b hb hbR]
  apply Set.disjoint_left.mpr
  rintro z (hz | ⟨p,hp,rfl⟩) ⟨q,hq,he⟩
  · exact hz ⟨q,he⟩
  · have heq := outwardPlacement_injective u a b hb hbR he
    subst q
    rcases hp with ⟨ht,_⟩ | ⟨_,hK⟩
    · exact Set.disjoint_left.mp hcore ht hq
    · exact Set.disjoint_left.mp hkeep hq hK

/-- Every gate of this same transferred circuit protects the selected cut. -/
theorem transferCircuit_disjoint_selectedCut (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0≤b) (hbR : b<R) (K : Set N) (C : Circuit (N×ℝ)) {t : ℝ}
    (hcore : ∀ L∈C, ∀j, Disjoint {z : N×ℝ | z.2≤t} (L.gate j).support)
    (hkeep : ∀ L∈C, ∀j, Disjoint (L.gate j).support (fixedCylinder K)) :
    ∀ L∈transferCircuit u a b hb hbR C, ∀j,
      Disjoint (selectedCut u a b K t) (L.gate j).support := by
  intro L hL j
  obtain ⟨L₀,hL₀,rfl⟩ := transferCircuit_gate_provenance u a b hb hbR C hL
  exact transferGate_disjoint_selectedCut u a b hb hbR K (hcore L₀ hL₀ j) (hkeep L₀ hL₀ j)

/-- Filtering any supplied raw circuit derives fixed-component avoidance;
its original deep-core bound then protects the selected deep core. -/
theorem transferCircuit_outside_disjoint_selectedCut (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0≤b) (hbR : b<R) (K : Set N) (C : Circuit (N×ℝ)) {t : ℝ}
    (hcore : ∀ L∈C, ∀j, Disjoint {z : N×ℝ | z.2≤t} (L.gate j).support) :
    ∀ L∈transferCircuit u a b hb hbR (C.outside (fixedCylinder K)), ∀j,
      Disjoint (selectedCut u a b K t) (L.gate j).support := by
  apply transferCircuit_disjoint_selectedCut u a b hb hbR K
  · intro L hL j
    obtain ⟨L₀,hL₀,rfl⟩ := C.outside_layer_provenance (fixedCylinder K) hL
    obtain ⟨j₀,hgate,_⟩ := L₀.outside_gate_provenance (fixedCylinder K) j
    rw [hgate]
    exact hcore L₀ hL₀ j₀
  · intro L hL j
    obtain ⟨L₀,hL₀,rfl⟩ := C.outside_layer_provenance (fixedCylinder K) hL
    obtain ⟨j₀,hgate,hkeep⟩ := L₀.outside_gate_provenance (fixedCylinder K) j
    rwa [hgate]

/-- The same filtered macro gates protect every selected cut at depth at
least `3r`, including all of its fixed visible collar. -/
theorem transferCircuit_outside_protected_selectedCut
    (u : f.InnerNormalCollar normal R) (a b : ℝ) (hb : 0≤b) (hbR : b<R)
    (K : Set N) (C : Circuit (N×ℝ)) {r t : ℝ} (ht : t≤-3*r)
    (hcore : ∀ L∈C, ∀j, Disjoint {z : N×ℝ | z.2≤-3*r} (L.gate j).support) :
    ∀ L∈transferCircuit u a b hb hbR (C.outside (fixedCylinder K)), ∀j,
      Disjoint (selectedCut u a b K t) (L.gate j).support := by
  intro L hL j
  exact (transferCircuit_outside_disjoint_selectedCut u a b hb hbR K C hcore L hL j).mono_left
    (selectedCut_mono u a b K ht)

end ExtendibilityPaper.Geometry.WorkingCollar

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferGate_disjoint_fixedBand,
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferGate_disjoint_selectedCut,
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_disjoint_selectedCut,
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_outside_disjoint_selectedCut,
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_outside_protected_selectedCut] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
