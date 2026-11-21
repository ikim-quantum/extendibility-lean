import ExtendibilityPaper.Quantum.TameMacroTransfer
import ExtendibilityPaper.Quantum.TameSelectedMacroRecovery
import ExtendibilityPaper.Geometry.TameGrowthSelectedCircuit
import ExtendibilityPaper.Geometry.WorkingCollarSelectedCut
import ExtendibilityPaper.Geometry.TameGrowthCausalEnclosure

/-!
# Source coordinates of selected macro causal inputs

The actual backwards cone stays on moving components when its query and
every raw support do. On that cone the selected input cut is the ordinary
height cut. An actual gate intersection and the query's intrinsic bounds
also determine that its localization center is a moving boundary point.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff ENNReal

namespace ExtendibilityPaper.Geometry.Circuit

/-- A circuit whose gates avoid a set cannot propagate a disjoint query
into that set. This concerns the complete backwards cone. -/
theorem cone_disjoint_of_support_disjoint {X : Type*} (C : Circuit X)
    {A F : Set X} (hA : Disjoint A F)
    (hC : ∀ L ∈ C, ∀ j, Disjoint (L.gate j).support F) :
    Disjoint (C.cone A) F := by
  have hcone : C.cone A ⊆ Fᶜ := C.cone_subset_of_support_subset
    (fun _ hx => Set.disjoint_left.mp hA hx)
    (fun L hL j _ hx => Set.disjoint_left.mp (hC L hL j) hx)
  exact Set.disjoint_left.mpr (fun _ hx hf => hcone hx hf)

end ExtendibilityPaper.Geometry.Circuit

namespace ExtendibilityPaper.Geometry.WorkingCollar
open TameGrowth
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- Placement preserves the distinction between fixed and moving source
labels throughout the complete transferred cone. -/
theorem transferCircuit_cone_disjoint_fixedBand
    (u : f.InnerNormalCollar normal R) (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R)
    (C : Circuit (N × ℝ)) (K : Set N)
    (hC : ∀ L ∈ C, ∀ j, Disjoint (L.gate j).support (fixedCylinder K))
    {Q : Set (Completion f.boundary a)} {A : Set (N × ℝ)}
    (hA : Disjoint A (fixedCylinder K))
    (hQ : Q ⊆ outwardPlacement u a b '' (bandProjection a b ⁻¹' A)) :
    Disjoint ((transferCircuit u a b hb hbR C).cone Q) (fixedBand u a b K) := by
  apply Set.disjoint_left.mpr
  intro z hz hfixed
  obtain ⟨p,hp,rfl⟩ := transferCircuit_cone_subset_placed u a b hb hbR C hQ hz
  exact Set.disjoint_left.mp (C.cone_disjoint_of_support_disjoint hA hC) hp
    ((outwardPlacement_mem_fixedBand_iff u a b hb hbR K p).mp hfixed)

/-- Along a moving causal cone, the selected cut imposes exactly the
ordinary signed-height bound. -/
theorem transferCircuit_cone_mem_selectedCut_iff
    (u : f.InnerNormalCollar normal R) (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R)
    (C : Circuit (N × ℝ)) (K : Set N)
    (hC : ∀ L ∈ C, ∀ j, Disjoint (L.gate j).support (fixedCylinder K))
    {Q : Set (Completion f.boundary a)} {A : Set (N × ℝ)}
    (hA : Disjoint A (fixedCylinder K))
    (hQ : Q ⊆ outwardPlacement u a b '' (bandProjection a b ⁻¹' A))
    {z : Completion f.boundary a} (hz : z ∈ (transferCircuit u a b hb hbR C).cone Q)
    (t : ℝ) : z ∈ selectedCut u a b K t ↔ z ∈ cutRegion u a b t := by
  have hn := Set.disjoint_left.mp
    (transferCircuit_cone_disjoint_fixedBand u a b hb hbR C K hC hA hQ) hz
  constructor
  · rintro (⟨hcut,_⟩ | ⟨_,hfixed⟩)
    · exact hcut
    · exact (hn hfixed).elim
  · intro hcut
    exact Or.inl ⟨hcut,hn⟩

end ExtendibilityPaper.Geometry.WorkingCollar

namespace ExtendibilityPaper.TameSelectedMacroTransfer
open Geometry Geometry.TameGrowth Geometry.TameParameterSpace Geometry.WorkingCollar
open TameMacroCircuit TameRoundBranch
universe v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- Selected and ordinary cuts agree on the actual moving cone, in the
point's fixed boundary coordinates. -/
theorem transfer_cone_mem_cut_iff (p : Point b R) (r : ℝ)
    (hw : 0 ≤ 8*r) (hwR : 8*r < R) (C : Circuit (N × ℝ)) (K : Set N)
    (hC : ∀ L ∈ C, ∀ j, Disjoint (L.gate j).support (fixedCylinder K))
    {Q : Set (Completion b (8*r))} {A : Set (N × ℝ)}
    (hA : Disjoint A (fixedCylinder K))
    (hQ : Q ⊆ placedSourceSet p (8*r) (8*r) A)
    {z : Completion b (8*r)} (hz : z ∈ (transfer p r hw hwR C).cone Q) (t : ℝ) :
    z ∈ TameSelectedMacroRecovery.cut p (8*r) K t ↔
      z ∈ TameMacroRecovery.cut p (8*r) t := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  exact transferCircuit_cone_mem_selectedCut_iff hu.some (8*r) (8*r)
    hw hwR C K hC hA hQ hz t

/-- The selected input slice of the moving cone retains its exact raw
source cone and ordinary height bound. -/
theorem transfer_cone_inter_cut_subset_placed (p : Point b R) (r : ℝ)
    (hw : 0 ≤ 8*r) (hwR : 8*r < R) (C : Circuit (N × ℝ)) (K : Set N)
    (hC : ∀ L ∈ C, ∀ j, Disjoint (L.gate j).support (fixedCylinder K))
    {Q : Set (Completion b (8*r))} {A : Set (N × ℝ)}
    (hA : Disjoint A (fixedCylinder K))
    (hQ : Q ⊆ placedSourceSet p (8*r) (8*r) A) (t : ℝ) :
    (transfer p r hw hwR C).cone Q ∩ TameSelectedMacroRecovery.cut p (8*r) K t ⊆
      placedSourceSet p (8*r) (8*r) (C.cone A ∩ {z : N × ℝ | z.2 ≤ t}) := by
  rintro z ⟨hz,hcut⟩
  exact TameMacroCircuit.transfer_cone_inter_cut_subset_placed p r hw hwR C t hQ
    ⟨hz,(transfer_cone_mem_cut_iff p r hw hwR C K hC hA hQ hz t).mp hcut⟩

/-- An actual selected causal input has an original moving source
representative with the required height, physical value and exact placement. -/
theorem exists_source_of_mem_transfer_cone_cut (p : Point b R) (r : ℝ)
    (hw : 0 ≤ 8*r) (hwR : 8*r < R) (C : Circuit (N × ℝ)) (K : Set N)
    (hC : ∀ L ∈ C, ∀ j, Disjoint (L.gate j).support (fixedCylinder K))
    {t : ℝ} {Q : Set (Completion b (8*r))} {A : Set (N × ℝ)}
    (hA : Disjoint A (fixedCylinder K))
    (hQ : Q ⊆ placedSourceSet p (8*r) (8*r) A) {z : Completion b (8*r)}
    (hz : z ∈ (transfer p r hw hwR C).cone Q)
    (hcut : z ∈ TameSelectedMacroRecovery.cut p (8*r) K t) :
    ∃ x ∈ C.cone A, x ∈ sourceBand (8*r) (8*r) ∧ x.2 ≤ t ∧
      p.completedMap (8*r) z = p.f.sourceOffsetMap p.normal x ∧
      z ∈ placedSourceSet p (8*r) (8*r) ({x} : Set (N × ℝ)) :=
  TameMacroCircuit.exists_source_of_mem_transfer_cone_cut p r hw hwR C hQ hz
    ((transfer_cone_mem_cut_iff p r hw hwR C K hC hA hQ hz t).mp hcut)

section Clopen
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]

/-- A genuine moving-gate hit forces the intrinsic localization center to
be on the moving side of the clopen boundary partition. -/
theorem center_not_mem_fixed_of_gate_hit (p : Point b R) {K : Set N} (hK : IsClopen K)
    (C : Circuit (N × ℝ))
    (hC : ∀ L ∈ C, ∀ j, Disjoint (L.gate j).support (fixedCylinder K))
    (y : N) (A : Set (N × ℝ))
    (hfinite : ∀ z ∈ A, p.f.boundaryEDist y z.1 < ⊤)
    (hactive : ∃ L ∈ C, ∃ j, ((L.gate j).support ∩ A).Nonempty) : y ∉ K := by
  obtain ⟨L,hL,j,z,hzg,hzA⟩ := hactive
  intro hy
  exact Set.disjoint_left.mp (hC L hL j) hzg
    ((p.f.mem_clopen_iff_of_boundaryEDist_lt_top hK (hfinite z hzA)).mp hy)

/-- Every source point intrinsically joined to a moving center is moving. -/
theorem query_disjoint_fixedCylinder_of_center (p : Point b R)
    {K : Set N} (hK : IsClopen K) (y : N) (hy : y ∉ K) (A : Set (N × ℝ))
    (hfinite : ∀ z ∈ A, p.f.boundaryEDist y z.1 < ⊤) :
    Disjoint A (fixedCylinder K) := by
  apply Set.disjoint_left.mpr
  intro z hz hzK
  exact hy ((p.f.mem_clopen_iff_of_boundaryEDist_lt_top hK (hfinite z hz)).mpr hzK)

/-- Thus an active localized query, not only the gate it meets, lies on
moving components. -/
theorem query_disjoint_fixedCylinder_of_active (p : Point b R) {K : Set N} (hK : IsClopen K)
    (C : Circuit (N × ℝ))
    (hC : ∀ L ∈ C, ∀ j, Disjoint (L.gate j).support (fixedCylinder K))
    (y : N) (A : Set (N × ℝ))
    (hfinite : ∀ z ∈ A, p.f.boundaryEDist y z.1 < ⊤)
    (hactive : ∃ L ∈ C, ∃ j, ((L.gate j).support ∩ A).Nonempty) :
    Disjoint A (fixedCylinder K) :=
  query_disjoint_fixedCylinder_of_center p hK y
    (center_not_mem_fixed_of_gate_hit p hK C hC y A hfinite hactive) A hfinite

end Clopen

end ExtendibilityPaper.TameSelectedMacroTransfer

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.Circuit.cone_disjoint_of_support_disjoint,
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_cone_disjoint_fixedBand,
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_cone_mem_selectedCut_iff,
      ``ExtendibilityPaper.TameSelectedMacroTransfer.transfer_cone_mem_cut_iff,
      ``ExtendibilityPaper.TameSelectedMacroTransfer.transfer_cone_inter_cut_subset_placed,
      ``ExtendibilityPaper.TameSelectedMacroTransfer.exists_source_of_mem_transfer_cone_cut,
      ``ExtendibilityPaper.TameSelectedMacroTransfer.center_not_mem_fixed_of_gate_hit,
      ``ExtendibilityPaper.TameSelectedMacroTransfer.query_disjoint_fixedCylinder_of_center,
      ``ExtendibilityPaper.TameSelectedMacroTransfer.query_disjoint_fixedCylinder_of_active] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
