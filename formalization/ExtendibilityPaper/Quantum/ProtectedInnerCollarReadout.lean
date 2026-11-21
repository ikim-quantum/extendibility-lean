import ExtendibilityPaper.Geometry.ProtectedInnerCollar
import ExtendibilityPaper.Quantum.TameCoreReadout
import ExtendibilityPaper.Quantum.TameNearbyFixedReadout

/-!
# Joint readout of a protected collar in fixed source coordinates

The canonical coordinates retain the boundary source point, closed inward
depth, and physical spin label. They never identify overlapping physical
sheets. The boundary subset may be arbitrary: no closedness or compactness
assumption on that subset is needed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.ProtectedInnerCollarReadout

open Geometry Geometry.TameParameterSpace Geometry.ProtectedInnerCollar
open TameStateFamily TameCoreReadout ImmersedConstraints

universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- Corresponding closed collar parameters have equal physical positions. -/
def PhysicalAgreement (p q : Point b R) (K : Set N) (width : ℝ) : Prop :=
  ∀ z : Parameter K width, p.f.map (collarMap p K width z) =
    q.f.map (collarMap q K width z)

theorem PhysicalAgreement.refl (p : Point b R) (K : Set N) (width : ℝ) :
    PhysicalAgreement p p K width := fun _ => rfl

theorem PhysicalAgreement.symm {p q : Point b R} {K : Set N} {width : ℝ}
    (h : PhysicalAgreement p q K width) : PhysicalAgreement q p K width :=
  fun z => (h z).symm

theorem PhysicalAgreement.trans {p q t : Point b R} {K : Set N} {width : ℝ}
    (h : PhysicalAgreement p q K width) (h' : PhysicalAgreement q t K width) :
    PhysicalAgreement p t K width := fun z => (h z).trans (h' z)

/-- Stationarity on an open neighborhood of the selected boundary fixes
all physical collar parameters, including both depth endpoints. -/
theorem physicalAgreement_of_stationary (p q : Point b R) (K : Set N)
    {width : ℝ} (hwR : width < R) {U : Set M} (hU : IsOpen U)
    (hKU : b.inclusion '' K ⊆ U) (heq : EqOn p.f.map q.f.map U) :
    PhysicalAgreement p q K width :=
  collarMap_physical_eq p q K hwR hU hKU heq

theorem PhysicalAgreement.regionEquiv_physical {p q : Point b R} {K : Set N}
    {width : ℝ} (h : PhysicalAgreement p q K width) (hwR : width < R)
    (x : region p K width) :
    q.f.map (regionEquiv p q K hwR x).val = p.f.map x.val := by
  obtain ⟨z,rfl⟩ := (parameterEquiv p K hwR).surjective x
  rw [regionEquiv_parameter,parameterEquiv_apply,parameterEquiv_apply]
  exact (h z).symm

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable (H : AmbientSpinSystem.{0,u} (Ambient d))

/-- The selected finite occurrence factors; the source point remains part
of each index even when two physical positions coincide. -/
abbrev CollarOccurrence (p : Point b R) (K : Set N) (width : ℝ) :=
  (originalSource H p).regionSites (region p K width)

abbrev CollarBasis (p : Point b R) (K : Set N) (width : ℝ) :=
  (originalSource H p).RegionBasis (region p K width)

/-- Move an occurrence by the canonical boundary-point/depth coordinates,
retaining its physical spin label literally. -/
def occurrenceEquiv (p q : Point b R) (K : Set N) {width : ℝ} (hwR : width < R)
    (hphysical : PhysicalAgreement p q K width) :
    CollarOccurrence H p K width ≃ CollarOccurrence H q K width where
  toFun i :=
    let x : region p K width := ⟨i.val.val.2,(originalSource H p).mem_regionSites _ _ |>.mp i.property⟩
    ⟨⟨(i.val.val.1,(regionEquiv p q K hwR x).val),
      (hphysical.regionEquiv_physical hwR x).trans i.val.property⟩,
      (originalSource H q).mem_regionSites _ _ |>.mpr (regionEquiv p q K hwR x).property⟩
  invFun i :=
    let x : region q K width := ⟨i.val.val.2,(originalSource H q).mem_regionSites _ _ |>.mp i.property⟩
    ⟨⟨(i.val.val.1,((regionEquiv p q K hwR).symm x).val),by
      have h := hphysical.regionEquiv_physical hwR ((regionEquiv p q K hwR).symm x)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm.trans i.val.property⟩,
      (originalSource H p).mem_regionSites _ _ |>.mpr ((regionEquiv p q K hwR).symm x).property⟩
  left_inv i := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact congrArg Subtype.val ((regionEquiv p q K hwR).symm_apply_apply _)
  right_inv i := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact congrArg Subtype.val ((regionEquiv p q K hwR).apply_symm_apply _)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [T2Space M] in
@[simp] theorem occurrenceEquiv_label (p q : Point b R) (K : Set N) {width : ℝ}
    (hwR : width < R) (hphysical : PhysicalAgreement p q K width)
    (i : CollarOccurrence H p K width) :
    (occurrenceEquiv H p q K hwR hphysical i).val.val.1 = i.val.val.1 := rfl

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [T2Space M] in
@[simp] theorem occurrenceEquiv_symm_label (p q : Point b R) (K : Set N) {width : ℝ}
    (hwR : width < R) (hphysical : PhysicalAgreement p q K width)
    (i : CollarOccurrence H q K width) :
    ((occurrenceEquiv H p q K hwR hphysical).symm i).val.val.1 = i.val.val.1 := rfl

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [T2Space M] in
theorem occurrenceEquiv_source (p q : Point b R) (K : Set N) {width : ℝ}
    (hwR : width < R) (hphysical : PhysicalAgreement p q K width)
    (i : CollarOccurrence H p K width) :
    (occurrenceEquiv H p q K hwR hphysical i).val.val.2 =
      (regionEquiv p q K hwR
        ⟨i.val.val.2,(originalSource H p).mem_regionSites _ _ |>.mp i.property⟩).val := rfl

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [T2Space M] in
/-- Canonical occurrence coordinates compose without choosing a new map. -/
theorem occurrenceEquiv_trans (p q t : Point b R) (K : Set N) {width : ℝ}
    (hwR : width < R) (hpq : PhysicalAgreement p q K width)
    (hqt : PhysicalAgreement q t K width) :
    (occurrenceEquiv H p q K hwR hpq).trans (occurrenceEquiv H q t K hwR hqt) =
      occurrenceEquiv H p t K hwR (hpq.trans hqt) := by
  apply Equiv.ext
  intro i
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change (regionEquiv q t K hwR (regionEquiv p q K hwR _)).val =
      (regionEquiv p t K hwR _).val
    simp only [regionEquiv,Equiv.trans_apply,Equiv.symm_apply_apply]

/-- The tensor-coordinate bijection uses the unchanged dependent spin
bases, indexed by the canonical occurrence bijection. -/
def basisEquiv (p q : Point b R) (K : Set N) {width : ℝ} (hwR : width < R)
    (hphysical : PhysicalAgreement p q K width) :
    CollarBasis H p K width ≃ CollarBasis H q K width :=
  Equiv.piCongrLeft' (fun i : CollarOccurrence H p K width => H.siteBasis i.val.val.1)
    (occurrenceEquiv H p q K hwR hphysical)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [T2Space M] in
theorem basisEquiv_apply_occurrenceEquiv (p q : Point b R) (K : Set N) {width : ℝ}
    (hwR : width < R) (hphysical : PhysicalAgreement p q K width)
    (ψ : CollarBasis H p K width) (i : CollarOccurrence H p K width) :
    basisEquiv H p q K hwR hphysical ψ (occurrenceEquiv H p q K hwR hphysical i) = ψ i := by
  change ψ ((occurrenceEquiv H p q K hwR hphysical).symm
    (occurrenceEquiv H p q K hwR hphysical i)) = ψ i
  exact eq_of_heq (congr_arg_heq ψ ((occurrenceEquiv H p q K hwR hphysical).symm_apply_apply i))

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [T2Space M] in
theorem basisEquiv_symm_apply (p q : Point b R) (K : Set N) {width : ℝ}
    (hwR : width < R) (hphysical : PhysicalAgreement p q K width)
    (ψ : CollarBasis H q K width) (i : CollarOccurrence H p K width) :
    (basisEquiv H p q K hwR hphysical).symm ψ i =
      ψ (occurrenceEquiv H p q K hwR hphysical i) := by
  have h := congrFun ((basisEquiv H p q K hwR hphysical).apply_symm_apply ψ)
    (occurrenceEquiv H p q K hwR hphysical i)
  rw [basisEquiv_apply_occurrenceEquiv] at h
  exact h

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [T2Space M] in
theorem basisEquiv_trans (p q t : Point b R) (K : Set N) {width : ℝ}
    (hwR : width < R) (hpq : PhysicalAgreement p q K width)
    (hqt : PhysicalAgreement q t K width) :
    (basisEquiv H p q K hwR hpq).trans (basisEquiv H q t K hwR hqt) =
      basisEquiv H p t K hwR (hpq.trans hqt) := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro ψ
  funext i
  simp only [Equiv.symm_trans_apply,basisEquiv_symm_apply]
  have h := congrArg (fun e : CollarOccurrence H p K width ≃ CollarOccurrence H t K width => e i)
    (occurrenceEquiv_trans H p q t K hwR hpq hqt)
  exact eq_of_heq (congr_arg_heq ψ h)

def coordinates (p q : Point b R) (K : Set N) {width : ℝ} (hwR : width < R)
    (hphysical : PhysicalAgreement p q K width) :
    QChannel (CollarBasis H p K width) (CollarBasis H q K width) :=
  QChannel.reindex (basisEquiv H p q K hwR hphysical)

/-- Joint readout in the fixed base collar basis. Only the source
coordinates change; the selected physical spin label and its basis do not. -/
def readout (base p : Point b R) (K : Set N) {width : ℝ} (hwR : width < R)
    (hphysical : PhysicalAgreement p base K width) :
    QChannel (OriginalBasis (H := H) p) (CollarBasis H base K width) :=
  (coordinates H p base K hwR hphysical).comp (originalSubsetReadout p (region p K width))

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [T2Space M] in
theorem coordinates_comp (p q t : Point b R) (K : Set N) {width : ℝ}
    (hwR : width < R) (hpq : PhysicalAgreement p q K width)
    (hqt : PhysicalAgreement q t K width) (X : Operator (CollarBasis H p K width)) :
    (coordinates H q t K hwR hqt).toLinearMap
      ((coordinates H p q K hwR hpq).toLinearMap X) =
        (coordinates H p t K hwR (hpq.trans hqt)).toLinearMap X := by
  have he := basisEquiv_trans H p q t K hwR hpq hqt
  apply Matrix.ext
  intro x y
  change X (((basisEquiv H p q K hwR hpq).trans (basisEquiv H q t K hwR hqt)).symm x)
      (((basisEquiv H p q K hwR hpq).trans (basisEquiv H q t K hwR hqt)).symm y) = _
  rw [he]
  rfl

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [T2Space M] in
theorem coordinates_comp_ancilla (p q t : Point b R) (K : Set N) {width : ℝ}
    (hwR : width < R) (hpq : PhysicalAgreement p q K width)
    (hqt : PhysicalAgreement q t K width)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × CollarBasis H p K width)) :
    ((coordinates H q t K hwR hqt).ancilla A).toLinearMap
      (((coordinates H p q K hwR hpq).ancilla A).toLinearMap X) =
        ((coordinates H p t K hwR (hpq.trans hqt)).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (coordinates_comp H p q t K hwR hpq hqt
    (Matrix.bipartiteBlock X i j)) x) y

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [T2Space M] in
theorem coordinates_comp_ancilla_state (p q t : Point b R) (K : Set N) {width : ℝ}
    (hwR : width < R) (hpq : PhysicalAgreement p q K width)
    (hqt : PhysicalAgreement q t K width)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × CollarBasis H p K width)) :
    ((coordinates H q t K hwR hqt).ancilla A).mapState
      (((coordinates H p q K hwR hpq).ancilla A).mapState ρ) =
        ((coordinates H p t K hwR (hpq.trans hqt)).ancilla A).mapState ρ :=
  QState.ext (coordinates_comp_ancilla H p q t K hwR hpq hqt A ρ.val)

section NearbyEmbedding
variable {p q : Point b R} {a c width : ℝ}
variable {ha : 0 ≤ a} {haR : a < R} {hc : 0 ≤ c} {hcR : c < R}
variable (e : SourceEmbedding (workingSource H q c hc hcR) (workingSource H p a ha haR))
variable (K : Set N) (hwR : width < R)
variable (hparameter : ∀ z : Parameter K width,
  e.map (WorkingCollar.original b c (collarMap q K width z)) =
    WorkingCollar.original b a (collarMap p K width z))

include hparameter

/-- Parameterwise agreement gives equality of the actual embedded source
regions, without invoking physical injectivity. -/
theorem embedded_region_image :
    e.map '' (WorkingCollar.original b c '' region q K width) =
      WorkingCollar.original b a '' region p K width := by
  simp only [region,← range_comp]
  congr 1
  funext z
  exact hparameter z

theorem embedding_regionEquiv (x : region q K width) :
    e.map (WorkingCollar.original b c x.val) =
      WorkingCollar.original b a (regionEquiv q p K hwR x).val := by
  obtain ⟨z,rfl⟩ := (parameterEquiv q K hwR).surjective x
  rw [regionEquiv_parameter,parameterEquiv_apply,parameterEquiv_apply]
  exact hparameter z

/-- The concrete nearby occurrence map equals the canonical collar map,
since both have the same label and the same embedded source point. -/
theorem nearby_occurrenceEquiv_eq (hphysical : PhysicalAgreement q p K width)
    (himage : e.map '' (WorkingCollar.original b c '' region q K width) =
      WorkingCollar.original b a '' region p K width) :
    TameNearbyFixedReadout.occurrenceEquiv e (region q K width) (region p K width) himage =
      occurrenceEquiv H q p K hwR hphysical := by
  apply Equiv.ext
  intro i
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact TameNearbyFixedReadout.occurrenceEquiv_label e _ _ himage i
  · apply WorkingCollar.original_injective b a
    exact (TameNearbyFixedReadout.occurrenceEquiv_source e _ _ himage i).symm.trans
      (embedding_regionEquiv H e K hwR hparameter
        ⟨i.val.val.2,(originalSource H q).mem_regionSites _ _ |>.mp i.property⟩)

/-- The actual nearby tensor coordinates are precisely the fixed collar
coordinates, including every dependent spin basis. -/
theorem nearby_basisEquiv_eq (hphysical : PhysicalAgreement q p K width)
    (himage : e.map '' (WorkingCollar.original b c '' region q K width) =
      WorkingCollar.original b a '' region p K width) :
    TameNearbyFixedReadout.basisEquiv e (region q K width) (region p K width) himage =
      basisEquiv H q p K hwR hphysical := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro ψ
  funext i
  have h := TameNearbyFixedReadout.basisEquiv_symm_apply e _ _ himage ψ i
  rw [nearby_occurrenceEquiv_eq H e K hwR hparameter hphysical himage] at h
  exact (eq_of_heq h).trans (basisEquiv_symm_apply H q p K hwR hphysical ψ i).symm

theorem nearby_coordinates_eq (hphysical : PhysicalAgreement q p K width)
    (himage : e.map '' (WorkingCollar.original b c '' region q K width) =
      WorkingCollar.original b a '' region p K width) :
    TameNearbyFixedReadout.coordinates e (region q K width) (region p K width) himage =
      coordinates H q p K hwR hphysical := by
  unfold TameNearbyFixedReadout.coordinates coordinates
  rw [nearby_basisEquiv_eq H e K hwR hparameter hphysical himage]

end NearbyEmbedding

end ExtendibilityPaper.ProtectedInnerCollarReadout

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ProtectedInnerCollarReadout.physicalAgreement_of_stationary,
      ``ExtendibilityPaper.ProtectedInnerCollarReadout.occurrenceEquiv,
      ``ExtendibilityPaper.ProtectedInnerCollarReadout.occurrenceEquiv_label,
      ``ExtendibilityPaper.ProtectedInnerCollarReadout.occurrenceEquiv_source,
      ``ExtendibilityPaper.ProtectedInnerCollarReadout.occurrenceEquiv_trans,
      ``ExtendibilityPaper.ProtectedInnerCollarReadout.basisEquiv,
      ``ExtendibilityPaper.ProtectedInnerCollarReadout.basisEquiv_symm_apply,
      ``ExtendibilityPaper.ProtectedInnerCollarReadout.basisEquiv_trans,
      ``ExtendibilityPaper.ProtectedInnerCollarReadout.readout,
      ``ExtendibilityPaper.ProtectedInnerCollarReadout.coordinates_comp,
      ``ExtendibilityPaper.ProtectedInnerCollarReadout.coordinates_comp_ancilla,
      ``ExtendibilityPaper.ProtectedInnerCollarReadout.coordinates_comp_ancilla_state,
      ``ExtendibilityPaper.ProtectedInnerCollarReadout.embedded_region_image,
      ``ExtendibilityPaper.ProtectedInnerCollarReadout.embedding_regionEquiv,
      ``ExtendibilityPaper.ProtectedInnerCollarReadout.nearby_occurrenceEquiv_eq,
      ``ExtendibilityPaper.ProtectedInnerCollarReadout.nearby_basisEquiv_eq,
      ``ExtendibilityPaper.ProtectedInnerCollarReadout.nearby_coordinates_eq] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
