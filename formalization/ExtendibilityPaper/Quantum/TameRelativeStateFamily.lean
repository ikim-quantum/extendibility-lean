import ExtendibilityPaper.Geometry.TameRelativeParameters
import ExtendibilityPaper.Quantum.TameCoreReadout
import ExtendibilityPaper.Quantum.TameNearbyFixedReadout
import ExtendibilityPaper.Quantum.TameSelectedStateFamilyWidth

/-! # Relative information convex with a full closed reference collar

The fixed subsystem is the literal finite set of source occurrences in the
reference's closed radius-R collar. The readout first takes the actual
original-source marginal and then changes only its source coordinates.
Relative fibers use one positive selected-exterior witness and preserve the
full joint prescribed state, including every spectator correlation.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameRelativeStateFamily
open Geometry Geometry.TameParameterSpace Geometry.TameRelative
open TameStateFamily TameCoreReadout ImmersedConstraints
universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ} {fixed : Set N}
variable (H : AmbientSpinSystem.{0,u} (Ambient d)) (F : Reference b R fixed)

abbrev FixedOccurrence := (originalSource H F.base).regionSites F.collar.region
abbrev FixedBasis := (originalSource H F.base).RegionBasis F.collar.region
abbrev CollarOccurrence (p : Region F) :=
  (originalSource H p.val).regionSites (Region.collar F p).region
abbrev CollarBasis (p : Region F) :=
  (originalSource H p.val).RegionBasis (Region.collar F p).region

/-- Canonical occurrence coordinates retain the physical site and the full
closed collar parameter, including its depth-R endpoint. -/
def occurrenceEquiv (p : Region F) : CollarOccurrence H F p ≃ FixedOccurrence H F where
  toFun i :=
    let x : (Region.collar F p).region :=
      ⟨i.val.val.2,(originalSource H p.val).mem_regionSites _ _ |>.mp i.property⟩
    ⟨⟨(i.val.val.1,(Region.toReference F p x).val),
      (Region.toReference_physical F p x).trans i.val.property⟩,
      (originalSource H F.base).mem_regionSites _ _ |>.mpr (Region.toReference F p x).property⟩
  invFun i :=
    let x : F.collar.region :=
      ⟨i.val.val.2,(originalSource H F.base).mem_regionSites _ _ |>.mp i.property⟩
    ⟨⟨(i.val.val.1,((Region.toReference F p).symm x).val),by
      have h := Region.toReference_physical F p ((Region.toReference F p).symm x)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm.trans i.val.property⟩,
      (originalSource H p.val).mem_regionSites _ _ |>.mpr
        ((Region.toReference F p).symm x).property⟩
  left_inv i := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact congrArg Subtype.val ((Region.toReference F p).symm_apply_apply _)
  right_inv i := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact congrArg Subtype.val ((Region.toReference F p).apply_symm_apply _)

@[simp] theorem occurrenceEquiv_label (p : Region F) (i : CollarOccurrence H F p) :
    (occurrenceEquiv H F p i).val.val.1 = i.val.val.1 := rfl

@[simp] theorem occurrenceEquiv_symm_label (p : Region F) (i : FixedOccurrence H F) :
    ((occurrenceEquiv H F p).symm i).val.val.1 = i.val.val.1 := rfl

theorem occurrenceEquiv_source (p : Region F) (i : CollarOccurrence H F p) :
    (occurrenceEquiv H F p i).val.val.2 =
      (Region.toReference F p
        ⟨i.val.val.2,(originalSource H p.val).mem_regionSites _ _ |>.mp i.property⟩).val := rfl

theorem occurrenceEquiv_symm_source (p : Region F) (i : FixedOccurrence H F) :
    ((occurrenceEquiv H F p).symm i).val.val.2 =
      ((Region.toReference F p).symm
        ⟨i.val.val.2,(originalSource H F.base).mem_regionSites _ _ |>.mp i.property⟩).val := rfl

/-- The tensor bijection only reindexes unchanged local physical spin bases. -/
def basisEquiv (p : Region F) : CollarBasis H F p ≃ FixedBasis H F :=
  Equiv.piCongrLeft' (fun i : CollarOccurrence H F p => H.siteBasis i.val.val.1)
    (occurrenceEquiv H F p)

theorem basisEquiv_apply_occurrenceEquiv (p : Region F)
    (ψ : CollarBasis H F p) (i : CollarOccurrence H F p) :
    basisEquiv H F p ψ (occurrenceEquiv H F p i) = ψ i := by
  change ψ ((occurrenceEquiv H F p).symm (occurrenceEquiv H F p i)) = ψ i
  exact eq_of_heq (congr_arg_heq ψ ((occurrenceEquiv H F p).symm_apply_apply i))

theorem basisEquiv_symm_apply (p : Region F) (ψ : FixedBasis H F)
    (i : CollarOccurrence H F p) :
    (basisEquiv H F p).symm ψ i = ψ (occurrenceEquiv H F p i) := by
  have h := congrFun ((basisEquiv H F p).apply_symm_apply ψ) (occurrenceEquiv H F p i)
  rw [basisEquiv_apply_occurrenceEquiv] at h
  exact h

def coordinates (p : Region F) : QChannel (CollarBasis H F p) (FixedBasis H F) :=
  QChannel.reindex (basisEquiv H F p)

/-- The actual fixed-subsystem readout in one reference basis, before any
spectator, local data, or prescribed boundary density is chosen. -/
def readout (p : Region F) : QChannel (OriginalBasis (H:=H) p.val) (FixedBasis H F) :=
  (coordinates H F p).comp (originalSubsetReadout p.val (Region.collar F p).region)

@[simp] theorem readout_eq (p : Region F) :
    readout H F p = (coordinates H F p).comp
      (originalSubsetReadout p.val (Region.collar F p).region) := rfl

section NearbyCoordinates
variable {p q : Region F} {a c : ℝ} {ha : 0≤a} {haR : a<R} {hc : 0≤c} {hcR : c<R}
variable (e : SourceEmbedding (workingSource H q.val c hc hcR) (workingSource H p.val a ha haR))
variable (hparameter : ∀ z : fixed × Icc (0:ℝ) R,
  e.map (WorkingCollar.original b c ((Region.collar F q).map z)) =
    WorkingCollar.original b a ((Region.collar F p).map z))
include hparameter

/-- Exact transport of every closed parameter gives exact source-region
image equality, including the depth-R endpoint. -/
theorem embedded_collar_image :
    e.map '' (WorkingCollar.original b c '' (Region.collar F q).region) =
      WorkingCollar.original b a '' (Region.collar F p).region := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨_,⟨z,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨z,rfl⟩,(hparameter z).symm⟩
  · rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨_,⟨_,⟨z,rfl⟩,rfl⟩,hparameter z⟩

variable (himage : e.map '' (WorkingCollar.original b c '' (Region.collar F q).region) =
  WorkingCollar.original b a '' (Region.collar F p).region)

/-- The nearby occurrence change agrees with the fixed reference labels
because it preserves the actual closed-collar parameter. -/
theorem occurrenceEquiv_nearby (i : CollarOccurrence H F q) :
    occurrenceEquiv H F p
      (TameNearbyFixedReadout.occurrenceEquiv e (Region.collar F q).region
        (Region.collar F p).region himage i) = occurrenceEquiv H F q i := by
  let j := TameNearbyFixedReadout.occurrenceEquiv e (Region.collar F q).region
    (Region.collar F p).region himage i
  let xi : (Region.collar F q).region :=
    ⟨i.val.val.2,(originalSource H q.val).mem_regionSites _ _ |>.mp i.property⟩
  let xj : (Region.collar F p).region :=
    ⟨j.val.val.2,(originalSource H p.val).mem_regionSites _ _ |>.mp j.property⟩
  obtain ⟨z,hz⟩ := (Region.parameterEquiv F q).surjective xi
  have hsourceq : (Region.collar F q).map z = i.val.val.2 := congrArg Subtype.val hz
  have hsourcep : j.val.val.2 = (Region.collar F p).map z := by
    apply WorkingCollar.original_injective b a
    calc
      _ = e.map (WorkingCollar.original b c i.val.val.2) :=
        (TameNearbyFixedReadout.occurrenceEquiv_source e (Region.collar F q).region
          (Region.collar F p).region himage i).symm
      _ = _ := by rw [← hsourceq]; exact hparameter z
  have hj : xj = Region.parameterEquiv F p z := Subtype.ext hsourcep
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact TameNearbyFixedReadout.occurrenceEquiv_label e (Region.collar F q).region
      (Region.collar F p).region himage i
  · change (Region.toReference F p xj).val = (Region.toReference F q xi).val
    rw [hj,← hz,Region.toReference_parameter,Region.toReference_parameter]

/-- The corresponding dependent tensor bijections compose exactly. -/
theorem basisEquiv_nearby :
    (TameNearbyFixedReadout.basisEquiv e (Region.collar F q).region
      (Region.collar F p).region himage).trans (basisEquiv H F p) = basisEquiv H F q := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro ψ
  funext i
  apply eq_of_heq
  have hh := TameNearbyFixedReadout.basisEquiv_symm_apply e (Region.collar F q).region
    (Region.collar F p).region himage ((basisEquiv H F p).symm ψ) i
  exact hh.trans ((heq_of_eq (basisEquiv_symm_apply H F p ψ _)).trans
    ((congr_arg_heq ψ (occurrenceEquiv_nearby H F e hparameter himage i)).trans
      (heq_of_eq (basisEquiv_symm_apply H F q ψ i).symm)))

/-- Covariance of the fixed reference coordinates on every operator. -/
theorem coordinates_nearby (X : Operator (CollarBasis H F q)) :
    (coordinates H F p).toLinearMap
      ((TameNearbyFixedReadout.coordinates e (Region.collar F q).region
        (Region.collar F p).region himage).toLinearMap X) =
      (coordinates H F q).toLinearMap X := by
  have he := basisEquiv_nearby H F e hparameter himage
  apply Matrix.ext
  intro x y
  change X (((TameNearbyFixedReadout.basisEquiv e (Region.collar F q).region
      (Region.collar F p).region himage).trans (basisEquiv H F p)).symm x)
    (((TameNearbyFixedReadout.basisEquiv e (Region.collar F q).region
      (Region.collar F p).region himage).trans (basisEquiv H F p)).symm y) = _
  rw [he]
  rfl

theorem coordinates_nearby_ancilla (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × CollarBasis H F q)) :
    ((coordinates H F p).ancilla A).toLinearMap
      (((TameNearbyFixedReadout.coordinates e (Region.collar F q).region
        (Region.collar F p).region himage).ancilla A).toLinearMap X) =
      ((coordinates H F q).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun
    (coordinates_nearby H F e hparameter himage (Matrix.bipartiteBlock X i j)) x) y

theorem coordinates_nearby_ancilla_state (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × CollarBasis H F q)) :
    ((coordinates H F p).ancilla A).mapState
      (((TameNearbyFixedReadout.coordinates e (Region.collar F q).region
        (Region.collar F p).region himage).ancilla A).mapState ρ) =
      ((coordinates H F q).ancilla A).mapState ρ :=
  QState.ext (coordinates_nearby_ancilla H F e hparameter himage A ρ.val)

end NearbyCoordinates

variable {H} {U : Set (Ambient d)}
variable (data : BallDataOn H U R) (a : ℝ) (ha : 0≤a) (haR : a<R)
variable {r : ℝ} (hr : 0<r) (hrR : r≤R) (hw : 2*r<a)

/-- The ordinary relative fiber. No compatibility or nonemptiness of τ is
assumed in the definition. -/
def stateSet (τ : QState (FixedBasis H F)) (p : Region F) :
    StateSet (OriginalBasis (H:=H) p.val) :=
  {ρ | ρ ∈ TameSelectedStateFamily.stateSet data a ha haR fixed hr hrR hw p.val ∧
    (readout H F p).mapState ρ = τ}

@[simp] theorem mem_stateSet_iff (τ : QState (FixedBasis H F)) (p : Region F)
    (ρ : QState (OriginalBasis (H:=H) p.val)) :
    ρ ∈ stateSet F data a ha haR hr hrR hw τ p ↔
      ρ ∈ TameSelectedStateFamily.stateSet data a ha haR fixed hr hrR hw p.val ∧
        (readout H F p).mapState ρ = τ := Iff.rfl

/-- One positive selected exterior witness realizes the whole ordinary
fiber density and its prescribed closed-collar marginal simultaneously. -/
theorem mem_stateSet_iff_witness (τ : QState (FixedBasis H F)) (p : Region F)
    (ρ : QState (OriginalBasis (H:=H) p.val)) :
    ρ ∈ stateSet F data a ha haR hr hrR hw τ p ↔
      ∃ σ : QState (TameSelectedStateFamily.WitnessBasis (H:=H) a ha haR p.val fixed r),
        σ ∈ TameSelectedStateFamily.witnessSet data a ha haR fixed r hrR p.val ∧
        (TameSelectedStateFamily.witnessReadout a ha haR fixed r p.val).mapState σ = ρ ∧
        (readout H F p).mapState
          ((TameSelectedStateFamily.witnessReadout a ha haR fixed r p.val).mapState σ) = τ := by
  rw [mem_stateSet_iff,TameSelectedStateFamily.mem_stateSet_iff]
  constructor
  · rintro ⟨⟨σ,hσ,he⟩,hτ⟩
    exact ⟨σ,hσ,he,he.symm ▸ hτ⟩
  · rintro ⟨σ,hσ,he,hτ⟩
    exact ⟨⟨σ,hσ,he⟩,he ▸ hτ⟩

variable (A : Type*) [Fintype A] [DecidableEq A]

/-- The prescribed state is the complete joint spectator/collar state,
not merely its two separate marginals. -/
def stateSetWithAncilla (τ : QState (A × FixedBasis H F)) (p : Region F) :
    StateSet (A × OriginalBasis (H:=H) p.val) :=
  {ρ | ρ ∈ TameSelectedStateFamily.stateSetWithAncilla data a ha haR A fixed hr hrR hw p.val ∧
    ((readout H F p).ancilla A).mapState ρ = τ}

@[simp] theorem mem_stateSetWithAncilla_iff (τ : QState (A × FixedBasis H F)) (p : Region F)
    (ρ : QState (A × OriginalBasis (H:=H) p.val)) :
    ρ ∈ stateSetWithAncilla F data a ha haR hr hrR hw A τ p ↔
      ρ ∈ TameSelectedStateFamily.stateSetWithAncilla data a ha haR A fixed hr hrR hw p.val ∧
        ((readout H F p).ancilla A).mapState ρ = τ := Iff.rfl

/-- A single positive joint selected witness certifies the relative fiber.
The same channel reads the whole prescribed spectator/collar density. -/
theorem mem_stateSetWithAncilla_iff_witness (τ : QState (A × FixedBasis H F)) (p : Region F)
    (ρ : QState (A × OriginalBasis (H:=H) p.val)) :
    ρ ∈ stateSetWithAncilla F data a ha haR hr hrR hw A τ p ↔
      ∃ σ : QState (A × TameSelectedStateFamily.WitnessBasis (H:=H) a ha haR p.val fixed r),
        σ ∈ TameSelectedStateFamily.witnessSetWithAncilla data a ha haR A fixed r hrR p.val ∧
        ((TameSelectedStateFamily.witnessReadout a ha haR fixed r p.val).ancilla A).mapState σ = ρ ∧
        ((readout H F p).ancilla A).mapState
          (((TameSelectedStateFamily.witnessReadout a ha haR fixed r p.val).ancilla A).mapState σ) = τ := by
  rw [mem_stateSetWithAncilla_iff,TameSelectedStateFamily.mem_stateSetWithAncilla_iff]
  constructor
  · rintro ⟨⟨σ,hσ,he⟩,hτ⟩
    exact ⟨σ,hσ,he,he.symm ▸ hτ⟩
  · rintro ⟨σ,hσ,he,hτ⟩
    exact ⟨⟨σ,hσ,he⟩,he ▸ hτ⟩

end ExtendibilityPaper.TameRelativeStateFamily

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TameRelativeStateFamily.occurrenceEquiv,
      ``ExtendibilityPaper.TameRelativeStateFamily.occurrenceEquiv_source,
      ``ExtendibilityPaper.TameRelativeStateFamily.occurrenceEquiv_symm_source,
      ``ExtendibilityPaper.TameRelativeStateFamily.basisEquiv_symm_apply,
      ``ExtendibilityPaper.TameRelativeStateFamily.readout,
      ``ExtendibilityPaper.TameRelativeStateFamily.embedded_collar_image,
      ``ExtendibilityPaper.TameRelativeStateFamily.occurrenceEquiv_nearby,
      ``ExtendibilityPaper.TameRelativeStateFamily.coordinates_nearby,
      ``ExtendibilityPaper.TameRelativeStateFamily.coordinates_nearby_ancilla,
      ``ExtendibilityPaper.TameRelativeStateFamily.coordinates_nearby_ancilla_state,
      ``ExtendibilityPaper.TameRelativeStateFamily.stateSet,
      ``ExtendibilityPaper.TameRelativeStateFamily.stateSetWithAncilla,
      ``ExtendibilityPaper.TameRelativeStateFamily.mem_stateSet_iff_witness,
      ``ExtendibilityPaper.TameRelativeStateFamily.mem_stateSetWithAncilla_iff_witness] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
