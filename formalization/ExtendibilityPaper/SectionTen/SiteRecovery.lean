import ExtendibilityPaper.SectionTen.GrowthCoordinates
import ExtendibilityPaper.Quantum.BoundaryGluingCollar

/-! Lemma 10.15 on physical site windows. The recovery channel acts only
on B, preserves its spectator A, and produces a zero-energy state. -/

noncomputable section
namespace ExtendibilityPaper.SectionTen
open Matrix FiniteSystem
open scoped ComplexOrder

private theorem reindex_support {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (e : S ≃ T) (η : QState S) :
    ((QChannel.reindex e).mapState η).positive.supportProj = reindexStarAlgHom e η.positive.supportProj := by
  let η' := (QChannel.reindex e).mapState η
  let F := reindexStarAlgHom e
  have he : η'.val = F η.val := rfl
  obtain ⟨Z,hZ⟩ := η.positive.exists_supportProj_eq_mul
  obtain ⟨W,hW⟩ := η'.positive.exists_supportProj_eq_mul
  have h : F η.positive.supportProj * η'.positive.supportProj = η'.positive.supportProj := by
    rw [hW, ← mul_assoc, he, ← map_mul, η.positive.supportProj_mul_self]
  have h' : η'.positive.supportProj * F η.positive.supportProj = F η.positive.supportProj := by
    rw [hZ, map_mul, ← he, ← mul_assoc, η'.positive.supportProj_mul_self]
  have hself : (F η.positive.supportProj).IsHermitian :=
    (show IsSelfAdjoint η.positive.supportProj from η.positive.supportProj_isHermitian.eq).map F
  have ha := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, hself.eq, η'.positive.supportProj_isHermitian.eq, h'] at ha
  exact ha.symm

variable {Ω ι : Type*} [DecidableEq Ω] [Fintype ι] {H : Ω → Type*}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
namespace LocalHamiltonian
variable (K : LocalHamiltonian H ι) {A B C : Finset Ω}

theorem GroundReference.scaled {W : Finset Ω} (g : K.GroundReference W) :
    g.state.val = ((K.groundProjector W).trace.re : ℂ)⁻¹ • K.groundProjector W := by
  let a : ℂ := (K.groundProjector W).trace.re
  have hne : a ≠ 0 := by
    intro hx
    have hzero : K.groundProjector W = 0 := by
      have hn : K.groundProjector W = a • g.state.val := g.normalized.symm
      simpa only [hx, zero_smul] using hn
    have h := (K.groundProjector_fixes_iff g.state).mpr (g.zeroEnergy K)
    rw [hzero, zero_mul] at h
    have ht := g.state.trace_one
    simp [← h] at ht
  change g.state.val = a⁻¹ • K.groundProjector W
  rw [← g.normalized, inv_smul_smul₀ hne]

theorem groundProjector_projection (W : Finset Ω) : IsStarProjection (K.groundProjector W) := by
  let h := (K.operatorOn_positive W).isHermitian
  exact isStarProjection_iff'.mpr ⟨h.one_sub_supportProj_idem, h.one_sub_supportProj_isHermitian.eq⟩

/-- Determined by the right local ground space alone. -/
def sitePetz (hbc : Disjoint B C) (g : K.GroundReference (B ∪ C)) :
    QChannel (Basis H B) (Basis H (B ∪ C)) :=
  (QChannel.reindex (unionSplit hbc).symm).comp
    (localPetz ((QChannel.reindex (unionSplit hbc)).mapState g.state))

theorem sitePetz_zeroEnergy_nontrivial (ha : Disjoint A (B ∪ C)) (hbc : Disjoint B C)
    (g : K.GroundReference (B ∪ C)) (hc : K.CommutingOn (A ∪ (B ∪ C)))
    (cover : ∀ i, K.Q i ≠ 1 → K.support i ⊆ A ∪ (B ∪ C) → K.support i ⊆ A ∪ B ∨ K.support i ⊆ B ∪ C)
    (ρ : QState (Basis H (A ∪ B))) (hz : K.ZeroEnergy ρ)
    (hs : (restrictState (Finset.subset_union_right : B ⊆ A ∪ B) ρ).SupportedBy
      (restrictState (Finset.subset_union_left : B ⊆ B ∪ C) g.state)) :
    let hab := ha.mono_right (Finset.subset_union_left : B ⊆ B ∪ C)
    K.ZeroEnergy ((extendOnUnion hab ha (K.sitePetz hbc g)).mapState ρ) := by
  let hab := ha.mono_right (Finset.subset_union_left : B ⊆ B ∪ C)
  let hAC := ha.mono_right (Finset.subset_union_right : C ⊆ B ∪ C)
  have hlC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC,hbc⟩
  let W := A ∪ (B ∪ C)
  have hl : A ∪ B ⊆ W := Finset.union_subset Finset.subset_union_left
    (Finset.subset_union_left.trans Finset.subset_union_right)
  let hr : B ∪ C ⊆ W := Finset.subset_union_right
  let e := tripleBasis (H := H) ha hbc
  let φ := reindexStarAlgHom e
  let P := K.groundProjector (A ∪ B)
  let Q := K.groundProjector (B ∪ C)
  let R := reindexStarAlgHom (unionSplit hab) P
  let η := (QChannel.reindex (unionSplit hbc)).mapState g.state
  let γ := (QChannel.reindex (unionSplit hab)).mapState ρ
  have hL : φ (embedObservable hl P) = onFirstTwo (C := Basis H C) R :=
    tripleBasis_left ha hbc hab hlC hl P
  have hR : φ (embedObservable hr Q) = rightKroneckerEmbed (m := Basis H A) η.positive.supportProj := by
    rw [show η.positive.supportProj = _ from reindex_support (unionSplit hbc) g.state, g.support_eq]
    exact tripleBasis_right ha hbc Q
  have hxc := (K.commuting_groundProjectors hl hr hc).map φ
  change Commute (φ (embedObservable hl P)) (φ (embedObservable hr Q)) at hxc
  rw [hL,hR] at hxc
  have hη : η.val = ((Q.trace.re : ℂ)⁻¹) • η.positive.supportProj := by
    change reindexStarAlgHom (unionSplit hbc) g.state.val = _
    rw [g.scaled K, map_smul, show η.positive.supportProj = _ from reindex_support _ g.state, g.support_eq]
  have hcomm : Commute (leftOverlappingLift (c := Basis H C) R)
      (rightOverlappingLift (a := Basis H A) η.val) := by
    have h' := hxc.map (reindexStarAlgHom (Equiv.prodAssoc (Basis H A) (Basis H B) (Basis H C)).symm)
    change Commute (leftOverlappingLift (c := Basis H C) R)
      (rightOverlappingLift (a := Basis H A) η.positive.supportProj) at h'
    rw [hη]
    have he (a : ℂ) (X : Operator (Basis H B × Basis H C)) :
        rightOverlappingLift (a := Basis H A) (a • X) = a • rightOverlappingLift X := by
      ext i j
      simp [rightOverlappingLift, mul_left_comm]
    rw [he]
    exact h'.smul_right _
  have hfix : R * γ.val = γ.val := by
    change reindexStarAlgHom _ P * reindexStarAlgHom _ ρ.val = reindexStarAlgHom _ ρ.val
    rw [← map_mul, (K.groundProjector_fixes_iff ρ).mpr hz]
  rw [restrictState_union_right hab, restrictState_union_left hbc] at hs
  have hs' : (MarkovTensor.discardLeftChannel.mapState γ).SupportedBy
      (MarkovTensor.discardRightChannel.mapState η) := by
    have he : (QChannel.traceLeft _ _).mapState γ = MarkovTensor.discardLeftChannel.mapState γ :=
      QState.ext (QChannel.traceLeft_apply _)
    rwa [he] at hs
  obtain ⟨h1,h2⟩ := petz_recovers_commuting_constraints R η γ hcomm hfix hs'
  let τ := (extendOnUnion hab ha (K.sitePetz hbc g)).mapState ρ
  have hout : φ τ.val = ((localPetz η).ancilla (Basis H A)).toLinearMap γ.val := by
    let f := (Equiv.refl (Basis H A)).prodCongr (unionSplit (H := H) hbc)
    change reindexStarAlgHom f ((QChannel.reindex (unionSplit ha)).toLinearMap
      ((extendOnUnion hab ha (K.sitePetz hbc g)).toLinearMap ρ.val)) = _
    rw [extendOnUnion_tensor]
    change reindexStarAlgHom f ((((K.sitePetz hbc g).ancilla _).mapState γ).val) = _
    rw [sitePetz, QChannel.mapState_ancilla_comp, BoundaryGluingCollar.reindex_ancilla_val]
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [reindexStarAlgHom_apply, MarkovTensor.relabel_val, f, η, Prod.map]
    rfl
  have ofFixed {S : Finset Ω} (hS : S ⊆ W)
      (hs : φ (embedObservable hS (K.groundProjector S)) * φ τ.val = φ τ.val) :
      K.ZeroEnergy (restrictState hS τ) := by
    apply (K.groundProjector_fixes_iff _).mp
    apply (embedObservable_fixes_iff hS _ (K.groundProjector_projection S) τ).mp
    rw [← map_mul] at hs
    exact reindex_injective e hs
  apply K.zeroEnergy_of_cover_nontrivial hl hr cover
  · apply ofFixed hl
    rwa [hL,hout]
  · apply ofFixed hr
    rwa [hR,hout]

theorem sitePetz_zeroEnergy (ha : Disjoint A (B ∪ C)) (hbc : Disjoint B C)
    (g : K.GroundReference (B ∪ C)) (hc : K.CommutingOn (A ∪ (B ∪ C)))
    (cover : ∀ i, K.support i ⊆ A ∪ (B ∪ C) → K.support i ⊆ A ∪ B ∨ K.support i ⊆ B ∪ C)
    (ρ : QState (Basis H (A ∪ B))) (hz : K.ZeroEnergy ρ)
    (hs : (restrictState (Finset.subset_union_right : B ⊆ A ∪ B) ρ).SupportedBy
      (restrictState (Finset.subset_union_left : B ⊆ B ∪ C) g.state)) :
    let hab := ha.mono_right (Finset.subset_union_left : B ⊆ B ∪ C)
    K.ZeroEnergy ((extendOnUnion hab ha (K.sitePetz hbc g)).mapState ρ) :=
  K.sitePetz_zeroEnergy_nontrivial ha hbc g hc (fun i _ => cover i) ρ hz hs

end LocalHamiltonian
end ExtendibilityPaper.SectionTen
