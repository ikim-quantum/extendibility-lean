import ExtendibilityPaper.Quantum.BoundaryGluing
import ExtendibilityPaper.Quantum.TameCollarReconstruction

/-!
# Boundary gluing with Markov hypotheses from collar reconstruction

Manuscript references (labels in `main.tex`):
`prop:collar-recovery` and `thm:boundary_gluing`.

`BoundaryGluing.boundary_gluing_of_recovery` needs, for the two parents, recovery
channels `RL : B → B × C`, `RR : C → C × D` with `ρ_{ABC} = (id_A ⊗ R)(ρ_{AB})`.  The
collar reconstruction `TameCollarReconstruction.exists_recovery_on_stateSet` gives a channel
from the deep cut `cut p (8r) (-5r)` to all original occurrences, for every information-convex
state with an arbitrary spectator `A`.  This file connects the two.

* `RecoversFromDeep s hBV Anc S`: source-level statement (any `s : Source H P`, regions
  `Bd ⊆ V`) that all states of the class `S` on `Anc × V` are recovered from `Anc × Bd`.
* `RecoversFromDeep.exists_recovery`, `.cmi_eq_zero`: for any splitting of the sites of `V`
  as `Bd ∪ Cd`, the recovery identity for `R = reindex ∘ Φ : Bd → Bd × Cd` and
  `I(Anc : Cd | Bd) = 0` (type-level versions: `recovery_identity_of_deep`,
  `cmi_eq_zero_of_deep_recovery`).
* `recoversFromDeep_of_tame`: for `s = workingSource p (8r)`, `V` the visible region, `Bd` the
  deep cut, the class `rawStateSetWithAncilla` is recovered (this is
  `exists_recovery_on_stateSet` transported along the occurrence/visible reindexing).
* `collar_recovery_markov` (b): `I(A : C | B) = 0` for every `ρ ∈ stateSetWithAncilla`, with
  `B` the deep cut and `C` the rest of the visible region (`deepSplit`).
* `boundary_gluing_of_collar_recoveries` (c): `boundary_gluing_of_recovery` with the Markov
  hypotheses replaced by `RecoversFromDeep` data on the two seam sides (left: spectator
  `M \ M'`, deep part `Bs`, region `M ∩ M'`; right: spectator `Bs`, deep part `Cs`, region
  `M' \ Bs`).  `rightEquiv_eq` identifies the gluing coordinates `B × C × D` with the
  two-step splitting of the collar.

Remaining geometric inputs: `SeamSplit`, `AdmittedBallsInOnePart`, region inclusions
`Bs ⊆ M ∩ M'`, `Cs ⊆ M' \ Bs`, and membership of the parents in the recovery classes (for
tame regions: the parents are visible marginals of spectator-extended consistent witnesses).
-/

noncomputable section

namespace ExtendibilityPaper.BoundaryGluingCollar

open ExtendibilityPaper ExtendibilityPaper.FiniteSystem ExtendibilityPaper.MarkovGluing
  ExtendibilityPaper.MarkovTensor ExtendibilityPaper.ImmersedConstraints Matrix

section TypeLevel

variable {Anc X B C : Type*} [Fintype Anc] [DecidableEq Anc] [Fintype X] [DecidableEq X]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

theorem reindex_ancilla_val {Y : Type*} [Fintype Y] [DecidableEq Y] (e : X ≃ Y)
    (ρ : QState (Anc × X)) :
    (((QChannel.reindex e).ancilla Anc).mapState ρ).val =
      (relabel (Equiv.prodCongr (Equiv.refl Anc) e) ρ).val := by
  ext ⟨i, b⟩ ⟨j, b'⟩
  simp [QChannel.mapState, QChannel.ancilla, idTensorMapLM_apply, idTensorMap_apply,
    QChannel.reindex, equivReindexMap, Matrix.coe_reindexLinearEquiv,
    Matrix.reindex_apply, bipartiteBlock_apply]

theorem relabel_prodCongr_trans {Y Z : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z]
    [DecidableEq Z] (e₁ : X ≃ Y) (e₂ : Y ≃ Z) (ρ : QState (Anc × X)) :
    relabel (Equiv.prodCongr (Equiv.refl Anc) (e₁.trans e₂)) ρ =
      relabel (Equiv.prodCongr (Equiv.refl Anc) e₂)
        (relabel (Equiv.prodCongr (Equiv.refl Anc) e₁) ρ) := by
  apply QState.ext
  rfl

theorem partialTraceRight_groupLeft_relabel (e : X ≃ B × C) (D : QChannel X B)
    (hD : ∀ Y, D.toLinearMap Y = partialTraceRight ((QChannel.reindex e).toLinearMap Y))
    (ρ : QState (Anc × X)) :
    partialTraceRight (groupLeft (relabel (Equiv.prodCongr (Equiv.refl Anc) e) ρ)).val =
      ((D.ancilla Anc).mapState ρ).val := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [QChannel.mapState, QChannel.ancilla, idTensorMapLM_apply, idTensorMap_apply,
    bipartiteBlock_apply, hD, partialTraceRight_apply, QChannel.reindex, equivReindexMap,
    Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply]

/-- Recovery of `ρ` from its deep marginal by `Φ : B → X`, with `X ≃ B × C`, is the
recovery identity `ρ_{ABC} = (id_A ⊗ R)(ρ_{AB})` for `R = reindex e ∘ Φ`. -/
theorem recovery_identity_of_deep (e : X ≃ B × C) (D : QChannel X B)
    (hD : ∀ Y, D.toLinearMap Y = partialTraceRight ((QChannel.reindex e).toLinearMap Y))
    (Φ : QChannel B X) (ρ : QState (Anc × X))
    (hrec : (Φ.ancilla Anc).mapState ((D.ancilla Anc).mapState ρ) = ρ) :
    idTensorMapLM ((QChannel.reindex e).comp Φ).toLinearMap
      (partialTraceRight (groupLeft (relabel (Equiv.prodCongr (Equiv.refl Anc) e) ρ)).val) =
        (relabel (Equiv.prodCongr (Equiv.refl Anc) e) ρ).val := by
  rw [partialTraceRight_groupLeft_relabel e D hD ρ, ← reindex_ancilla_val e ρ,
    ← congrArg (fun τ : QState (Anc × X) => (((QChannel.reindex e).ancilla Anc).mapState τ).val) hrec]
  change (((((QChannel.reindex e).comp Φ).ancilla Anc)).mapState ((D.ancilla Anc).mapState ρ)).val = _
  rw [QChannel.mapState_ancilla_comp]

theorem cmi_eq_zero_of_deep_recovery (e : X ≃ B × C) (D : QChannel X B)
    (hD : ∀ Y, D.toLinearMap Y = partialTraceRight ((QChannel.reindex e).toLinearMap Y))
    (Φ : QChannel B X) (ρ : QState (Anc × X))
    (hrec : (Φ.ancilla Anc).mapState ((D.ancilla Anc).mapState ρ) = ρ) :
    conditionalMutualInfo (relabel (Equiv.prodCongr (Equiv.refl Anc) e) ρ) = 0 :=
  cmi_eq_zero_of_recovery _ _ (recovery_identity_of_deep e D hD Φ ρ hrec)

end TypeLevel

/-! ### Source level -/

section SourceLevel

universe u v w
variable {E : Type u} [MetricSpace E] {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]

/-- **Recovery from a deep subregion.**  The states of the class `S` on `Anc × V` (an
arbitrary spectator `Anc` and the region `V`) are all recovered from their marginal on
`Anc × Bd` (`Bd ⊆ V`) by one channel `Φ : Bd → V` (the conclusion of
`prop:collar-recovery`). -/
def RecoversFromDeep (s : Source H P) {V Bd : Set P} (hBV : Bd ⊆ V) (Anc : Type*)
    [Fintype Anc] [DecidableEq Anc] (S : Set (QState (Anc × s.RegionBasis V))) : Prop :=
  ∃ Φ : QChannel (s.RegionBasis Bd) (s.RegionBasis V), ∀ ρ ∈ S,
    (Φ.ancilla Anc).mapState (((s.restriction hBV).ancilla Anc).mapState ρ) = ρ

variable (s : Source H P)

theorem regionSites_eq_sub_union_sdiff {V Bd : Set P} (hBV : Bd ⊆ V) :
    s.regionSites V = s.regionSites Bd ∪ s.regionSites (V \ Bd) := by
  ext p
  simp only [Finset.mem_union, Source.mem_regionSites, Set.mem_sdiff]
  constructor
  · intro hp
    by_cases h : p.val.2 ∈ Bd
    · exact Or.inl h
    · exact Or.inr ⟨hp, h⟩
  · rintro (h | h)
    · exact hBV h
    · exact h.1

theorem disjoint_regionSites_sub_sdiff (V Bd : Set P) :
    Disjoint (s.regionSites Bd) (s.regionSites (V \ Bd)) := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  simp only [Source.mem_regionSites, Set.mem_sdiff] at hp hp'
  exact hp'.2 hp

/-- Splitting `V` into the deep part `Bd` and the rest. -/
def deepSplit {V Bd : Set P} (hBV : Bd ⊆ V) :
    s.RegionBasis V ≃ s.RegionBasis Bd × s.RegionBasis (V \ Bd) :=
  castSplit (H := s.localBasis) (regionSites_eq_sub_union_sdiff s hBV)
    (disjoint_regionSites_sub_sdiff s V Bd)

variable {s} {V Bd Cd : Set P}

theorem restriction_deep_eq (hBV : Bd ⊆ V)
    (hsites : s.regionSites V = s.regionSites Bd ∪ s.regionSites Cd)
    (hd : Disjoint (s.regionSites Bd) (s.regionSites Cd)) (Y : Operator (s.RegionBasis V)) :
    (s.restriction hBV).toLinearMap Y =
      partialTraceRight
        ((QChannel.reindex (castSplit (H := s.localBasis) hsites hd)).toLinearMap Y) :=
  restriction_castSplit_left_op hsites hd (s.regionSites_mono hBV) Y

/-- Recovery from the deep part gives the recovery identity `ρ_{ABC} = (id ⊗ R)(ρ_{AB})`
for one channel `R : B → B × C` (the hypothesis of `boundary_gluing_of_recovery`). -/
theorem RecoversFromDeep.exists_recovery {hBV : Bd ⊆ V} {Anc : Type*} [Fintype Anc]
    [DecidableEq Anc] {S : Set (QState (Anc × s.RegionBasis V))}
    (hS : RecoversFromDeep s hBV Anc S)
    (hsites : s.regionSites V = s.regionSites Bd ∪ s.regionSites Cd)
    (hd : Disjoint (s.regionSites Bd) (s.regionSites Cd)) :
    ∃ R : QChannel (s.RegionBasis Bd) (s.RegionBasis Bd × s.RegionBasis Cd), ∀ ρ ∈ S,
      idTensorMapLM R.toLinearMap (partialTraceRight (groupLeft (relabel
        (Equiv.prodCongr (Equiv.refl Anc) (castSplit (H := s.localBasis) hsites hd)) ρ)).val) =
        (relabel (Equiv.prodCongr (Equiv.refl Anc)
          (castSplit (H := s.localBasis) hsites hd)) ρ).val := by
  obtain ⟨Φ, hΦ⟩ := hS
  exact ⟨(QChannel.reindex (castSplit (H := s.localBasis) hsites hd)).comp Φ, fun ρ hρ =>
    recovery_identity_of_deep _ _ (restriction_deep_eq hBV hsites hd) Φ ρ (hΦ ρ hρ)⟩

theorem RecoversFromDeep.cmi_eq_zero {hBV : Bd ⊆ V} {Anc : Type*} [Fintype Anc]
    [DecidableEq Anc] {S : Set (QState (Anc × s.RegionBasis V))}
    (hS : RecoversFromDeep s hBV Anc S)
    (hsites : s.regionSites V = s.regionSites Bd ∪ s.regionSites Cd)
    (hd : Disjoint (s.regionSites Bd) (s.regionSites Cd)) {ρ : QState (Anc × s.RegionBasis V)}
    (hρ : ρ ∈ S) :
    conditionalMutualInfo (relabel (Equiv.prodCongr (Equiv.refl Anc)
      (castSplit (H := s.localBasis) hsites hd)) ρ) = 0 := by
  obtain ⟨Φ, hΦ⟩ := hS
  exact cmi_eq_zero_of_deep_recovery _ _ (restriction_deep_eq hBV hsites hd) Φ ρ (hΦ ρ hρ)

end SourceLevel

/-! ### Gluing along a collar -/

section Gluing

universe u v w
variable {E : Type u} [MetricSpace E] {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P] {s : Source H P} {M M' Bs Cs : Set P}

theorem relabel_trans_eq {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype Z] [DecidableEq Z] (e₁ : X ≃ Y) (e₂ : Y ≃ Z) (ρ : QState X) :
    relabel (e₁.trans e₂) ρ = relabel e₂ (relabel e₁ ρ) :=
  QState.ext rfl

/-- The occurrence sites of the right part `M' \ Bs` are those of `Cs` and of `M' \ M`. -/
theorem seamSplit_sites_right (h : s.SeamSplit M M' Bs Cs) (hBs : Bs ⊆ M ∩ M') (hCs : Cs ⊆ M' \ Bs) :
    s.regionSites (M' \ Bs) = s.regionSites Cs ∪ s.regionSites (M' \ M) := by
  have hs := h.sites_eq
  ext x
  have hx := Finset.ext_iff.mp hs x
  simp only [Source.mem_regionSites, Set.mem_inter_iff, Finset.mem_union, Set.mem_sdiff] at hx ⊢
  constructor
  · rintro ⟨hM', hB⟩
    by_cases hM : x.val.2 ∈ M
    · rcases hx.mp ⟨hM, hM'⟩ with h1 | h1
      · exact absurd h1 hB
      · exact Or.inl h1
    · exact Or.inr ⟨hM', hM⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact hCs h1
    · exact ⟨h1, fun hb => h2 (hBs hb).1⟩

theorem seamSplit_disjoint_sites_right (h : s.SeamSplit M M' Bs Cs) :
    Disjoint (s.regionSites Cs) (s.regionSites (M' \ M)) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  have hxs := h.sites_eq
  have hc : x ∈ s.regionSites (M ∩ M') := by rw [hxs]; exact Finset.mem_union_right _ hx
  simp only [Source.mem_regionSites, Set.mem_inter_iff, Set.mem_sdiff] at hc hx'
  exact hx'.2 hc.1

/-- Compatibility of the coordinates of `rightEquiv` with the two-step splitting
`M' = Bs ∪ (M' \ Bs)`, `M' \ Bs = Cs ∪ (M' \ M)`. -/
theorem rightEquiv_eq (h : s.SeamSplit M M' Bs Cs) (hBs : Bs ⊆ M ∩ M') (hCs : Cs ⊆ M' \ Bs) :
    Source.rightEquiv h =
      (deepSplit s (hBs.trans Set.inter_subset_right)).trans
        (Equiv.prodCongr (Equiv.refl _)
          (castSplit (H := s.localBasis) (seamSplit_sites_right h hBs hCs) (seamSplit_disjoint_sites_right h))) := by
  apply Equiv.ext
  intro x
  rfl

/-- The left parent `σ` on `M`, split as `(M \ M') × (M ∩ M')`. -/
def leftSeamState (σ : s.RegionState M) :
    QState (s.RegionBasis (M \ M') × s.RegionBasis (M ∩ M')) :=
  relabel (castSplit (H := s.localBasis) (s.regionSites_eq_sdiff_union_inter M M')
    (s.disjoint_regionSites_sdiff_inter M M')) σ

/-- The right parent `σ'` on `M'`, split as `Bs × (M' \ Bs)`. -/
def rightSeamState (hBs : Bs ⊆ M ∩ M') (σ' : s.RegionState M') :
    QState (s.RegionBasis Bs × s.RegionBasis (M' \ Bs)) :=
  relabel (deepSplit s (hBs.trans Set.inter_subset_right)) σ'

variable [ProperSpace E] {U : Set E} {R r : ℝ}

/-- **Boundary gluing from collar recovery** (`thm:boundary_gluing` with the Markov
hypotheses discharged by `prop:collar-recovery`).  `M ∩ M'` is the seam collar, split into
`Bs` (deep) and `Cs`.  The left parent `σ`, with spectator `M \ M'`, is recovered from its
`Bs` marginal (`hL`, `hσL`); the right parent `σ'`, with spectator `Bs`, is recovered from its
`Cs` marginal (`hR`, `hσR`).  The classes `SL`, `SR` are the information-convex states with
spectator, as supplied by `recoversFromDeep_of_tame`. -/
theorem boundary_gluing_of_collar_recoveries (h : s.SeamSplit M M' Bs Cs)
    (hBs : Bs ⊆ M ∩ M') (hCs : Cs ⊆ M' \ Bs)
    (data : BallDataOn H U R) (hr : r ≤ R) (hball : AdmittedBallsInOnePart s U R r M M')
    (σ : s.RegionState M) (σ' : s.RegionState M')
    (hσc : IsConsistentOn s data M r hr σ) (hσc' : IsConsistentOn s data M' r hr σ')
    (hag : s.SeamAgree M M' σ σ')
    (SL : Set (QState (s.RegionBasis (M \ M') × s.RegionBasis (M ∩ M'))))
    (hL : RecoversFromDeep s hBs (s.RegionBasis (M \ M')) SL) (hσL : leftSeamState σ ∈ SL)
    (SR : Set (QState (s.RegionBasis Bs × s.RegionBasis (M' \ Bs))))
    (hR : RecoversFromDeep s hCs (s.RegionBasis Bs) SR) (hσR : rightSeamState hBs σ' ∈ SR) :
    ∃ τ : s.RegionState (M ∪ M'),
      IsConsistentOn s data (M ∪ M') r hr τ ∧
      (s.restriction (Set.subset_union_left : M ⊆ M ∪ M')).mapState τ = σ ∧
      (s.restriction (Set.subset_union_right : M' ⊆ M ∪ M')).mapState τ = σ' ∧
      conditionalMutualInfo (relabel (Source.glueEquiv h) τ) = 0 ∧
      conditionalMutualInfo (groupLeft (relabel (Source.glueEquiv h) τ)) = 0 := by
  obtain ⟨RL, hRL⟩ := hL.exists_recovery h.sites_eq h.disjoint
  obtain ⟨RR, hRR⟩ := hR.exists_recovery (seamSplit_sites_right h hBs hCs)
    (seamSplit_disjoint_sites_right h)
  refine boundary_gluing_of_recovery h data hr hball σ σ' hσc hσc' hag RL ?_ RR ?_
  · have e1 : relabel (Source.leftEquiv h) σ = relabel (Equiv.prodCongr (Equiv.refl _)
        (castSplit (H := s.localBasis) h.sites_eq h.disjoint)) (leftSeamState σ) :=
      relabel_trans_eq _ _ σ
    rw [e1]
    exact hRL _ hσL
  · have e1 : relabel (Source.rightEquiv h) σ' = relabel (Equiv.prodCongr (Equiv.refl _)
        (castSplit (H := s.localBasis) (seamSplit_sites_right h hBs hCs)
          (seamSplit_disjoint_sites_right h))) (rightSeamState hBs σ') := by
      rw [rightEquiv_eq h hBs hCs]
      exact relabel_trans_eq _ _ σ'
    rw [e1]
    exact hRR _ hσR

end Gluing

/-! ### The tame collar -/

section Tame

open Set Topology Geometry Geometry.TameParameterSpace TameStateFamily TameMacroRecovery
  TameCollarReconstruction Geometry.MicroRecipe
open scoped Manifold ContDiff

universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}

/-- **Collar recovery in the ambient working source** (`prop:collar-recovery`).  In
`s = workingSource p (8r)`, with `V` the visible region and `Bd = cut p (8r) (-5r)` its
deep part, every visible state with spectator `A` that arises from a consistent outer
witness is recovered from its `A × Bd` marginal by a single channel. -/
theorem recoversFromDeep_of_tame (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data
      (standardScheduledConfigurations d micro r))
    (A : Type*) [Fintype A] [DecidableEq A] :
    RecoversFromDeep (workingSource H p (8*r) (by linarith) (by linarith))
      (deep_subset_visible p hr) A
      (rawStateSetWithAncilla data (8*r) (by linarith) (by linarith) A hr
        (by linarith) (by linarith) p) := by
  obtain ⟨Φ, hΦ⟩ := exists_recovery_on_stateSet p data hr hscale hmicro hmicroMax hbuffer hdata
  refine ⟨(fromOriginal (8*r) (by linarith) (by linarith) p).comp Φ, fun ρ' hρ' => ?_⟩
  have hmem : ((toOriginal (8*r) (by linarith) (by linarith) p).ancilla A).mapState ρ' ∈
      stateSetWithAncilla data (8*r) (by linarith) (by linarith) A hr (by linarith)
        (by linarith) p := by
    rw [stateSetWithAncilla, Set.mem_ofPred_eq, fromOriginal_toOriginal_ancilla]
    exact hρ'
  have h1 := hΦ A _ hmem
  have h2 : ((deepReadout p hr (by linarith)).ancilla A).mapState
      (((toOriginal (8*r) (by linarith) (by linarith) p).ancilla A).mapState ρ') =
      (((workingSource H p (8*r) (by linarith) (by linarith)).restriction
        (deep_subset_visible p hr)).ancilla A).mapState ρ' := by
    simp only [deepReadout, QChannel.mapState_ancilla_comp, fromOriginal_toOriginal_ancilla]
  rw [h2] at h1
  rw [QChannel.mapState_ancilla_comp, h1]
  exact fromOriginal_toOriginal_ancilla _ _ _ _ _ ρ'

/-- **Markov property of the collar** (`prop:collar-recovery`, T1).  Every information-convex
state `ρ` on `A × (original occurrences)` with an arbitrary correlated spectator `A`,
read as a state on `A × B × C` where `B` is the deep cut `cut p (8r) (-5r)` and `C` the
rest of the visible region, has vanishing conditional mutual information `I(A:C|B) = 0`. -/
theorem collar_recovery_markov (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data
      (standardScheduledConfigurations d micro r))
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × OriginalBasis (H := H) p))
    (hρ : ρ ∈ stateSetWithAncilla data (8*r) (by linarith) (by linarith) A hr
      (by linarith) (by linarith) p) :
    conditionalMutualInfo (relabel (Equiv.prodCongr (Equiv.refl A)
      ((originalBasisEquiv (8*r) (by linarith) (by linarith) p).trans
        (deepSplit (workingSource H p (8*r) (by linarith) (by linarith))
          (deep_subset_visible p hr)))) ρ) = 0 := by
  have h1 := (recoversFromDeep_of_tame p data hr hscale hmicro hmicroMax hbuffer hdata A).cmi_eq_zero
    (regionSites_eq_sub_union_sdiff (workingSource H p (8*r) (by linarith) (by linarith))
      (deep_subset_visible p hr))
    (disjoint_regionSites_sub_sdiff (workingSource H p (8*r) (by linarith) (by linarith)) _ _)
    (ρ := ((fromOriginal (8*r) (by linarith) (by linarith) p).ancilla A).mapState ρ) hρ
  rw [relabel_prodCongr_trans]
  have h2 : ((fromOriginal (8*r) (by linarith) (by linarith) p).ancilla A).mapState ρ =
      relabel (Equiv.prodCongr (Equiv.refl A)
        (originalBasisEquiv (8*r) (by linarith) (by linarith) p)) ρ :=
    QState.ext (reindex_ancilla_val _ ρ)
  rw [← h2]
  exact h1

end Tame

end ExtendibilityPaper.BoundaryGluingCollar

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.BoundaryGluingCollar.recovery_identity_of_deep,
      ``ExtendibilityPaper.BoundaryGluingCollar.cmi_eq_zero_of_deep_recovery,
      ``ExtendibilityPaper.BoundaryGluingCollar.RecoversFromDeep.exists_recovery,
      ``ExtendibilityPaper.BoundaryGluingCollar.RecoversFromDeep.cmi_eq_zero,
      ``ExtendibilityPaper.BoundaryGluingCollar.rightEquiv_eq,
      ``ExtendibilityPaper.BoundaryGluingCollar.boundary_gluing_of_collar_recoveries,
      ``ExtendibilityPaper.BoundaryGluingCollar.recoversFromDeep_of_tame,
      ``ExtendibilityPaper.BoundaryGluingCollar.collar_recovery_markov] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
