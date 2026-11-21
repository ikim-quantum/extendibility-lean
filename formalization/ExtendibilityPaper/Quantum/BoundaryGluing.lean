import ExtendibilityPaper.Quantum.BoundaryGluingAbstract
import ExtendibilityPaper.Quantum.GluedSource
import ExtendibilityPaper.Quantum.LocalPurifiabilityRecovery

/-!
# Boundary gluing in an ambient source

Manuscript references (labels in `main.tex`):
`thm:boundary_gluing`, `cor:boundary_gluing_rel`, resting on `lem:merging_lemma`
(`MarkovGluing.boundary_gluing_core`) and `prop:collar-recovery`.

Gluing is done inside one ambient compact source `s : Source H P` (see `GluedSource.lean`).
`M` and `M'` are the two *extended* regions of the manuscript proof, `M = A ∪ B ∪ C`
and `M' = B ∪ C ∪ D`, so `A = M \ M'`, `D = M' \ M` and the seam collar is `M ∩ M' = B ∪ C`.
`SeamSplit` records that the occurrence sites of the seam are the disjoint union of those of
two halves `Bs`, `Cs` (`B = N₁^{[-r₁,0)}`, `C = N₁^{[0,r₁)}`).  The equivalences
`leftEquiv`, `rightEquiv`, `glueEquiv` identify the region bases with `A × B × C`,
`B × C × D`, `A × B × C × D`; they are compatible with the partial traces (proved by
entry computations, `relabel_restriction_left/right`).

* `Source.glue_states`: agreeing (`SeamAgree`) Markov parents glue to `τ` on `M ∪ M'`
  with both marginals, `I(A:CD|B) = I(AB:D|C) = 0`, and `τ` = Petz recovery of `σ'` applied
  to `σ`.  `Source.glue_states_recovery`: the channel depends only on `σ'`.
* `boundary_gluing`: if moreover `σ`, `σ'` are consistent and `AdmittedBallsInOnePart`,
  `τ` is consistent on `M ∪ M'`.
* `Source.glue_states_rel`, `boundary_gluing_rel`: relative version, with an abstract
  system `Q` attached to `M` (adjoined to `A`); relative consistency is consistency of the
  `Q`-traced state; the recovery channel is the same for every `Q` and every state.
* `cmi_eq_zero_of_recovery`, `boundary_gluing_of_recovery`: Markov hypotheses are replaced
  by exact collar recovery channels (`ρ_{ABC} = (id_A ⊗ R_{B→BC})(ρ_{AB})`), which is the
  conclusion of `prop:collar-recovery` (`TameCollarReconstruction.exists_recovery_on_stateSet`
  supplies such a channel in the tame geometric setting).

The hypotheses `h : SeamSplit`, `hball : AdmittedBallsInOnePart` and the Markov / recovery
hypotheses are the geometric inputs; they are not derived here.
-/

noncomputable section

namespace ExtendibilityPaper.ImmersedConstraints

open ExtendibilityPaper ExtendibilityPaper.FiniteSystem ExtendibilityPaper.MarkovGluing
  ExtendibilityPaper.MarkovTensor Matrix

/-! ### Entry formulas for the type-level marginal channels -/

section Entries

variable {A B C D : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

theorem retainABC_val (τ : QState (A × B × C × D)) (a b c a' b' c') :
    (retainABCChannelTypes.mapState τ).val (a,b,c) (a',b',c') =
      ∑ d, τ.val (a,b,c,d) (a',b',c',d) := by
  simp only [retainABCChannelTypes, QChannel.mapState, QChannel.ancilla, idTensorMapLM_apply,
    idTensorMap_apply, bipartiteBlock_apply, discardRightChannel, partialTraceRightLM,
    LinearMap.coe_mk, AddHom.coe_mk, partialTraceRight_apply]

theorem discardLeft_val (τ : QState (A × (B × C × D))) (x x') :
    (discardLeftChannel.mapState τ).val x x' = ∑ a, τ.val (a,x) (a,x') := by
  change partialTraceLeft τ.val x x' = _
  simp [partialTraceLeft_apply]

theorem relabel_relabel_symm {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (e : X ≃ Y) (ρ : QState Y) : relabel e (relabel e.symm ρ) = ρ := by
  apply QState.ext
  ext i j
  simp

theorem relabel_injective {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (e : X ≃ Y) {ρ ρ' : QState X} (h : relabel e ρ = relabel e ρ') : ρ = ρ' := by
  have := congrArg (relabel e.symm) h
  have h1 : ∀ σ : QState X, relabel e.symm (relabel e σ) = σ := fun σ => by
    simpa using relabel_relabel_symm e.symm σ
  rwa [h1, h1] at this

end Entries


/-! ### Operator-level restriction formulas -/

theorem restriction_castSplit_left_op {Ω : Type*} [DecidableEq Ω]
    {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
    {S T U : Finset Ω} (h : S = T ∪ U)
    (hd : Disjoint T U) (hT : T ⊆ S) (X : Operator (Basis H S)) :
    (restriction hT).toLinearMap X =
      partialTraceRight ((QChannel.reindex (castSplit (H := H) h hd)).toLinearMap X) := by
  subst h
  exact restriction_union_left hd X
theorem restriction_castSplit_right_op {Ω : Type*} [DecidableEq Ω]
    {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
    {S T U : Finset Ω} (h : S = T ∪ U)
    (hd : Disjoint T U) (hU : U ⊆ S) (X : Operator (Basis H S)) :
    (restriction hU).toLinearMap X =
      partialTraceLeft ((QChannel.reindex (castSplit (H := H) h hd)).toLinearMap X) := by
  subst h
  exact restriction_union_right hd X

namespace Source

universe u v w
variable {E : Type u} [MetricSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) (M M' Bs Cs : Set P)

/-- `sites M' = sites(M ∩ M') ∪ sites(M' \ M)`. -/
theorem regionSites_eq_inter_union_sdiff :
    s.regionSites M' = s.regionSites (M ∩ M') ∪ s.regionSites (M' \ M) := by
  ext p; simp only [Finset.mem_union, mem_regionSites, Set.mem_sdiff, Set.mem_inter_iff]; tauto

theorem disjoint_regionSites_inter_sdiff :
    Disjoint (s.regionSites (M ∩ M')) (s.regionSites (M' \ M)) := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  simp only [mem_regionSites, Set.mem_sdiff, Set.mem_inter_iff] at hp hp'
  exact hp'.2 hp.1

/-- The seam collar `M ∩ M'` is split into two halves `Bs` (the half deeper inside `M`)
and `Cs`: their occurrence sites partition the seam sites. -/
structure SeamSplit : Prop where
  sites_eq : s.regionSites (M ∩ M') = s.regionSites Bs ∪ s.regionSites Cs
  disjoint : Disjoint (s.regionSites Bs) (s.regionSites Cs)

variable {s M M' Bs Cs}
variable (h : s.SeamSplit M M' Bs Cs)

/-- Tensor splitting of the seam into its two halves. -/
def seamEquiv : s.RegionBasis (M ∩ M') ≃ s.RegionBasis Bs × s.RegionBasis Cs :=
  castSplit (H := s.localBasis) h.sites_eq h.disjoint

/-- A state on `M` as a state on `A × B × C` with `A = M \ M'`. -/
def leftEquiv : s.RegionBasis M ≃ s.RegionBasis (M \ M') × s.RegionBasis Bs × s.RegionBasis Cs :=
  (castSplit (H := s.localBasis) (s.regionSites_eq_sdiff_union_inter M M')
      (s.disjoint_regionSites_sdiff_inter M M')).trans
    (Equiv.prodCongr (Equiv.refl _) (seamEquiv h))

/-- A state on `M'` as a state on `B × C × D` with `D = M' \ M`. -/
def rightEquiv : s.RegionBasis M' ≃ s.RegionBasis Bs × s.RegionBasis Cs × s.RegionBasis (M' \ M) :=
  (castSplit (H := s.localBasis) (s.regionSites_eq_inter_union_sdiff M M')
      (s.disjoint_regionSites_inter_sdiff M M')).trans
    ((Equiv.prodCongr (seamEquiv h) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

/-- A state on `M ∪ M'` as a state on `A × B × C × D`. -/
def glueEquiv : s.RegionBasis (M ∪ M') ≃
    s.RegionBasis (M \ M') × s.RegionBasis Bs × s.RegionBasis Cs × s.RegionBasis (M' \ M) :=
  (s.glueSplit M M').trans (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodCongr (seamEquiv h) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))

/-- The split of the glued basis as `M × (M' \ M)`. -/
abbrev glueL : s.RegionBasis (M ∪ M') ≃ s.RegionBasis M × s.RegionBasis (M' \ M) :=
  castSplit (H := s.localBasis) (s.regionSites_glue_eq_right M M')
    (s.disjoint_regionSites_sdiff_right M M')

/-- The split of the glued basis as `(M \ M') × M'`. -/
abbrev glueR : s.RegionBasis (M ∪ M') ≃ s.RegionBasis (M \ M') × s.RegionBasis M' :=
  castSplit (H := s.localBasis) (s.regionSites_glue_eq_left M M')
    (s.disjoint_regionSites_sdiff_left M M')

theorem glueEquiv_apply_left (g : s.RegionBasis (M ∪ M')) :
    glueEquiv h g = ((leftEquiv h (glueL g).1).1, (leftEquiv h (glueL g).1).2.1,
      (leftEquiv h (glueL g).1).2.2, (glueL g).2) := rfl

theorem glueEquiv_apply_right (g : s.RegionBasis (M ∪ M')) :
    glueEquiv h g = ((glueR g).1, rightEquiv h (glueR g).2) := rfl

theorem glueEquiv_symm_left (x : s.RegionBasis M) (d : s.RegionBasis (M' \ M)) :
    (glueEquiv h).symm ((leftEquiv h x).1, (leftEquiv h x).2.1, (leftEquiv h x).2.2, d) =
      (glueL (s := s) (M := M) (M' := M')).symm (x, d) := by
  rw [Equiv.symm_apply_eq, glueEquiv_apply_left]
  simp

theorem glueEquiv_symm_right (a : s.RegionBasis (M \ M')) (y : s.RegionBasis M') :
    (glueEquiv h).symm (a, rightEquiv h y) =
      (glueR (s := s) (M := M) (M' := M')).symm (a, y) := by
  rw [Equiv.symm_apply_eq, glueEquiv_apply_right]
  simp

theorem leftEquiv_symm (a : s.RegionBasis (M \ M')) (b : s.RegionBasis Bs) (c : s.RegionBasis Cs) :
    (leftEquiv h).symm (a, b, c) =
      (castSplit (H := s.localBasis) (s.regionSites_eq_sdiff_union_inter M M')
        (s.disjoint_regionSites_sdiff_inter M M')).symm (a, (seamEquiv h).symm (b, c)) := rfl

theorem rightEquiv_symm (b : s.RegionBasis Bs) (c : s.RegionBasis Cs)
    (d : s.RegionBasis (M' \ M)) :
    (rightEquiv h).symm (b, c, d) =
      (castSplit (H := s.localBasis) (s.regionSites_eq_inter_union_sdiff M M')
        (s.disjoint_regionSites_inter_sdiff M M')).symm ((seamEquiv h).symm (b, c), d) := rfl

theorem restriction_eq_restrictState {V W : Set P} (hVW : V ⊆ W) (ρ : s.RegionState W) :
    (s.restriction hVW).mapState ρ =
      restrictState (H := s.localBasis) (s.regionSites_mono hVW) ρ := by
  simp only [Source.restriction, restrictState]

/-- Marginal of the left parent on the seam. -/
theorem marginalBC_leftEquiv (σ : s.RegionState M) :
    marginalBC (relabel (leftEquiv h) σ) =
      relabel (seamEquiv h)
        ((s.restriction (Set.inter_subset_left : M ∩ M' ⊆ M)).mapState σ) := by
  rw [restriction_eq_restrictState,
    restrictState_castSplit_right (H := s.localBasis) (s.regionSites_eq_sdiff_union_inter M M')
      (s.disjoint_regionSites_sdiff_inter M M')]
  apply QState.ext
  ext ⟨b, c⟩ ⟨b', c'⟩
  rw [marginalBC_val]
  change (∑ a, σ.val ((leftEquiv h).symm (a, b, c)) ((leftEquiv h).symm (a, b', c'))) =
    (QChannel.traceLeft _ _).toLinearMap _ _ _
  rw [QChannel.traceLeft_apply]
  simp only [partialTraceLeft_apply, leftEquiv_symm]
  rfl

theorem marginalAB_rightEquiv (σ' : s.RegionState M') :
    marginalAB (relabel (rightEquiv h) σ') =
      relabel (seamEquiv h)
        ((s.restriction (Set.inter_subset_right : M ∩ M' ⊆ M')).mapState σ') := by
  rw [restriction_eq_restrictState,
    restrictState_castSplit_left (H := s.localBasis) (s.regionSites_eq_inter_union_sdiff M M')
      (s.disjoint_regionSites_inter_sdiff M M')]
  apply QState.ext
  ext ⟨b, c⟩ ⟨b', c'⟩
  rw [marginalAB_val]
  change (∑ d, σ'.val ((rightEquiv h).symm (b, c, d)) ((rightEquiv h).symm (b', c', d))) =
    (QChannel.traceRight _ _).toLinearMap _ _ _
  simp only [rightEquiv_symm]
  rfl

theorem relabel_restriction_left (τ : s.RegionState (M ∪ M')) :
    relabel (leftEquiv h) ((s.restriction (Set.subset_union_left : M ⊆ M ∪ M')).mapState τ) =
      retainABCChannelTypes.mapState (relabel (glueEquiv h) τ) := by
  rw [restriction_glue_left]
  apply QState.ext
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  rw [retainABC_val]
  simp only [relabel_val, Matrix.submatrix_apply]
  change _ = ∑ d, τ.val ((glueEquiv h).symm (a, b, c, d)) ((glueEquiv h).symm (a', b', c', d))
  have key : ∀ d, (glueEquiv h).symm (a, b, c, d) =
      (glueL (s := s) (M := M) (M' := M')).symm ((leftEquiv h).symm (a, b, c), d) := by
    intro d
    simpa using glueEquiv_symm_left h ((leftEquiv h).symm (a, b, c)) d
  have key' : ∀ d, (glueEquiv h).symm (a', b', c', d) =
      (glueL (s := s) (M := M) (M' := M')).symm ((leftEquiv h).symm (a', b', c'), d) := by
    intro d
    simpa using glueEquiv_symm_left h ((leftEquiv h).symm (a', b', c')) d
  simp only [key, key']
  rfl

theorem relabel_restriction_right (τ : s.RegionState (M ∪ M')) :
    relabel (rightEquiv h) ((s.restriction (Set.subset_union_right : M' ⊆ M ∪ M')).mapState τ) =
      discardLeftChannel.mapState (relabel (glueEquiv h) τ) := by
  rw [restriction_glue_right]
  apply QState.ext
  ext ⟨b, c, d⟩ ⟨b', c', d'⟩
  rw [discardLeft_val]
  simp only [relabel_val, Matrix.submatrix_apply]
  change (QChannel.traceLeft _ _).toLinearMap _ _ _ = ∑ a, τ.val ((glueEquiv h).symm (a, b, c, d))
    ((glueEquiv h).symm (a, b', c', d'))
  rw [QChannel.traceLeft_apply]
  simp only [partialTraceLeft_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have k1 := glueEquiv_symm_right h a ((rightEquiv h).symm (b, c, d))
  have k2 := glueEquiv_symm_right h a ((rightEquiv h).symm (b', c', d'))
  simp only [Equiv.apply_symm_apply] at k1 k2
  rw [k1, k2]
  rfl

/-- The two parents of a gluing agree on the seam iff the `BC` marginal of the left
parent equals the `BC` marginal of the right parent. -/
theorem overlap_of_seamAgree {σ : s.RegionState M} {σ' : s.RegionState M'}
    (hag : s.SeamAgree M M' σ σ') :
    (marginalBC (relabel (leftEquiv h) σ)).val = (marginalAB (relabel (rightEquiv h) σ')).val := by
  rw [marginalBC_leftEquiv, marginalAB_rightEquiv]
  have := hag
  unfold SeamAgree at this
  rw [this]

/-- **Boundary gluing, state level** (`thm:boundary_gluing`, existence of `τ` and the
recovery representation; `lem:merging_lemma` applied to `A = M \ M'`, seam halves `B`, `C`,
`D = M' \ M`).  `σ` on `M` and `σ'` on `M'` agree on the seam and are Markov across it:
`I(A:C|B)_σ = 0` and `I(B:D|C)_{σ'} = 0`.  Then there is `τ` on `M ∪ M'` restricting to
`σ` and `σ'`, with `I(A:CD|B)_τ = I(AB:D|C)_τ = 0`, and `τ` is obtained from `σ` by
the Petz recovery channel `C → C D` of `σ'` alone. -/
theorem glue_states (σ : s.RegionState M) (σ' : s.RegionState M')
    (hag : s.SeamAgree M M' σ σ')
    (hσ : conditionalMutualInfo (relabel (leftEquiv h) σ) = 0)
    (hσ' : conditionalMutualInfo (relabel (rightEquiv h) σ') = 0) :
    ∃ τ : s.RegionState (M ∪ M'),
      (s.restriction (Set.subset_union_left : M ⊆ M ∪ M')).mapState τ = σ ∧
      (s.restriction (Set.subset_union_right : M' ⊆ M ∪ M')).mapState τ = σ' ∧
      conditionalMutualInfo (relabel (glueEquiv h) τ) = 0 ∧
      conditionalMutualInfo (groupLeft (relabel (glueEquiv h) τ)) = 0 ∧
      relabel (glueEquiv h) τ =
        gluedStateTypes (rightRecovery (relabel (rightEquiv h) σ')) (relabel (leftEquiv h) σ) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := gluing_petz (relabel (leftEquiv h) σ) (relabel (rightEquiv h) σ')
    (overlap_of_seamAgree h hag) hσ hσ'
  generalize gluedStateTypes (rightRecovery (relabel (rightEquiv h) σ')) (relabel (leftEquiv h) σ)
    = τt at h1 h2 h3 h4 ⊢
  refine ⟨relabel (glueEquiv h).symm τt, ?_, ?_, ?_, ?_, ?_⟩
  · apply relabel_injective (leftEquiv h)
    rw [relabel_restriction_left, relabel_relabel_symm]
    exact h1
  · apply relabel_injective (rightEquiv h)
    rw [relabel_restriction_right, relabel_relabel_symm]
    exact h2
  · rw [relabel_relabel_symm]; exact h3
  · rw [relabel_relabel_symm]; exact h4
  · rw [relabel_relabel_symm]

/-- The recovery channel `Φ : C → C D` is chosen from the right parent `σ'` alone, and
works for every left parent `σ` agreeing with `σ'` on the seam and Markov across it. -/
theorem glue_states_recovery (σ' : s.RegionState M')
    (hσ' : conditionalMutualInfo (relabel (rightEquiv h) σ') = 0) :
    ∃ Φ : QChannel (s.RegionBasis Cs) (s.RegionBasis Cs × s.RegionBasis (M' \ M)),
      ∀ σ : s.RegionState M, s.SeamAgree M M' σ σ' →
        conditionalMutualInfo (relabel (leftEquiv h) σ) = 0 →
        ∃ τ : s.RegionState (M ∪ M'),
          relabel (glueEquiv h) τ = gluedStateTypes Φ (relabel (leftEquiv h) σ) ∧
          (s.restriction (Set.subset_union_left : M ⊆ M ∪ M')).mapState τ = σ ∧
          (s.restriction (Set.subset_union_right : M' ⊆ M ∪ M')).mapState τ = σ' ∧
          conditionalMutualInfo (relabel (glueEquiv h) τ) = 0 ∧
          conditionalMutualInfo (groupLeft (relabel (glueEquiv h) τ)) = 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_uniform_markov_gluing_channel_cmi (relabel (rightEquiv h) σ') hσ'
  refine ⟨Φ, fun σ hag hσ => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hΦ (s.RegionBasis (M \ M')) (relabel (leftEquiv h) σ)
    (overlap_of_seamAgree h hag) hσ
  refine ⟨relabel (glueEquiv h).symm (gluedStateTypes Φ (relabel (leftEquiv h) σ)),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [relabel_relabel_symm]
  · apply relabel_injective (leftEquiv h)
    rw [relabel_restriction_left, relabel_relabel_symm]
    exact h1
  · apply relabel_injective (rightEquiv h)
    rw [relabel_restriction_right, relabel_relabel_symm]
    exact h2
  · rw [relabel_relabel_symm]; exact h3
  · rw [relabel_relabel_symm]; exact h4

/-! ### Relative version: an abstract system `Q` adjoined to `M` -/

section Relative

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000

universe q
variable (Q : Type q) [Fintype Q] [DecidableEq Q]

/-- `Q × M` as `(Q × A) × B × C`: the abstract system is adjoined to `A`. -/
def leftEquivAnc : Q × s.RegionBasis M ≃
    (Q × s.RegionBasis (M \ M')) × s.RegionBasis Bs × s.RegionBasis Cs :=
  (Equiv.prodCongr (Equiv.refl Q) (leftEquiv h)).trans (Equiv.prodAssoc _ _ _).symm

/-- `Q × (M ∪ M')` as `(Q × A) × B × C × D`. -/
def glueEquivAnc : Q × s.RegionBasis (M ∪ M') ≃
    (Q × s.RegionBasis (M \ M')) × s.RegionBasis Bs × s.RegionBasis Cs ×
      s.RegionBasis (M' \ M) :=
  (Equiv.prodCongr (Equiv.refl Q) (glueEquiv h)).trans (Equiv.prodAssoc _ _ _).symm

theorem restriction_left_apply (X : Operator (s.RegionBasis (M ∪ M')))
    (x x' : s.RegionBasis M) :
    (s.restriction (Set.subset_union_left : M ⊆ M ∪ M')).toLinearMap X x x' =
      ∑ y, X ((glueL (s := s) (M := M) (M' := M')).symm (x, y))
        ((glueL (s := s) (M := M) (M' := M')).symm (x', y)) := by
  change (_root_.ExtendibilityPaper.FiniteSystem.restriction (s.regionSites_mono (Set.subset_union_left : M ⊆ M ∪ M'))).toLinearMap X x x' = _
  rw [restriction_castSplit_left_op (H := s.localBasis) (s.regionSites_glue_eq_right M M')
    (s.disjoint_regionSites_sdiff_right M M')]
  simp [partialTraceRight_apply, QChannel.reindex, equivReindexMap,
    Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply]


theorem relabel_restriction_left_anc (τ : QState (Q × s.RegionBasis (M ∪ M'))) :
    relabel (leftEquivAnc h Q)
        ((QChannel.ancilla Q (s.restriction (Set.subset_union_left : M ⊆ M ∪ M'))).mapState τ) =
      (retainABCChannelTypes (A := Q × s.RegionBasis (M \ M')) (B := s.RegionBasis Bs)
        (C := s.RegionBasis Cs) (D := s.RegionBasis (M' \ M))).mapState
        (relabel (glueEquivAnc h Q) τ) := by
  apply QState.ext
  ext ⟨⟨u, a⟩, b, c⟩ ⟨⟨u', a'⟩, b', c'⟩
  rw [retainABC_val]
  simp only [relabel_val, Matrix.submatrix_apply]
  have e1 : (leftEquivAnc h Q).symm ((u, a), b, c) = (u, (leftEquiv h).symm (a, b, c)) := rfl
  have e2 : (leftEquivAnc h Q).symm ((u', a'), b', c') =
      (u', (leftEquiv h).symm (a', b', c')) := rfl
  have e3 : ∀ d, (glueEquivAnc h Q).symm ((u, a), b, c, d) = (u, (glueEquiv h).symm (a, b, c, d)) :=
    fun _ => rfl
  have e4 : ∀ d, (glueEquivAnc h Q).symm ((u', a'), b', c', d) =
      (u', (glueEquiv h).symm (a', b', c', d)) := fun _ => rfl
  rw [e1, e2]
  simp only [e3, e4]
  have := restriction_left_apply (s := s) (M := M) (M' := M') (bipartiteBlock τ.val u u')
    ((leftEquiv h).symm (a, b, c)) ((leftEquiv h).symm (a', b', c'))
  refine this.trans ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  have key : ∀ (a b c) , (glueEquiv h).symm (a, b, c, d) =
      (glueL (s := s) (M := M) (M' := M')).symm ((leftEquiv h).symm (a, b, c), d) := by
    intro a b c
    simpa using glueEquiv_symm_left h ((leftEquiv h).symm (a, b, c)) d
  rw [key, key]
  rfl

/-- The abstract system `Q` is traced out. -/
abbrev ptQ {X : Type*} [Fintype X] [DecidableEq X] (τ : QState (Q × X)) : QState X :=
  (QChannel.traceLeft Q X).mapState τ

theorem ptQ_val {X : Type*} [Fintype X] [DecidableEq X] (τ : QState (Q × X)) (x x' : X) :
    (ptQ Q τ).val x x' = ∑ u, τ.val (u, x) (u, x') := by
  change (QChannel.traceLeft Q X).toLinearMap τ.val x x' = _
  rw [QChannel.traceLeft_apply]
  simp [partialTraceLeft_apply]

theorem ptQ_ancilla {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Φ : QChannel X Y) (τ : QState (Q × X)) :
    ptQ Q ((Φ.ancilla Q).mapState τ) = Φ.mapState (ptQ Q τ) := by
  apply QState.ext
  ext y y'
  rw [ptQ_val]
  have hsum : (ptQ Q τ).val = ∑ u, bipartiteBlock τ.val u u := by
    ext i j
    rw [ptQ_val]
    simp [Matrix.sum_apply]
  change _ = Φ.toLinearMap (ptQ Q τ).val y y'
  rw [hsum, map_sum, Matrix.sum_apply]
  simp [QChannel.mapState, QChannel.ancilla]

theorem marginalBC_leftEquivAnc (σ : QState (Q × s.RegionBasis M)) :
    (marginalBC (relabel (leftEquivAnc h Q) σ)).val =
      (marginalBC (relabel (leftEquiv h) (ptQ Q σ))).val := by
  ext ⟨b, c⟩ ⟨b', c'⟩
  rw [marginalBC_val, marginalBC_val]
  simp only [partialTraceLeft_apply, relabel_val, Matrix.submatrix_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ptQ_val]
  rfl

theorem discardLeft_glueEquivAnc (τ : QState (Q × s.RegionBasis (M ∪ M'))) :
    (discardLeftChannel (A := Q × s.RegionBasis (M \ M'))
      (B := s.RegionBasis Bs × s.RegionBasis Cs × s.RegionBasis (M' \ M))).mapState
        (relabel (glueEquivAnc h Q) τ) =
      discardLeftChannel.mapState (relabel (glueEquiv h) (ptQ Q τ)) := by
  apply QState.ext
  ext x x'
  rw [discardLeft_val, discardLeft_val]
  simp only [relabel_val, Matrix.submatrix_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ptQ_val]
  rfl

theorem retainABC_glueEquiv_ptQ (τ : QState (Q × s.RegionBasis (M ∪ M')))
    (σ : QState (Q × s.RegionBasis M))
    (hret : (retainABCChannelTypes (A := Q × s.RegionBasis (M \ M')) (B := s.RegionBasis Bs)
        (C := s.RegionBasis Cs) (D := s.RegionBasis (M' \ M))).mapState
          (relabel (glueEquivAnc h Q) τ) = relabel (leftEquivAnc h Q) σ) :
    retainABCChannelTypes.mapState (relabel (glueEquiv h) (ptQ Q τ)) =
      relabel (leftEquiv h) (ptQ Q σ) := by
  apply QState.ext
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  rw [retainABC_val]
  simp only [relabel_val, Matrix.submatrix_apply, ptQ_val]
  have key := fun u => congrArg (fun X : QState _ => X.val ((u, a), b, c) ((u, a'), b', c')) hret
  simp only [retainABC_val, relabel_val, Matrix.submatrix_apply] at key
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact (key u).symm ▸ rfl

/-- **Relative boundary gluing, state level** (`cor:boundary_gluing_rel`).  The abstract
system `Q` (the manuscript's `P`) is attached to `M` and adjoined to `A`.  The channel
`Φ : C → C D` depends on `σ'` alone (it is chosen before `Q`, and before the state on
`Q × M`), and for every compatible `σ` on `Q × M` the state
`τ = (id_{Q A B} ⊗ Φ)[σ]` on `Q × (M ∪ M')` restricts to `σ` (retaining `Q`) and to `σ'`,
with `I(QA:CD|B)_τ = I(QAB:D|C)_τ = 0`.  Compatibility: the seam marginal of the
`Q`-traced `σ` equals that of `σ'`, and `σ` is Markov across the seam with `Q` adjoined
to the exterior `A`. -/
theorem glue_states_rel (σ' : s.RegionState M')
    (hσ' : conditionalMutualInfo (relabel (rightEquiv h) σ') = 0) :
    ∃ Φ : QChannel (s.RegionBasis Cs) (s.RegionBasis Cs × s.RegionBasis (M' \ M)),
      ∀ (Q : Type q) [Fintype Q] [DecidableEq Q] (σ : QState (Q × s.RegionBasis M)),
        s.SeamAgree M M' (ptQ Q σ) σ' →
        conditionalMutualInfo (relabel (leftEquivAnc h Q) σ) = 0 →
        ∃ τ : QState (Q × s.RegionBasis (M ∪ M')),
          relabel (glueEquivAnc h Q) τ = gluedStateTypes Φ (relabel (leftEquivAnc h Q) σ) ∧
          (QChannel.ancilla Q
            (s.restriction (Set.subset_union_left : M ⊆ M ∪ M'))).mapState τ = σ ∧
          (s.restriction (Set.subset_union_right : M' ⊆ M ∪ M')).mapState (ptQ Q τ) = σ' ∧
          conditionalMutualInfo (relabel (glueEquivAnc h Q) τ) = 0 ∧
          conditionalMutualInfo (groupLeft (relabel (glueEquivAnc h Q) τ)) = 0 := by
  obtain ⟨Φ, hΦ⟩ := boundary_gluing_core_rel (relabel (rightEquiv h) σ') hσ'
  refine ⟨Φ, fun Q _ _ σ hag hσ => ?_⟩
  have hov : (marginalBC (relabel (leftEquivAnc h Q) σ)).val =
      (marginalAB (relabel (rightEquiv h) σ')).val := by
    rw [marginalBC_leftEquivAnc]
    exact overlap_of_seamAgree h hag
  obtain ⟨h1, h2, h3, h4⟩ := hΦ Q (s.RegionBasis (M \ M')) (relabel (leftEquivAnc h Q) σ) hov hσ
  refine ⟨relabel (glueEquivAnc h Q).symm (gluedStateTypes Φ (relabel (leftEquivAnc h Q) σ)),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [relabel_relabel_symm]
  · apply relabel_injective (leftEquivAnc h Q)
    rw [relabel_restriction_left_anc, relabel_relabel_symm]
    exact h1
  · apply relabel_injective (rightEquiv h)
    rw [relabel_restriction_right, ← discardLeft_glueEquivAnc, relabel_relabel_symm]
    exact h2
  · rw [relabel_relabel_symm]; exact h3
  · rw [relabel_relabel_symm]; exact h4

/-- The `M`-marginal of the glued relative state, with `Q` traced out, is the `Q`-traced
left parent; consequently consistency is inherited from the parents. -/
theorem restriction_ptQ_glue_left (τ : QState (Q × s.RegionBasis (M ∪ M')))
    (σ : QState (Q × s.RegionBasis M))
    (hres : (QChannel.ancilla Q
      (s.restriction (Set.subset_union_left : M ⊆ M ∪ M'))).mapState τ = σ) :
    (s.restriction (Set.subset_union_left : M ⊆ M ∪ M')).mapState (ptQ Q τ) = ptQ Q σ := by
  rw [← hres, ptQ_ancilla]

end Relative

end Source

/-! ### Information-convex gluing -/

section IC

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000

universe u v w q

variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable {s : Source H P} {U : Set E} {R r : ℝ} {M M' Bs Cs : Set P}

/-- **Boundary gluing** (`thm:boundary_gluing`), in the ambient-source encoding.
`M`, `M'` are the two extended regions (`M = A ∪ B ∪ C`, `M' = B ∪ C ∪ D`, whose
intersection is the seam collar `B ∪ C`), `σ`, `σ'` consistent states on them which agree
on the seam and are Markov across it (these Markov hypotheses are discharged from the
collar recovery property in `boundary_gluing_of_recovery`).  If every admitted ball
section of `M ∪ M'` lies in `M` or in `M'`, the glued state `τ` is consistent on `M ∪ M'`,
restricts to `σ`, `σ'`, has both enlarged CMIs zero, and is the recovery of `σ` through
the Petz channel of `σ'`. -/
theorem boundary_gluing (h : s.SeamSplit M M' Bs Cs) (data : BallDataOn H U R) (hr : r ≤ R)
    (hball : AdmittedBallsInOnePart s U R r M M')
    (σ : s.RegionState M) (σ' : s.RegionState M')
    (hσc : IsConsistentOn s data M r hr σ) (hσc' : IsConsistentOn s data M' r hr σ')
    (hag : s.SeamAgree M M' σ σ')
    (hσ : conditionalMutualInfo (relabel (Source.leftEquiv h) σ) = 0)
    (hσ' : conditionalMutualInfo (relabel (Source.rightEquiv h) σ') = 0) :
    ∃ τ : s.RegionState (M ∪ M'),
      IsConsistentOn s data (M ∪ M') r hr τ ∧
      (s.restriction (Set.subset_union_left : M ⊆ M ∪ M')).mapState τ = σ ∧
      (s.restriction (Set.subset_union_right : M' ⊆ M ∪ M')).mapState τ = σ' ∧
      conditionalMutualInfo (relabel (Source.glueEquiv h) τ) = 0 ∧
      conditionalMutualInfo (groupLeft (relabel (Source.glueEquiv h) τ)) = 0 ∧
      relabel (Source.glueEquiv h) τ =
        gluedStateTypes (rightRecovery (relabel (Source.rightEquiv h) σ'))
          (relabel (Source.leftEquiv h) σ) := by
  obtain ⟨τ, h1, h2, h3, h4, h5⟩ := Source.glue_states h σ σ' hag hσ hσ'
  refine ⟨τ, (isConsistentOn_union_iff s data M M' hr hball τ).mpr ?_, h1, h2, h3, h4, h5⟩
  rw [h1, h2]
  exact ⟨hσc, hσc'⟩

/-- Uniform form of `boundary_gluing`: the recovery channel `Φ : C → C D` is chosen from
`σ'` alone (`Φ'` for the other direction is the same statement with the roles swapped). -/
theorem boundary_gluing_recovery (h : s.SeamSplit M M' Bs Cs) (data : BallDataOn H U R)
    (hr : r ≤ R) (hball : AdmittedBallsInOnePart s U R r M M')
    (σ' : s.RegionState M') (hσc' : IsConsistentOn s data M' r hr σ')
    (hσ' : conditionalMutualInfo (relabel (Source.rightEquiv h) σ') = 0) :
    ∃ Φ : QChannel (s.RegionBasis Cs) (s.RegionBasis Cs × s.RegionBasis (M' \ M)),
      ∀ σ : s.RegionState M, IsConsistentOn s data M r hr σ → s.SeamAgree M M' σ σ' →
        conditionalMutualInfo (relabel (Source.leftEquiv h) σ) = 0 →
        ∃ τ : s.RegionState (M ∪ M'),
          IsConsistentOn s data (M ∪ M') r hr τ ∧
          relabel (Source.glueEquiv h) τ =
            gluedStateTypes Φ (relabel (Source.leftEquiv h) σ) ∧
          (s.restriction (Set.subset_union_left : M ⊆ M ∪ M')).mapState τ = σ ∧
          (s.restriction (Set.subset_union_right : M' ⊆ M ∪ M')).mapState τ = σ' ∧
          conditionalMutualInfo (relabel (Source.glueEquiv h) τ) = 0 ∧
          conditionalMutualInfo (groupLeft (relabel (Source.glueEquiv h) τ)) = 0 := by
  obtain ⟨Φ, hΦ⟩ := Source.glue_states_recovery h σ' hσ'
  refine ⟨Φ, fun σ hσc hag hσ => ?_⟩
  obtain ⟨τ, h0, h1, h2, h3, h4⟩ := hΦ σ hag hσ
  refine ⟨τ, (isConsistentOn_union_iff s data M M' hr hball τ).mpr ?_, h0, h1, h2, h3, h4⟩
  rw [h1, h2]
  exact ⟨hσc, hσc'⟩

/-- **Relative boundary gluing** (`cor:boundary_gluing_rel`).  An abstract system `Q`
(the manuscript's `P`) is attached to `M`; relative consistency of a state on `Q × M` means
consistency of the `Q`-traced state (the ball constraints see only `M`).  The recovery
channel `Φ` depends only on `σ'`, and `τ = (id ⊗ Φ)[σ]` is relatively consistent on
`M ∪ M'`, restricts to `σ` on `Q × M` and to `σ'` on `M'`. -/
theorem boundary_gluing_rel (h : s.SeamSplit M M' Bs Cs) (data : BallDataOn H U R)
    (hr : r ≤ R) (hball : AdmittedBallsInOnePart s U R r M M')
    (σ' : s.RegionState M') (hσc' : IsConsistentOn s data M' r hr σ')
    (hσ' : conditionalMutualInfo (relabel (Source.rightEquiv h) σ') = 0) :
    ∃ Φ : QChannel (s.RegionBasis Cs) (s.RegionBasis Cs × s.RegionBasis (M' \ M)),
      ∀ (Q : Type q) [Fintype Q] [DecidableEq Q] (σ : QState (Q × s.RegionBasis M)),
        IsConsistentOn s data M r hr (Source.ptQ Q σ) →
        s.SeamAgree M M' (Source.ptQ Q σ) σ' →
        conditionalMutualInfo (relabel (Source.leftEquivAnc h Q) σ) = 0 →
        ∃ τ : QState (Q × s.RegionBasis (M ∪ M')),
          IsConsistentOn s data (M ∪ M') r hr (Source.ptQ Q τ) ∧
          relabel (Source.glueEquivAnc h Q) τ =
            gluedStateTypes Φ (relabel (Source.leftEquivAnc h Q) σ) ∧
          (QChannel.ancilla Q
            (s.restriction (Set.subset_union_left : M ⊆ M ∪ M'))).mapState τ = σ ∧
          (s.restriction (Set.subset_union_right : M' ⊆ M ∪ M')).mapState (Source.ptQ Q τ) = σ' ∧
          conditionalMutualInfo (relabel (Source.glueEquivAnc h Q) τ) = 0 ∧
          conditionalMutualInfo (groupLeft (relabel (Source.glueEquivAnc h Q) τ)) = 0 := by
  obtain ⟨Φ, hΦ⟩ := Source.glue_states_rel h σ' hσ'
  refine ⟨Φ, fun Q _ _ σ hσc hag hσ => ?_⟩
  obtain ⟨τ, h0, h1, h2, h3, h4⟩ := hΦ Q σ hag hσ
  refine ⟨τ, (isConsistentOn_union_iff s data M M' hr hball (Source.ptQ Q τ)).mpr ?_,
    h0, h1, h2, h3, h4⟩
  rw [Source.restriction_ptQ_glue_left Q τ σ h1, h2]
  exact ⟨hσc, hσc'⟩

/-! ### Discharging the Markov hypotheses by recovery -/

/-- Exact recovery of a tripartite state from its `AB` marginal by a channel on `B`
forces `I(A:C|B) = 0` (the converse direction of Petz's theorem; no invertibility). -/
theorem cmi_eq_zero_of_recovery {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] (ρ : QState (A × B × C))
    (R : QChannel B (B × C))
    (hrec : idTensorMapLM R.toLinearMap (partialTraceRight (groupLeft ρ).val) = ρ.val) :
    conditionalMutualInfo ρ = 0 :=
  (conditionalMutualInfo_eq_zero_iff ρ).mpr
    ((isMarkov_iff_exists_right_recovery ρ).mpr ⟨R, by simpa using hrec⟩)

/-- **Boundary gluing with the Markov hypotheses replaced by collar recovery**: the
parents are assumed to be recovered across the seam, i.e. `σ|_{A∪B∪C}` is reconstructed from
`σ|_{A∪B}` by a channel on `B` and `σ'` from its `B∪C` marginal by a channel on `C`
(this is exactly what `prop:collar-recovery` supplies for consistent states, see the
module docstring). -/
theorem boundary_gluing_of_recovery (h : s.SeamSplit M M' Bs Cs) (data : BallDataOn H U R)
    (hr : r ≤ R) (hball : AdmittedBallsInOnePart s U R r M M')
    (σ : s.RegionState M) (σ' : s.RegionState M')
    (hσc : IsConsistentOn s data M r hr σ) (hσc' : IsConsistentOn s data M' r hr σ')
    (hag : s.SeamAgree M M' σ σ')
    (RL : QChannel (s.RegionBasis Bs) (s.RegionBasis Bs × s.RegionBasis Cs))
    (hRL : idTensorMapLM RL.toLinearMap
      (partialTraceRight (groupLeft (relabel (Source.leftEquiv h) σ)).val) =
        (relabel (Source.leftEquiv h) σ).val)
    (RR : QChannel (s.RegionBasis Cs) (s.RegionBasis Cs × s.RegionBasis (M' \ M)))
    (hRR : idTensorMapLM RR.toLinearMap
      (partialTraceRight (groupLeft (relabel (Source.rightEquiv h) σ')).val) =
        (relabel (Source.rightEquiv h) σ').val) :
    ∃ τ : s.RegionState (M ∪ M'),
      IsConsistentOn s data (M ∪ M') r hr τ ∧
      (s.restriction (Set.subset_union_left : M ⊆ M ∪ M')).mapState τ = σ ∧
      (s.restriction (Set.subset_union_right : M' ⊆ M ∪ M')).mapState τ = σ' ∧
      conditionalMutualInfo (relabel (Source.glueEquiv h) τ) = 0 ∧
      conditionalMutualInfo (groupLeft (relabel (Source.glueEquiv h) τ)) = 0 :=
  let ⟨τ, a, b, c, d, e, _⟩ := boundary_gluing h data hr hball σ σ' hσc hσc' hag
    (cmi_eq_zero_of_recovery _ RL hRL) (cmi_eq_zero_of_recovery _ RR hRR)
  ⟨τ, a, b, c, d, e⟩

end IC

end ExtendibilityPaper.ImmersedConstraints

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.Source.glue_states,
      ``ExtendibilityPaper.ImmersedConstraints.Source.glue_states_recovery,
      ``ExtendibilityPaper.ImmersedConstraints.Source.glue_states_rel,
      ``ExtendibilityPaper.ImmersedConstraints.boundary_gluing,
      ``ExtendibilityPaper.ImmersedConstraints.boundary_gluing_recovery,
      ``ExtendibilityPaper.ImmersedConstraints.boundary_gluing_rel,
      ``ExtendibilityPaper.ImmersedConstraints.cmi_eq_zero_of_recovery,
      ``ExtendibilityPaper.ImmersedConstraints.boundary_gluing_of_recovery] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
