import ExtendibilityPaper.Quantum.CircuitInvarianceFinite
import ExtendibilityPaper.Quantum.LocalPurifiability
import ExtendibilityPaper.MainManuscriptLargeScale
import Lean.Util.CollectAxioms

/-!
# Gates on disjoint supports, the `BC`-marginal bridge, and circuit invariance of
# extendible global states

Manuscript references (labels in `main.tex`):
`thm:circuit-invariance` / `thm:circuit-invariance-A0` (finite versions, in
`Quantum/CircuitInvarianceFinite.lean`), `thm:circuit-invariance-global`
and `cor:circ-invariant-class`; the larger-scale ingredient is
`thm:extend-A1'` (T10), formalized as `ManuscriptLargeScale.larger_micro_ratio_bound`.

Contents.

1. `gateChannel_comm_of_disjoint`: channels extended by the identity on disjoint site sets
   commute as channels on `V` (proved from an entrywise formula `gateChannel_entry`);
   `Gate.apply_comm_of_disjoint`; `Layer.ofDisjoint`: a list of gates with pairwise disjoint
   supports is a `Layer`.
2. `purifiableOn_iff_locallyPurifiable`: the finite-region notion `PurifiableOn B C h V σ`
   is equivalent to the type-level `LocallyPurifiable` (`Quantum/LocalPurifiability.lean`)
   of the `BC` marginal `pairState h hBC σ` on `Basis H B × Basis H C`.
3. Circuits on infinite systems.  `GlobalGate`/`GlobalLayer` (possibly infinite layers of
   finitely supported gates with pairwise disjoint supports); `GlobalLayer.restrict V` is the
   finite `Layer` of the gates lying inside `V`; `IsCircuitImage lc c g g'` says that `g'` is
   the image of the global state `g` under the finite-depth circuit `c`: every marginal `X` of
   `g'` is the `X`-marginal of the circuit run on `g|_V` for (any) finite `V ⊇ X^{+ℓ}`.
   `circuitImage` constructs this image (`evolve_marginal` is the locality/consistency lemma)
   and `IsCircuitImage.unique` shows it is unique.
4. `circuit_invariance_geometric` (one geometric configuration on a finite source, from
   `circuit_invariance`), `circuit_invariance_globalSource` (a dominating family `Γ'` over
   `Γ`), the half-Lipschitz domination `circuit_data` for the manuscript family `Λ(a, R)`,
   and the combination with T10: `circuit_invariance_global` (`thm:circuit-invariance-global`)
   and `circuit_invariant_class` (`cor:circ-invariant-class`).
5. `WindowCircuit.invariance_at_scales`: the same theorem for finite-window layers of
   commuting gates whose supports may overlap. `SectionSeven/CommutingImage.lean` derives
   `CommutingCircuit.invariance` from it.
-/

set_option warn.classDefReducibility false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open Matrix

namespace ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance

open FiniteSystem

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {S T V : Finset Ω}

/-! ### Entrywise description of a gate -/

/-- The `S`-coordinates of a configuration on `V ⊇ S`. -/
def siteRestrict (h : S ⊆ V) (x : Basis H V) : Basis H S := fun i => x ⟨i.1, h i.2⟩

/-- Replace the `S`-coordinates of `x` by `a`. -/
def siteUpdate (a : Basis H S) (x : Basis H V) : Basis H V :=
  fun i => if hi : i.1 ∈ S then a ⟨i.1, hi⟩ else x i

omit [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] in
def uniqueBasis_of_subset {s t : Finset Ω} (hst : s ⊆ t) : Unique (Basis H (s \ t)) := by
  haveI : IsEmpty ↥(s \ t) :=
    ⟨fun i => (Finset.mem_sdiff.1 i.2).2 (hst (Finset.mem_sdiff.1 i.2).1)⟩
  exact Pi.uniqueOfIsEmpty _

theorem reindex_apply_entry {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : Operator α) (i j : β) :
    (QChannel.reindex e).toLinearMap M i j = M (e.symm i) (e.symm j) := by
  simp [QChannel.reindex, equivReindexMap, Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply]

theorem extendOnUnion_entry {D K L : Finset Ω} (hDK : Disjoint D K) (hDL : Disjoint D L)
    (R : QChannel (Basis H K) (Basis H L)) (Y : Operator (Basis H (D ∪ K)))
    (p q : Basis H (D ∪ L)) :
    (extendOnUnion hDK hDL R).toLinearMap Y p q =
      R.toLinearMap (Matrix.of fun a b => Y ((unionSplit hDK).symm ((unionSplit hDL p).1, a))
        ((unionSplit hDK).symm ((unionSplit hDL q).1, b)))
        (unionSplit hDL p).2 (unionSplit hDL q).2 := by
  have h := congrFun (congrFun (extendOnUnion_tensor hDK hDL R Y) (unionSplit hDL p))
    (unionSplit hDL q)
  rw [reindex_apply_entry] at h
  simp only [Equiv.symm_apply_apply] at h
  rw [h]
  rfl

theorem restriction_entry_of_supset {s t : Finset Ω} (hts : t ⊆ s) (hst : s ⊆ t)
    (X : Operator (Basis H s)) (x y : Basis H t) :
    (restriction hts).toLinearMap X x y =
      X (fun i => x ⟨i.1, hst i.2⟩) (fun i => y ⟨i.1, hst i.2⟩) := by
  haveI := uniqueBasis_of_subset (H := H) hst
  rw [restriction_apply, Fintype.sum_unique]
  congr 1 <;> funext i <;> simp [paste, hst i.2]

theorem gateChannel_entry (h : S ⊆ V) (R : QChannel (Basis H S) (Basis H S))
    (X : Operator (Basis H V)) (x y : Basis H V) :
    (gateChannel h R).toLinearMap X x y =
      R.toLinearMap (Matrix.of fun a b => X (siteUpdate a x) (siteUpdate b y))
        (siteRestrict h x) (siteRestrict h y) := by
  rw [gateChannel_apply, restriction_entry_of_supset _ (sdiff_union_subset' h),
    extendOnUnion_entry]
  simp only [restriction_entry_of_supset (sdiff_union_subset' h) (subset_sdiff_union' h)]
  have hM : ∀ (z : Basis H V) (a : Basis H S), (fun i : V =>
      (unionSplit (Finset.sdiff_disjoint (s := S) (t := V))).symm
        ((unionSplit (Finset.sdiff_disjoint (s := S) (t := V))
          (fun i : (V \ S ∪ S : Finset Ω) => z ⟨i.1, sdiff_union_subset' h i.2⟩)).1, a)
        ⟨i.1, subset_sdiff_union' h i.2⟩) = siteUpdate a z := by
    intro z a
    funext i
    by_cases hi : i.1 ∈ S
    · simp [unionSplit, siteUpdate, hi]
    · simp [unionSplit, siteUpdate, hi]
  simp only [hM]
  rfl

/-! ### Gates on disjoint supports commute -/

theorem siteUpdate_comm (h : Disjoint S T) (a : Basis H S) (c : Basis H T) (x : Basis H V) :
    siteUpdate c (siteUpdate a x) = siteUpdate a (siteUpdate c x) := by
  funext i
  by_cases hS : i.1 ∈ S
  · have hT : i.1 ∉ T := fun hT => Finset.disjoint_left.mp h hS hT
    simp [siteUpdate, hS, hT]
  · by_cases hT : i.1 ∈ T <;> simp [siteUpdate, hS, hT]

theorem siteRestrict_siteUpdate (h : Disjoint S T) (hT : T ⊆ V) (a : Basis H S) (x : Basis H V) :
    siteRestrict hT (siteUpdate a x) = siteRestrict hT x := by
  funext i
  have hS : i.1 ∉ S := fun hS => Finset.disjoint_left.mp h hS i.2
  simp [siteRestrict, siteUpdate, hS]

theorem linearMap_entry_expand {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (L : Operator α →ₗ[ℂ] Operator β) (M : Operator α) (u v : β) :
    L M u v = ∑ a, ∑ b, L (Matrix.single a b 1) u v * M a b := by
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have he : Matrix.single a b (M a b) = (M a b) • Matrix.single a b (1 : ℂ) := by simp
  rw [he, map_smul]
  simp [mul_comm]

theorem linearMap_interchange {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (L₁ : Operator α →ₗ[ℂ] Operator α) (L₃ : Operator β →ₗ[ℂ] Operator β)
    (G : α → α → β → β → ℂ) (u v : α) (p q : β) :
    L₁ (Matrix.of fun a b => L₃ (Matrix.of fun c d => G a b c d) p q) u v =
      L₃ (Matrix.of fun c d => L₁ (Matrix.of fun a b => G a b c d) u v) p q := by
  have h3 : ∀ a b, L₃ (Matrix.of fun c d => G a b c d) p q =
      ∑ c, ∑ d, L₃ (Matrix.single c d 1) p q * G a b c d := fun a b => by
    rw [linearMap_entry_expand L₃]; rfl
  have h1 : ∀ c d, L₁ (Matrix.of fun a b => G a b c d) u v =
      ∑ a, ∑ b, L₁ (Matrix.single a b 1) u v * G a b c d := fun c d => by
    rw [linearMap_entry_expand L₁]; rfl
  simp only [h3, h1]
  rw [linearMap_entry_expand L₁ (Matrix.of fun a b => ∑ c, ∑ d, _),
    linearMap_entry_expand L₃ (Matrix.of fun c d => ∑ a, ∑ b, _)]
  simp only [Matrix.of_apply, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance

namespace ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance
open FiniteSystem
variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {S T V : Finset Ω}

/-- Channels extended by the identity on disjoint site sets commute. -/
theorem gateChannel_comm_of_disjoint (hS : S ⊆ V) (hT : T ⊆ V) (hST : Disjoint S T)
    (R : QChannel (Basis H S) (Basis H S)) (R' : QChannel (Basis H T) (Basis H T))
    (X : Operator (Basis H V)) :
    (gateChannel hS R).toLinearMap ((gateChannel hT R').toLinearMap X) =
      (gateChannel hT R').toLinearMap ((gateChannel hS R).toLinearMap X) := by
  ext x y
  rw [gateChannel_entry, gateChannel_entry]
  simp only [gateChannel_entry, siteRestrict_siteUpdate hST hT,
    siteRestrict_siteUpdate hST.symm hS, ← siteUpdate_comm hST]
  exact linearMap_interchange R.toLinearMap R'.toLinearMap
    (fun a b c d => X (siteUpdate c (siteUpdate a x)) (siteUpdate d (siteUpdate b y)))
    _ _ _ _


/-- Two gates with disjoint supports commute on states. -/
theorem Gate.apply_comm_of_disjoint (g g' : Gate H V) (h : Disjoint g.supp g'.supp)
    (σ : QState (Basis H V)) : g'.apply (g.apply σ) = g.apply (g'.apply σ) :=
  QState.ext (gateChannel_comm_of_disjoint g'.supp_subset g.supp_subset h.symm g'.fwd g.fwd σ.val)

/-- A list of gates with pairwise disjoint supports is a layer. -/
def Layer.ofDisjoint (gs : List (Gate H V))
    (h : gs.Pairwise fun g g' => Disjoint g.supp g'.supp) : Layer H V where
  gates := gs
  comm := by
    intro g hg g' hg' σ
    haveI : Std.Symm (fun g g' : Gate H V => Disjoint g.supp g'.supp) :=
      ⟨fun _ _ hab => hab.symm⟩
    by_cases hgg : g = g'
    · subst hgg; rfl
    · exact Gate.apply_comm_of_disjoint g g' (List.Pairwise.forall h hg hg' hgg) σ


/-! ### Bridge to the type-level local purifiability -/

end ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance

namespace ExtendibilityPaper

open FiniteSystem

section Relabel

variable {A A' B B' C C' : Type*}
variable [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
variable [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
variable [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']

theorem QChannel.eq_of_toLinearMap_eq {Φ Ψ : QChannel A B}
    (h : Φ.toLinearMap = Ψ.toLinearMap) : Φ = Ψ := by
  cases Φ; cases Ψ; simp_all

/-- Transport of local recoverability along channels intertwining the three
systems.  Only the intertwining relations are needed. -/
theorem LocallyRecoverable.transport_general {σ : QState A} {σ' : QState A'}
    (i : QChannel A B) (o : QChannel A C) (i' : QChannel A' B') (o' : QChannel A' C')
    (Φ' : QChannel A' A) (Gi : QChannel B' B) (Go : QChannel C C')
    (hσ : Φ'.mapState σ' = σ)
    (hi : ∀ X, i.toLinearMap (Φ'.toLinearMap X) = Gi.toLinearMap (i'.toLinearMap X))
    (ho : ∀ X, Go.toLinearMap (o.toLinearMap (Φ'.toLinearMap X)) = o'.toLinearMap X)
    (h : LocallyRecoverable σ i o) : LocallyRecoverable σ' i' o' := by
  obtain ⟨R, hR⟩ := h
  refine ⟨Go.comp (R.comp Gi), ?_⟩
  let ρ : QState (A' × A) := (Φ'.ancilla A').mapState σ'.purification
  have hmargin : Matrix.partialTraceLeft ρ.val = σ.val := by
    change Matrix.partialTraceLeft (Matrix.idTensorMapLM Φ'.toLinearMap
      (canonicalPurification σ')) = σ.val
    have := FiniteSystem.ancilla_traceLeft Φ' (canonicalPurification σ')
    rw [canonicalPurification_marginal] at this
    rw [← hσ]
    exact this
  have hext := hR.on_extension ρ.val ρ.positive hmargin
  have hi' : i.toLinearMap ∘ₗ Φ'.toLinearMap = Gi.toLinearMap ∘ₗ i'.toLinearMap :=
    LinearMap.ext hi
  have ho' : Go.toLinearMap ∘ₗ (o.toLinearMap ∘ₗ Φ'.toLinearMap) = o'.toLinearMap :=
    LinearMap.ext ho
  have hρ : ρ.val = Matrix.idTensorMapLM Φ'.toLinearMap (canonicalPurification σ') := rfl
  rw [hρ] at hext
  change Matrix.idTensorMapLM ((Go.comp (R.comp Gi)).toLinearMap.comp i'.toLinearMap)
      (canonicalPurification σ') = Matrix.idTensorMapLM o'.toLinearMap (canonicalPurification σ')
  have hlin : (Go.comp (R.comp Gi)).toLinearMap ∘ₗ i'.toLinearMap =
      Go.toLinearMap ∘ₗ (R.toLinearMap ∘ₗ (i.toLinearMap ∘ₗ Φ'.toLinearMap)) := by
    rw [hi']
    rfl
  rw [hlin, Matrix.idTensorMapLM_comp, Matrix.idTensorMapLM_comp, Matrix.idTensorMapLM_comp]
  change Matrix.idTensorMapLM Go.toLinearMap (Matrix.idTensorMap R.toLinearMap
    (Matrix.idTensorMap i.toLinearMap (Matrix.idTensorMapLM Φ'.toLinearMap
      (canonicalPurification σ')))) = _
  rw [hext]
  have := congrArg (fun f => Matrix.idTensorMapLM (δ := A') f (canonicalPurification σ')) ho'
  simp only [Matrix.idTensorMapLM_comp, LinearMap.comp_apply] at this
  exact this

theorem reindex_symm_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (X : Operator α) :
    (QChannel.reindex e.symm).toLinearMap ((QChannel.reindex e).toLinearMap X) = X := by
  simpa using reindex_inverse_apply e.symm X

/-- Local recoverability is invariant under relabelling the reference and output systems. -/
theorem locallyRecoverable_reindex_iff (eA : A ≃ A') (eC : C ≃ C') (σ : QState A)
    (i : QChannel A B) (o : QChannel A C) :
    LocallyRecoverable ((QChannel.reindex eA).mapState σ)
      (i.comp (QChannel.reindex eA.symm))
      ((QChannel.reindex eC).comp (o.comp (QChannel.reindex eA.symm))) ↔
    LocallyRecoverable σ i o := by
  constructor
  · intro h
    refine LocallyRecoverable.transport_general (σ := (QChannel.reindex eA).mapState σ)
      (σ' := σ) _ _ i o (QChannel.reindex eA) QChannel.id (QChannel.reindex eC.symm) ?_ ?_ ?_ h
    · rfl
    · intro X
      change i.toLinearMap ((QChannel.reindex eA.symm).toLinearMap
        ((QChannel.reindex eA).toLinearMap X)) = _
      rw [reindex_symm_reindex eA X]
      rfl
    · intro X
      change (QChannel.reindex eC.symm).toLinearMap ((QChannel.reindex eC).toLinearMap
        (o.toLinearMap ((QChannel.reindex eA.symm).toLinearMap
          ((QChannel.reindex eA).toLinearMap X)))) = _
      rw [reindex_symm_reindex eA X, reindex_symm_reindex eC]
  · intro h
    refine LocallyRecoverable.transport_general (σ := σ) (σ' := (QChannel.reindex eA).mapState σ)
      i o _ _ (QChannel.reindex eA.symm) QChannel.id (QChannel.reindex eC) ?_ ?_ ?_ h
    · apply QState.ext
      exact reindex_symm_reindex eA σ.val
    · intro X
      rfl
    · intro X
      rfl

end Relabel

section Bridge

open FiniteLocalAxioms

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- Cast between tensor bases of equal site sets. -/
def castEquiv {s t : Finset Ω} (e : s = t) : Basis H s ≃ Basis H t :=
  Equiv.cast (congrArg (Basis H) e)

theorem reindex_refl_apply {α : Type*} [Fintype α] [DecidableEq α] (X : Operator α) :
    (QChannel.reindex (Equiv.refl α)).toLinearMap X = X := by
  ext i j
  simp [QChannel.reindex, equivReindexMap]

theorem reindex_trans_mapState {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype γ] [DecidableEq γ] (e : α ≃ β) (f : β ≃ γ) (τ : QState α) :
    (QChannel.reindex (e.trans f)).mapState τ =
      (QChannel.reindex f).mapState ((QChannel.reindex e).mapState τ) := by
  apply QState.ext
  ext i j
  change (QChannel.reindex (e.trans f)).toLinearMap τ.val i j =
    (QChannel.reindex f).toLinearMap ((QChannel.reindex e).toLinearMap τ.val) i j
  rw [FiniteLocalAxioms.CircuitInvariance.reindex_apply_entry,
    FiniteLocalAxioms.CircuitInvariance.reindex_apply_entry,
    FiniteLocalAxioms.CircuitInvariance.reindex_apply_entry]
  rfl

theorem reindex_castEquiv_restrictState {s t V : Finset Ω} (e : s = t) (hs : s ⊆ V)
    (ht : t ⊆ V) (σ : QState (Basis H V)) :
    (QChannel.reindex (castEquiv e)).mapState (restrictState hs σ) = restrictState ht σ := by
  subst e
  apply QState.ext
  exact reindex_refl_apply _

theorem purifiableAux (P Q : Finset Ω) (h : Disjoint P Q) {s b : Finset Ω} (hsup : s = P ∪ Q)
    (hin : b = P) (hbs : b ⊆ s) (hQs : P ∪ Q ⊆ s) (τ : QState (Basis H s)) :
    LocallyRecoverable τ (restriction hbs) (restriction hQs) ↔
      LocallyPurifiable ((QChannel.reindex ((castEquiv hsup).trans (unionSplit h))).mapState τ) := by
  subst hsup
  have hin' := hin.symm
  subst hin'
  have hc : (castEquiv (H := H) rfl : Basis H (P ∪ Q) ≃ Basis H (P ∪ Q)) = Equiv.refl _ := rfl
  rw [hc, Equiv.refl_trans]
  rw [← locallyRecoverable_reindex_iff (unionSplit h) (unionSplit h) τ]
  unfold LocallyPurifiable
  have h1 : (restriction (H := H) hbs).comp (QChannel.reindex (unionSplit h).symm) =
      QChannel.traceRight (Basis H P) (Basis H Q) := by
    apply QChannel.eq_of_toLinearMap_eq
    apply LinearMap.ext
    intro X
    change (restriction (H := H) hbs).toLinearMap ((QChannel.reindex (unionSplit h).symm).toLinearMap X)
      = partialTraceRight X
    rw [show hbs = Finset.subset_union_left from Subsingleton.elim _ _, restriction_union_left h,
      reindex_inverse_apply]
  have h2 : (QChannel.reindex (unionSplit h)).comp
      ((restriction (H := H) hQs).comp (QChannel.reindex (unionSplit h).symm)) =
      QChannel.id := by
    apply QChannel.eq_of_toLinearMap_eq
    apply LinearMap.ext
    intro X
    change (QChannel.reindex (unionSplit h)).toLinearMap ((restriction (H := H) hQs).toLinearMap
      ((QChannel.reindex (unionSplit h).symm).toLinearMap X)) = X
    rw [show hQs = Finset.Subset.refl _ from Subsingleton.elim _ _, restriction_self,
      reindex_inverse_apply]
  rw [h1, h2]

end Bridge

end ExtendibilityPaper

namespace ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance

open FiniteSystem

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {V : Finset Ω}

/-- The `BC` marginal of a state on `V ⊇ B ∪ C`, with the basis of `B ∪ C` relabelled as
`Basis H B × Basis H C` (disjoint-union factorization). -/
def pairState {B C : Finset Ω} (h : Disjoint B C) (hBC : B ∪ C ⊆ V)
    (σ : QState (Basis H V)) : QState (Basis H B × Basis H C) :=
  (QChannel.reindex (unionSplit h)).mapState (restrictState hBC σ)

theorem puri_support_eq {B C : Finset Ω} (h : Disjoint B C) : (puri B C h).support = B ∪ C := by
  simp [Configuration.support, puri]

theorem puri_input_eq {B C : Finset Ω} (h : Disjoint B C) : (puri B C h).input = B := by
  simp [Configuration.input, puri]

/-- **Bridge** between the finite-region notion `PurifiableOn` and the type-level
`LocallyPurifiable` of `Quantum/LocalPurifiability.lean`: `σ` on `V ⊇ BC` is
`(B, C)`-purifiable iff its `BC` marginal, regarded on `Basis H B × Basis H C`,
is locally purifiable. -/
theorem purifiableOn_iff_locallyPurifiable {B C : Finset Ω} (h : Disjoint B C)
    (hBC : B ∪ C ⊆ V) (σ : QState (Basis H V)) :
    PurifiableOn B C h V σ ↔ LocallyPurifiable (pairState h hBC σ) := by
  have hsup := puri_support_eq h
  have hin := puri_input_eq h
  have hp : (puri B C h).support ⊆ V := hsup ▸ hBC
  have key := _root_.ExtendibilityPaper.purifiableAux (H := H) B C h hsup hin
    (puri B C h).input_subset (hsup ▸ Finset.Subset.refl _ : B ∪ C ⊆ (puri B C h).support)
    ((puri B C h).reference H hp σ)
  have hst : (QChannel.reindex ((_root_.ExtendibilityPaper.castEquiv (H := H) hsup).trans
      (unionSplit h))).mapState ((puri B C h).reference H hp σ) = pairState h hBC σ := by
    rw [_root_.ExtendibilityPaper.reindex_trans_mapState]
    unfold Configuration.reference pairState
    rw [_root_.ExtendibilityPaper.reindex_castEquiv_restrictState hsup hp hBC]
  rw [hst] at key
  constructor
  · rintro ⟨hp', hext⟩
    exact key.mp hext
  · intro hl
    exact ⟨hp, key.mpr hl⟩

end ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance

/-! ### The metric light cone of an ambient spin system -/

namespace ExtendibilityPaper.CircuitGlobal

open ExtendibilityPaper.FiniteLocalAxioms ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance
open ExtendibilityPaper.FiniteSystem
open Metric

universe u v

section SiteCone

variable {E : Type u} [MetricSpace E] [ProperSpace E] (H : AmbientSpinSystem.{u,v} E)

/-- Sites within distance `s` of a finite set of sites. -/
def nbSet (s : ℝ) (X : Finset H.Site) : Set H.Site :=
  {i | ∃ j ∈ X, dist (H.position i) (H.position j) ≤ s}

theorem nbSet_finite (s : ℝ) (X : Finset H.Site) : (nbSet H s X).Finite := by
  have hb : Bornology.IsBounded (cthickening s (H.position '' (X : Set H.Site))) :=
    (X.finite_toSet.image _).isBounded.cthickening
  refine (H.finite_sitesIn_bounded hb).subset ?_
  rintro i ⟨j, hj, hd⟩
  exact mem_cthickening_of_dist_le _ _ _ _ ⟨j, hj, rfl⟩ hd

/-- The abstract light cone whose thickening `X ↦ X^{+s}` is the set of sites within
distance `s` of `X`. -/
def siteCone (s : ℝ) (hs : 0 ≤ s) : LightCone H.Site where
  nb X := (nbSet_finite H s X).toFinset
  mono := by
    intro X Y hXY i hi
    simp only [Set.Finite.mem_toFinset, nbSet, Set.mem_ofPred_eq] at hi ⊢
    obtain ⟨j, hj, hd⟩ := hi
    exact ⟨j, hXY hj, hd⟩
  subset_nb := by
    intro X i hi
    simp only [Set.Finite.mem_toFinset, nbSet, Set.mem_ofPred_eq]
    exact ⟨i, hi, by simpa using hs⟩
  nb_union := by
    intro X Y i hi
    simp only [Set.Finite.mem_toFinset, nbSet, Set.mem_ofPred_eq, Finset.mem_union] at hi ⊢
    obtain ⟨j, hj | hj, hd⟩ := hi
    · exact Or.inl ⟨j, hj, hd⟩
    · exact Or.inr ⟨j, hj, hd⟩

variable {H}

theorem mem_siteCone_nb {s : ℝ} (hs : 0 ≤ s) {X : Finset H.Site} {i : H.Site} :
    i ∈ (siteCone H s hs).nb X ↔ ∃ j ∈ X, dist (H.position i) (H.position j) ≤ s := by
  simp [siteCone, nbSet]

theorem exists_of_mem_iter {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    ∀ (X : Finset H.Site) (i : H.Site), i ∈ (siteCone H s hs).iter k X →
      ∃ j ∈ X, dist (H.position i) (H.position j) ≤ k * s := by
  induction k with
  | zero => intro X i hi; exact ⟨i, hi, by simp⟩
  | succ k ih =>
    intro X i hi
    rw [LightCone.iter_succ] at hi
    obtain ⟨j', hj', hd'⟩ := ih _ _ hi
    obtain ⟨j, hj, hd⟩ := (mem_siteCone_nb hs).mp hj'
    refine ⟨j, hj, ?_⟩
    calc dist (H.position i) (H.position j)
        ≤ dist (H.position i) (H.position j') + dist (H.position j') (H.position j) :=
          dist_triangle _ _ _
      _ ≤ k * s + s := add_le_add hd' hd
      _ = ((k + 1 : ℕ) : ℝ) * s := by push_cast; ring

end SiteCone

/-! ### Circuit invariance of geometric configurations on a finite source -/

section Geometric


open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.MicroRecipe

variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}

/-- `S^{+δ} ⊆ T` for the closed `δ`-neighbourhood: every point within distance `δ` of
a point of `S` lies in `T`. -/
def NbSub (δ : ℝ) (S T : Set E) : Prop := ∀ x ∈ S, ∀ y, dist y x ≤ δ → y ∈ T

theorem NbSub.subset {δ : ℝ} (hδ : 0 ≤ δ) {S T : Set E} (h : NbSub δ S T) : S ⊆ T :=
  fun x hx => h x hx x (by simpa using hδ)

/-- **Circuit invariance of a single geometric configuration on a finite source.**
`c` is a circuit on the finite source `W` of `ℓ = c.length` layers, each gate of which has
light-cone size `s`; `ρ = ℓ s` is the light-cone radius of the circuit.  If `q` is
extendible for `σ` and `q'` dominates `q` in the sense of `circuit_invariance`
(`B^{+2ρ} ⊆ B'`, …, `C' ⊆ C`, `C^{+s} ⊆ BCDE`, `(BCDE)^{+2ρ} ⊆ B'C'D'E'`) with
`(B'C'D'E')^{+ρ} ⊆ W`, then `q'` is extendible for the evolved state. -/
theorem circuit_invariance_geometric {s : ℝ} (hs : 0 ≤ s) {W : Set E}
    (hW : Bornology.IsBounded W) (c : List (Layer H.siteBasis (H.regionSites W hW)))
    (hc : ∀ L ∈ c, L.Local (siteCone H s hs))
    {q q' : Configuration E} (hq : Bornology.IsBounded q.support)
    (hq' : Bornology.IsBounded q'.support)
    (hBE : NbSub (2 * (c.length * s)) q.input q'.input)
    (hDE : NbSub (2 * (c.length * s)) q.discardedSide q'.discardedSide)
    (hC : q'.C ⊆ q.C)
    (hsupp : NbSub (2 * (c.length * s)) q.support q'.support)
    (hnbC : NbSub s q.C q.support)
    (hV : NbSub (c.length * s) q'.support W)
    (σ : H.RegionState W hW)
    (hσ : FiniteSource.IsExtendible hW σ {q}) :
    FiniteSource.IsExtendible hW (Layer.applyCircuit c σ) {q'} := by
  have hρ : 0 ≤ (c.length : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) hs
  have hρ2 : 0 ≤ 2 * ((c.length : ℝ) * s) := by linarith
  have hq'W : q'.support ⊆ W := NbSub.subset hρ hV
  have hqW : q.support ⊆ W := (NbSub.subset hρ2 hsupp).trans hq'W
  let lc := siteCone H s hs
  let p := q.ambientConfiguration H hq
  let p' := q'.ambientConfiguration H hq'
  have hcast : ((2 * c.length : ℕ) : ℝ) * s = 2 * ((c.length : ℝ) * s) := by push_cast; ring
  have key := circuit_invariance (H := H.siteBasis) lc c hc (p := p) (p' := p')
    (by
      intro i hi
      obtain ⟨j, hj, hd⟩ := exists_of_mem_iter hs _ _ i hi
      have hj' : H.position j ∈ q.input :=
        (Configuration.mem_ambientConfiguration_input q H hq j).mp hj
      rw [hcast] at hd
      exact (Configuration.mem_ambientConfiguration_input q' H hq' i).mpr
        (hBE _ hj' _ hd))
    (by
      intro i hi
      obtain ⟨j, hj, hd⟩ := exists_of_mem_iter hs _ _ i hi
      have hj' : H.position j ∈ q.discardedSide :=
        (Configuration.mem_ambientConfiguration_discardedSide q H hq j).mp hj
      rw [hcast] at hd
      exact (Configuration.mem_ambientConfiguration_discardedSide q' H hq' i).mpr
        (hDE _ hj' _ hd))
    (by
      intro i hi
      exact (Configuration.mem_ambientConfiguration_C q H hq i).mpr
        (hC ((Configuration.mem_ambientConfiguration_C q' H hq' i).mp hi)))
    (by
      intro i hi
      obtain ⟨j, hj, hd⟩ := exists_of_mem_iter hs _ _ i hi
      have hj' : H.position j ∈ q.support :=
        (Configuration.mem_ambientConfiguration_support q H hq j).mp hj
      rw [hcast] at hd
      exact (Configuration.mem_ambientConfiguration_support q' H hq' i).mpr
        (hsupp _ hj' _ hd))
    (by
      intro i hi
      obtain ⟨j, hj, hd⟩ := (mem_siteCone_nb hs).mp hi
      exact (Configuration.mem_ambientConfiguration_support q H hq i).mpr
        (hnbC _ ((Configuration.mem_ambientConfiguration_C q H hq j).mp hj) _ hd))
    (by
      intro i hi
      obtain ⟨j, hj, hd⟩ := exists_of_mem_iter hs _ _ i hi
      have hj' : H.position j ∈ q'.support :=
        (Configuration.mem_ambientConfiguration_support q' H hq' j).mp hj
      exact (H.mem_regionSites W hW i).mpr (hV _ hj' _ hd))
    σ ⟨q.ambientConfiguration_support_subset H hq hW hqW, hσ q rfl hqW⟩
  obtain ⟨hp', hext⟩ := key
  intro q'' hq'' hgeom''
  cases hq''
  exact hext

end Geometric

/-! ### Domination in the half-Lipschitz family `Λ(a, R)` -/

section HalfLipschitz

open Set ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.MicroRecipe

variable {n : ℕ} {R : ℝ} (P : HalfLipschitzPair n R)

/-- A point near the enclosed interior is either in the interior or near the boundary. -/
theorem interior_near {x y : Ambient (n + 1)} (hx : x ∈ P.interior) :
    y ∈ P.interior ∨ ∃ z ∈ P.boundary, dist y z ≤ dist y x := by
  by_cases h : ∃ z ∈ segment ℝ x y, z ∈ P.boundary
  · obtain ⟨z, hz, hzb⟩ := h
    right
    refine ⟨z, hzb, ?_⟩
    have hw : Wbtw ℝ x z y := mem_segment_iff_wbtw.mp hz
    have h1 := hw.dist_add_dist
    rw [dist_comm y z, dist_comm y x]
    linarith [dist_nonneg (x := x) (y := z)]
  · left
    push Not at h
    have hseg : segment ℝ x y ⊆ P.boundaryᶜ := fun z hz hzb => h z hz hzb
    have hsub := (convex_segment x y).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ x y) hseg
    have hy : y ∈ connectedComponentIn P.boundaryᶜ x := hsub (right_mem_segment ℝ x y)
    refine ⟨hseg (right_mem_segment ℝ x y), ?_⟩
    rw [← connectedComponentIn_eq hy]
    exact hx.2

theorem nbSub_interior {δ a : ℝ} (hδ : δ < a) :
    NbSub δ P.interior (P.interior ∪ thickening a P.lowerSheet ∪ thickening a P.upperSheet) := by
  intro x hx y hy
  rcases interior_near P hx with h | ⟨z, hz, hd⟩
  · exact Or.inl (Or.inl h)
  · rcases hz with hz | hz
    · exact Or.inl (Or.inr (mem_thickening_iff.2 ⟨z, hz, lt_of_le_of_lt (hd.trans hy) hδ⟩))
    · exact Or.inr (mem_thickening_iff.2 ⟨z, hz, lt_of_le_of_lt (hd.trans hy) hδ⟩)

theorem nbSub_thickening {S : Set (Ambient (n + 1))} {a a' δ : ℝ} (ha : a + δ ≤ a') :
    NbSub δ (thickening a S) (thickening a' S) := by
  intro x hx y hy
  obtain ⟨z, hz, hd⟩ := mem_thickening_iff.1 hx
  exact mem_thickening_iff.2 ⟨z, hz, by
    have := dist_triangle y x z
    linarith⟩

/-- The five geometric domination conditions of `circuit_invariance` between the
configurations `λ(a, f)` and `λ(a', f)` of the same hemisphere pair `f`. -/
theorem circuit_data {a a' δ s : ℝ} (hs : s < a) (hδ : 0 ≤ δ)
    (ha : a + δ ≤ a') (hδa : δ < a') :
    NbSub δ (P.configuration a).input (P.configuration a').input ∧
    NbSub δ (P.configuration a).discardedSide (P.configuration a').discardedSide ∧
    (P.configuration a').C ⊆ (P.configuration a).C ∧
    NbSub δ (P.configuration a).support (P.configuration a').support ∧
    NbSub s (P.configuration a).C (P.configuration a).support := by
  have haa : a ≤ a' := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [HalfLipschitzPair.configuration] using nbSub_thickening (S := P.lowerSheet) ha
  · simpa [HalfLipschitzPair.configuration] using nbSub_thickening (S := P.upperSheet) ha
  · intro x hx
    simp only [HalfLipschitzPair.configuration, Configuration.fromRegions_C, mem_sdiff,
      mem_union, not_or] at hx ⊢
    exact ⟨hx.1, fun h => hx.2.1 (thickening_mono haa _ h), fun h => hx.2.2 (thickening_mono haa _ h)⟩
  · simp only [HalfLipschitzPair.configuration, Configuration.fromRegions_support]
    intro x hx y hy
    rcases hx with (hx | hx) | hx
    · exact nbSub_interior P hδa x hx y hy
    · exact Or.inl (Or.inr (nbSub_thickening ha x hx y hy))
    · exact Or.inr (nbSub_thickening ha x hx y hy)
  · simp only [HalfLipschitzPair.configuration, Configuration.fromRegions_support,
      Configuration.fromRegions_C]
    intro x hx y hy
    exact nbSub_interior P hs x hx.1 y hy

end HalfLipschitz

/-! ### Global circuits and their action on global states -/

section GlobalCircuits

variable {Ω : Type*} [DecidableEq Ω]
variable (H : Ω → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- A gate of an infinite system: a finitely supported invertible local channel. -/
structure GlobalGate where
  supp : Finset Ω
  fwd : QChannel (Basis H supp) (Basis H supp)
  bwd : QChannel (Basis H supp) (Basis H supp)
  bwd_fwd : ∀ X, bwd.toLinearMap (fwd.toLinearMap X) = X
  fwd_bwd : ∀ X, fwd.toLinearMap (bwd.toLinearMap X) = X

variable {H}

/-- The same gate regarded as a gate on a finite region containing its support. -/
def GlobalGate.toGate (g : GlobalGate H) {V : Finset Ω} (h : g.supp ⊆ V) : Gate H V where
  supp := g.supp
  supp_subset := h
  fwd := g.fwd
  bwd := g.bwd
  bwd_fwd := g.bwd_fwd
  fwd_bwd := g.fwd_bwd

/-- A unitary global gate. -/
def GlobalGate.ofUnitary (S : Finset Ω) (U : Matrix.unitaryGroup (Basis H S) ℂ) :
    GlobalGate H where
  supp := S
  fwd := unitaryChannel U
  bwd := unitaryChannel U⁻¹
  bwd_fwd := unitaryChannel_inv U
  fwd_bwd := by
    intro X
    have := unitaryChannel_inv U⁻¹ X
    simpa using this

/-- Light-cone size one for a global gate (cf. `Gate.Local`). -/
def GlobalGate.Local (lc : LightCone Ω) (g : GlobalGate H) : Prop :=
  ∀ X : Finset Ω, (g.supp ∩ X).Nonempty → g.supp ⊆ lc.nb X

/-- A layer of a global circuit: a possibly infinite set of gates with pairwise disjoint
nonempty supports. -/
structure GlobalLayer (H : Ω → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] where
  gates : Set (GlobalGate H)
  disjoint : gates.Pairwise fun g g' => Disjoint g.supp g'.supp
  supp_nonempty : ∀ g ∈ gates, g.supp.Nonempty

namespace GlobalLayer

variable (L : GlobalLayer H)

theorem finite_inside (V : Finset Ω) : {g | g ∈ L.gates ∧ g.supp ⊆ V}.Finite := by
  refine Set.Finite.of_injOn (f := GlobalGate.supp) (t := (V.powerset : Set (Finset Ω)))
    ?_ ?_ V.powerset.finite_toSet
  · intro g hg
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr hg.2)
  · intro g hg g' hg' hgg
    by_contra hne
    have hd : Disjoint g.supp g'.supp := L.disjoint hg.1 hg'.1 hne
    rw [hgg] at hd
    obtain ⟨x, hx⟩ := L.supp_nonempty g' hg'.1
    exact Finset.disjoint_left.mp hd hx hx

/-- The gates of the layer lying inside `V`. -/
def insideGates (V : Finset Ω) : Finset (GlobalGate H) := (L.finite_inside V).toFinset

theorem mem_insideGates {V : Finset Ω} {g : GlobalGate H} :
    g ∈ L.insideGates V ↔ g ∈ L.gates ∧ g.supp ⊆ V := by
  simp [insideGates]

/-- The gate list of the restriction of the layer to `V`: all gates lying inside `V`. -/
def insideList (V : Finset Ω) : List (GlobalGate H) := (L.insideGates V).toList

theorem insideList_nodup (V : Finset Ω) : (L.insideList V).Nodup := Finset.nodup_toList _

theorem mem_insideList {V : Finset Ω} {g : GlobalGate H} :
    g ∈ L.insideList V ↔ g ∈ L.gates ∧ g.supp ⊆ V := by
  rw [insideList, Finset.mem_toList, mem_insideGates]

theorem insideList_pairwise (V : Finset Ω) :
    (L.insideList V).Pairwise fun g g' => Disjoint g.supp g'.supp :=
  List.Nodup.pairwise_of_forall_ne (L.insideList_nodup V) fun _ ha _ hb hab =>
    L.disjoint (L.mem_insideList.mp ha).1 (L.mem_insideList.mp hb).1 hab

/-- The restriction of the layer to the finite region `V`: all gates lying inside `V`. -/
def restrict (V : Finset Ω) : Layer H V :=
  Layer.ofDisjoint ((L.insideList V).filterMap fun w =>
      if h : w.supp ⊆ V then some (w.toGate h) else none)
    (by
      rw [List.pairwise_filterMap]
      refine List.Pairwise.imp_of_mem ?_ (L.insideList_pairwise V)
      intro a b _ _ hab x hx y hy
      by_cases ha : a.supp ⊆ V <;> by_cases hb : b.supp ⊆ V <;> simp [ha, hb] at hx hy
      subst hx; subst hy
      exact hab)

theorem restrict_local {lc : LightCone Ω} (hL : ∀ g ∈ L.gates, g.Local lc) (V : Finset Ω) :
    (L.restrict V).Local lc := by
  intro g hg
  change g ∈ (L.insideList V).filterMap fun w =>
      if h : w.supp ⊆ V then some (w.toGate h) else none at hg
  rw [List.mem_filterMap] at hg
  obtain ⟨a, ha, hga⟩ := hg
  by_cases h : a.supp ⊆ V
  · simp only [h, dite_true, Option.some.injEq] at hga
    subst hga
    exact hL a (L.mem_insideList.mp ha).1
  · simp [h] at hga

end GlobalLayer

/-- Apply the global circuit `c` (layers in chronological order) to a state on `V`, using
in each layer exactly the gates lying inside `V`. -/
def evolve (c : List (GlobalLayer H)) (V : Finset Ω) (σ : QState (Basis H V)) :
    QState (Basis H V) :=
  Layer.applyCircuit (c.map fun L => L.restrict V) σ

/-- `g'` is the image of the global state `g` under the finite-depth circuit `c`:
for every finite `X` and every finite `V ⊇ X^{+ℓ}` (`ℓ` the depth), the `X`-marginal of
`g'` is the `X`-marginal of the circuit applied to `g|_V`.  By locality of the gates
(light-cone `lc`) this does not depend on `V`, and it determines `g'`. -/
def IsCircuitImage (lc : LightCone Ω) (c : List (GlobalLayer H)) (g g' : GlobalState H) :
    Prop :=
  ∀ (V X : Finset Ω) (hXV : X ⊆ V), lc.iter c.length X ⊆ V →
    restrictState hXV (evolve c V (g.state V)) = g'.state X

/-! #### Locality of marginals and existence of the circuit image -/

/-- Apply, in order, those gates of the list `ws` that lie inside `V`. -/
def applyList (V : Finset Ω) (ws : List (GlobalGate H)) (τ : QState (Basis H V)) :
    QState (Basis H V) :=
  ws.foldl (fun τ w => if h : w.supp ⊆ V then (w.toGate h).apply τ else τ) τ

theorem GlobalLayer.restrict_apply (L : GlobalLayer H) (V : Finset Ω) (τ : QState (Basis H V)) :
    (L.restrict V).apply τ = applyList V (L.insideList V) τ := by
  change List.foldl _ τ (List.filterMap _ _) = _
  rw [List.foldl_filterMap]
  unfold applyList
  congr 1
  funext x w
  by_cases h : w.supp ⊆ V <;> simp [h]

theorem applyList_comm_gate {V : Finset Ω} (g : Gate H V) (ws : List (GlobalGate H))
    (hdisj : ∀ w ∈ ws, w.supp ⊆ V → Disjoint g.supp w.supp) (τ : QState (Basis H V)) :
    applyList V ws (g.apply τ) = g.apply (applyList V ws τ) := by
  induction ws generalizing τ with
  | nil => rfl
  | cons w ws ih =>
    have hrest : ∀ w' ∈ ws, w'.supp ⊆ V → Disjoint g.supp w'.supp :=
      fun w' hw' => hdisj w' (List.mem_cons_of_mem _ hw')
    by_cases h : w.supp ⊆ V
    · simp only [applyList, List.foldl_cons, h, dite_true]
      have hc := Gate.apply_comm_of_disjoint g (w.toGate h) (hdisj w List.mem_cons_self h) τ
      rw [hc]
      exact ih hrest _
    · simp only [applyList, List.foldl_cons, h, dite_false]
      exact ih hrest τ

theorem applyList_filter (U : Finset Ω) (ws : List (GlobalGate H)) (τ : QState (Basis H U)) :
    applyList U ws τ = applyList U (ws.filter fun w => decide (w.supp ⊆ U)) τ := by
  induction ws generalizing τ with
  | nil => rfl
  | cons w ws ih =>
    by_cases h : w.supp ⊆ U
    · rw [List.filter_cons_of_pos (by simpa using h)]
      simp only [applyList, List.foldl_cons, h, dite_true]
      exact ih _
    · rw [List.filter_cons_of_neg (by simpa using h)]
      simp only [applyList, List.foldl_cons, h, dite_false]
      exact ih _

theorem applyList_perm {U : Finset Ω} {ws ws' : List (GlobalGate H)} (hp : ws.Perm ws')
    (hpw : ws.Pairwise fun g g' => Disjoint g.supp g'.supp) (τ : QState (Basis H U)) :
    applyList U ws τ = applyList U ws' τ := by
  haveI : Std.Symm (fun g g' : GlobalGate H => Disjoint g.supp g'.supp) :=
    ⟨fun _ _ hab => hab.symm⟩
  refine hp.foldl_eq' ?_ τ
  intro x hx y hy z
  by_cases hxy : x = y
  · subst hxy; rfl
  have hd : Disjoint x.supp y.supp := List.Pairwise.forall hpw hx hy hxy
  by_cases hxU : x.supp ⊆ U <;> by_cases hyU : y.supp ⊆ U
  · simp only [hxU, dite_true, hyU, dite_true]
    exact Gate.apply_comm_of_disjoint (x.toGate hxU) (y.toGate hyU) hd z
  · simp [hxU, hyU]
  · simp [hxU, hyU]
  · simp [hxU, hyU]

theorem applyList_marginal {T U V : Finset Ω} (hTU : T ⊆ U) (hUV : U ⊆ V)
    (ws : List (GlobalGate H)) (hpw : ws.Pairwise fun g g' => Disjoint g.supp g'.supp)
    (hloc : ∀ w ∈ ws, w.supp ⊆ V → w.supp ⊆ U ∨ Disjoint w.supp T)
    (τ : QState (Basis H V)) :
    restrictState (hTU.trans hUV) (applyList V ws τ) =
      restrictState hTU (applyList U ws (restrictState hUV τ)) := by
  induction ws generalizing τ with
  | nil =>
    simp only [applyList, List.foldl_nil, restrictState_trans]
  | cons w ws ih =>
    obtain ⟨hw, hpw'⟩ := List.pairwise_cons.mp hpw
    have hloc' : ∀ w' ∈ ws, w'.supp ⊆ V → w'.supp ⊆ U ∨ Disjoint w'.supp T :=
      fun w' hw' => hloc w' (List.mem_cons_of_mem _ hw')
    by_cases hV : w.supp ⊆ V
    · by_cases hU : w.supp ⊆ U
      · simp only [applyList, List.foldl_cons, hV, dite_true, hU, dite_true]
        have := ih hpw' hloc' ((w.toGate hV).apply τ)
        unfold applyList at this
        rw [this]
        have href : restrictState hUV ((w.toGate hV).apply τ) =
            (w.toGate hU).apply (restrictState hUV τ) := by
          apply QState.ext
          exact gateChannel_restrict_contains (w.toGate hV).supp_subset w.fwd hUV hU τ.val
        rw [href]
      · have hdisj : Disjoint w.supp T := (hloc w List.mem_cons_self hV).resolve_left hU
        simp only [applyList, List.foldl_cons, hV, dite_true, hU, dite_false]
        have hcomm := applyList_comm_gate (w.toGate hV) ws
          (fun w' hw' _ => hw w' hw') τ
        have := ih hpw' hloc' τ
        unfold applyList at hcomm this
        rw [hcomm]
        rw [← this]
        apply QState.ext
        exact gateChannel_restrict_disjoint (w.toGate hV).supp_subset w.fwd
          (hTU.trans hUV) hdisj _
    · have hU : ¬ w.supp ⊆ U := fun h => hV (h.trans hUV)
      simp only [applyList, List.foldl_cons, hV, dite_false, hU, dite_false]
      exact ih hpw' hloc' τ

/-- One layer: the marginal on `T` after a local layer is computed on any region `Q`
containing the light-cone neighbourhood `T^{+s}`. -/
theorem layer_marginal {lc : LightCone Ω} (L : GlobalLayer H) (hL : ∀ g ∈ L.gates, g.Local lc)
    {T Q V : Finset Ω} (hTQ : T ⊆ Q) (hQV : Q ⊆ V) (hnb : lc.nb T ⊆ Q)
    (τ : QState (Basis H V)) :
    restrictState (hTQ.trans hQV) ((L.restrict V).apply τ) =
      restrictState hTQ ((L.restrict Q).apply (restrictState hQV τ)) := by
  rw [GlobalLayer.restrict_apply, GlobalLayer.restrict_apply]
  have e : applyList Q (L.insideList Q) (restrictState hQV τ) =
      applyList Q (L.insideList V) (restrictState hQV τ) := by
    rw [applyList_filter Q (L.insideList V)]
    refine applyList_perm ?_ (L.insideList_pairwise Q) _
    classical
    refine List.perm_of_nodup_nodup_toFinset_eq (L.insideList_nodup Q)
      ((L.insideList_nodup V).filter _) ?_
    ext g
    simp only [List.mem_toFinset, List.mem_filter, L.mem_insideList, decide_eq_true_eq]
    exact ⟨fun h => ⟨⟨h.1, h.2.trans hQV⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [e]
  refine applyList_marginal hTQ hQV _ (L.insideList_pairwise V) ?_ τ
  intro w hw _
  have hwg := (L.mem_insideList.mp hw).1
  by_cases hne : (w.supp ∩ T).Nonempty
  · exact Or.inl ((hL w hwg T hne).trans hnb)
  · right
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact Finset.disjoint_iff_inter_eq_empty.mpr hne

/-- **Marginal locality of a finite-depth circuit**: the marginal on `T` of the circuit
applied on `V` can be computed on any intermediate region `U ⊇ T^{+ℓ}`. -/
theorem evolve_marginal {lc : LightCone Ω} (c : List (GlobalLayer H))
    (hc : ∀ L ∈ c, ∀ g ∈ L.gates, g.Local lc) {T U V : Finset Ω} (hTU : T ⊆ U) (hUV : U ⊆ V)
    (hit : lc.iter c.length T ⊆ U) (σ : QState (Basis H V)) :
    restrictState (hTU.trans hUV) (evolve c V σ) =
      restrictState hTU (evolve c U (restrictState hUV σ)) := by
  induction c using List.reverseRecOn generalizing T with
  | nil =>
    simp only [evolve, List.map_nil, Layer.applyCircuit_nil, restrictState_trans]
  | append_singleton c L ih =>
    have hev : ∀ (W : Finset Ω) (ρ : QState (Basis H W)),
        evolve (c ++ [L]) W ρ = (L.restrict W).apply (evolve c W ρ) := by
      intro W ρ
      simp [evolve, Layer.applyCircuit, Layer.apply, List.foldl_append]
    have hcc : ∀ L' ∈ c, ∀ g ∈ L'.gates, g.Local lc :=
      fun L' hL' => hc L' (List.mem_append_left _ hL')
    have hLL : ∀ g ∈ L.gates, g.Local lc :=
      hc L (List.mem_append_right _ (List.mem_singleton_self _))
    have hit' : lc.iter c.length (lc.nb T) ⊆ U := by
      rw [← LightCone.iter_succ]
      simpa using hit
    have hTQ : T ⊆ lc.nb T := lc.subset_nb T
    have hQU : lc.nb T ⊆ U := (lc.subset_iter c.length (lc.nb T)).trans hit'
    rw [hev, hev, layer_marginal L hLL hTQ (hQU.trans hUV) (Finset.Subset.refl _) _,
      ih hcc hQU hit']
    rw [layer_marginal L hLL hTQ hQU (Finset.Subset.refl _) _]

/-- The image of a global state under a finite-depth circuit, defined marginal by marginal:
the `X`-marginal is that of the circuit applied on `X^{+ℓ}`. -/
def circuitImage (lc : LightCone Ω) (c : List (GlobalLayer H))
    (hc : ∀ L ∈ c, ∀ g ∈ L.gates, g.Local lc) (g : GlobalState H) : GlobalState H where
  state X := restrictState (lc.subset_iter c.length X)
    (evolve c (lc.iter c.length X) (g.state (lc.iter c.length X)))
  consistent := by
    intro Y X h
    show restrictState h (restrictState (lc.subset_iter c.length Y)
      (evolve c (lc.iter c.length Y) (g.state (lc.iter c.length Y)))) =
      restrictState (lc.subset_iter c.length X)
        (evolve c (lc.iter c.length X) (g.state (lc.iter c.length X)))
    rw [restrictState_trans]
    rw [evolve_marginal c hc (T := X) (lc.subset_iter c.length X)
      (lc.iter_mono c.length h) (Finset.Subset.refl _)]
    rw [g.consistent]

theorem circuitImage_isCircuitImage (lc : LightCone Ω) (c : List (GlobalLayer H))
    (hc : ∀ L ∈ c, ∀ g ∈ L.gates, g.Local lc) (g : GlobalState H) :
    IsCircuitImage lc c g (circuitImage lc c hc g) := by
  intro V X hXV hit
  show _ = restrictState (lc.subset_iter c.length X)
    (evolve c (lc.iter c.length X) (g.state (lc.iter c.length X)))
  rw [evolve_marginal c hc (T := X) (lc.subset_iter c.length X) hit (Finset.Subset.refl _),
    g.consistent]

/-- The image under a circuit is unique. -/
theorem IsCircuitImage.unique {lc : LightCone Ω} {c : List (GlobalLayer H)}
    {g g₁ g₂ : GlobalState H} (h₁ : IsCircuitImage lc c g g₁) (h₂ : IsCircuitImage lc c g g₂) :
    g₁ = g₂ := by
  apply GlobalState.ext
  intro X
  rw [← h₁ (lc.iter c.length X) X (lc.subset_iter c.length X) (Finset.Subset.refl _),
    ← h₂ (lc.iter c.length X) X (lc.subset_iter c.length X) (Finset.Subset.refl _)]


/-- A fixed depth and the corresponding circuits on every finite host register. -/
structure WindowCircuit (H : Ω → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] where
  depth : ℕ
  layers : ∀ V : Finset Ω, List (Layer H V)
  length_layers : ∀ V, (layers V).length = depth

def WindowCircuit.Local (c : WindowCircuit H) (lc : LightCone Ω) : Prop :=
  ∀ V, ∀ L ∈ c.layers V, L.Local lc

/-- A global image agrees with each finite computation containing the light cone. -/
def WindowCircuit.IsImage (c : WindowCircuit H) (lc : LightCone Ω) (g g' : GlobalState H) : Prop :=
  ∀ (V X : Finset Ω) (hXV : X ⊆ V), lc.iter c.depth X ⊆ V →
    restrictState hXV (Layer.applyCircuit (c.layers V) (g.state V)) = g'.state X

def globalWindows (c : List (GlobalLayer H)) : WindowCircuit H :=
  ⟨c.length, fun V => c.map (fun L => L.restrict V), fun _ => List.length_map _⟩

theorem globalWindows_local {lc : LightCone Ω} {c : List (GlobalLayer H)}
    (hc : ∀ L ∈ c, ∀ g ∈ L.gates, g.Local lc) : (globalWindows c).Local lc := by
  intro V L hL
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hL
  exact l.restrict_local (hc l hl) V

end GlobalCircuits

/-! ### Circuit invariance of geometric extendibility of global states -/

section GlobalSourceTheorem

open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.MicroRecipe

variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}


/-- **Circuit invariance for geometrically extendible global states.**  `c` is a
finite-depth circuit of `ℓ = c.length` layers, each gate of light-cone size `s`, and `g'` is
its image of `g`.  If every configuration `q'` of `Γ'` dominates (in the sense of
`circuit_invariance`, with `ρ = ℓ s`) some configuration `q` of `Γ`, then extendibility
of `g` on `Γ` implies extendibility of `g'` on `Γ'`. -/
theorem WindowCircuit.invariance {s : ℝ} (hs : 0 ≤ s)
    (c : WindowCircuit H.siteBasis)
    (hc : c.Local (siteCone H s hs))
    {g g' : GlobalState H.siteBasis} (himg : c.IsImage (siteCone H s hs) g g')
    {Γ Γ' : Set (Configuration E)}
    (hdom : ∀ q' ∈ Γ', ∃ q ∈ Γ,
      NbSub (2 * (c.depth * s)) q.input q'.input ∧
      NbSub (2 * (c.depth * s)) q.discardedSide q'.discardedSide ∧
      q'.C ⊆ q.C ∧
      NbSub (2 * (c.depth * s)) q.support q'.support ∧
      NbSub s q.C q.support)
    (hg : GlobalSource.IsExtendible g Γ) : GlobalSource.IsExtendible g' Γ' := by
  intro q' hq'Γ hb'
  obtain ⟨q, hqΓ, hBE, hDE, hC, hsupp, hnbC⟩ := hdom q' hq'Γ
  have hρ : 0 ≤ (c.depth : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) hs
  have hρ2 : 0 ≤ 2 * ((c.depth : ℝ) * s) := by linarith
  have hb : Bornology.IsBounded q.support := hb'.subset (NbSub.subset hρ2 hsupp)
  let W : Set E := cthickening ((c.depth : ℝ) * s) q'.support
  have hW : Bornology.IsBounded W := hb'.cthickening
  have hV : NbSub ((c.depth : ℝ) * s) q'.support W :=
    fun x hx y hy => mem_cthickening_of_dist_le y x _ _ hx hy
  have hq'W : q'.support ⊆ W := NbSub.subset hρ hV
  have hlen : (c.layers (H.regionSites W hW)).length = c.depth :=
    c.length_layers _
  have key := circuit_invariance_geometric hs hW (c.layers (H.regionSites W hW))
    (hc _)
    hb hb' (q := q) (q' := q')
    (by rw [hlen]; exact hBE) (by rw [hlen]; exact hDE) hC
    (by rw [hlen]; exact hsupp) hnbC (by rw [hlen]; exact hV)
    (g.state (H.regionSites W hW))
    (by
      intro q'' hq'' hgeom
      cases hq''
      exact (GlobalSource.IsExtendible.finiteSource hg hW) q hqΓ hgeom)
  have hext := key q' rfl hq'W
  have hXV : (q'.ambientConfiguration H hb').support ⊆ H.regionSites W hW :=
    q'.ambientConfiguration_support_subset H hb' hW hq'W
  have hit : (siteCone H s hs).iter c.depth (q'.ambientConfiguration H hb').support ⊆
      H.regionSites W hW := by
    intro i hi
    obtain ⟨j, hj, hd⟩ := exists_of_mem_iter hs _ _ i hi
    exact (H.mem_regionSites W hW i).mpr
      (hV _ ((Configuration.mem_ambientConfiguration_support q' H hb' j).mp hj) _ hd)
  have himg' := himg (H.regionSites W hW) _ hXV hit
  rw [← himg']
  exact hext

/-- Specialization to the disjoint-support global layer presentation. -/
theorem circuit_invariance_globalSource {s : ℝ} (hs : 0 ≤ s)
    (c : List (GlobalLayer H.siteBasis))
    (hc : ∀ L ∈ c, ∀ g ∈ L.gates, g.Local (siteCone H s hs))
    {g g' : GlobalState H.siteBasis} (himg : IsCircuitImage (siteCone H s hs) c g g')
    {Γ Γ' : Set (Configuration E)}
    (hdom : ∀ q' ∈ Γ', ∃ q ∈ Γ,
      NbSub (2 * (c.length * s)) q.input q'.input ∧
      NbSub (2 * (c.length * s)) q.discardedSide q'.discardedSide ∧
      q'.C ⊆ q.C ∧
      NbSub (2 * (c.length * s)) q.support q'.support ∧
      NbSub s q.C q.support)
    (hg : GlobalSource.IsExtendible g Γ) : GlobalSource.IsExtendible g' Γ' := by
  exact WindowCircuit.invariance hs (globalWindows c) (globalWindows_local hc) himg hdom hg

end GlobalSourceTheorem

/-! ### The manuscript theorem -/

section Manuscript

open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.MicroRecipe
open ExtendibilityPaper.ManuscriptLargeScale

/-- **Circuit invariance for extendible states** (manuscript `thm:circuit-invariance-global`).

The constant `C` (depending only on the dimension) is that of the larger-scale theorem T10
(`ManuscriptLargeScale.larger_micro_ratio_bound`); the manuscript's
`c^{(α)} = s^{(α/2)}` is `2 C / α` with `α = r₀ / r₁`.  The state `g` is extendible on
scale `(r₀, r₁)` with `r₀ ≪ r₁` (`r₀ ≤ micro · r₁`); `c` is a finite-depth circuit of
`ℓ` layers with gates of light-cone size `s`, of light-cone radius `r_U`
(`s ≤ r_U`, `ℓ s ≤ r_U`); `g'` is its image of `g`.  Then `g'` is extendible on every
`Λ(r₀', r₁')` with `r₀'/r₁' = r₀/r₁`, `r₀' ≥ c^{(α)} r₀` and `r₀' ≥ 6 r_U`.

The proof uses the finite-window gates and their light cone. In each
finite layer the gates commute, and their supports may overlap. -/
theorem WindowCircuit.invariance_at_scales (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (D : SphereDegree (Ambient (n + 1))) (H : AmbientSpinSystem.{0, u} (Ambient (n + 1)))
      (g : GlobalState H.siteBasis) (r₀ r₁ : ℝ), 0 < r₀ → 0 < r₁ →
      r₀ ≤ (MainScales.constants (n + 1)).microscopic * r₁ →
      ManuscriptMicroExtendible D H g r₀ r₁ →
    ∀ (s rU : ℝ) (hs : 0 ≤ s) (c : WindowCircuit H.siteBasis),
      c.Local (siteCone H s hs) →
      s ≤ rU → c.depth * s ≤ rU →
    ∀ g' : GlobalState H.siteBasis, c.IsImage (siteCone H s hs) g g' →
    ∀ r₀' r₁' : ℝ, 0 < r₁' → r₀' / r₁' = r₀ / r₁ →
      (2 * C / (r₀ / r₁)) * r₀ ≤ r₀' → 6 * rU ≤ r₀' →
      ManuscriptMicroExtendible D H g' r₀' r₁' := by
  obtain ⟨C, hC, hT⟩ := ManuscriptLargeScale.larger_micro_ratio_bound.{u} n
  refine ⟨C, hC, ?_⟩
  intro D H g r₀ r₁ hr₀ hr₁ hmicro hg s rU hs c hc hsr hρ g' himg r₀' r₁' hr₁' hratio hc0 h6
  set α : ℝ := r₀ / r₁ with hα
  have hαpos : 0 < α := div_pos hr₀ hr₁
  have hα2 : 0 < α / 2 := by linarith
  have hr₀'α : r₀' = α * r₁' := (div_eq_iff hr₁'.ne').mp hratio
  -- the threshold: r₁' ≥ (C / (α/2)) r₁
  have hR : (C / (α / 2)) * r₁ ≤ r₁' := by
    have h1 : (2 * C / α) * r₀ = 2 * C * r₁ := by
      rw [hα]; field_simp
    have h2 : 2 * C * r₁ ≤ α * r₁' := by rw [← hr₀'α, ← h1]; exact hc0
    have h3 : C / (α / 2) * r₁ = (2 * C * r₁) / α := by field_simp
    rw [h3, div_le_iff₀ hαpos]
    linarith
  have hg2 : ManuscriptMicroExtendible D H g (α / 2 * r₁') r₁' :=
    hT (α / 2) hα2 D H g r₀ r₁ r₁' hr₀ hr₁ hmicro hR hg
  have hr₀'pos : 0 < r₀' := by rw [hr₀'α]; exact mul_pos hαpos hr₁'
  have ha : α / 2 * r₁' = r₀' / 2 := by rw [hr₀'α]; ring
  rw [ha] at hg2
  -- dominance of the configurations `λ(r₀', f)` over `λ(r₀'/2, f)`
  refine WindowCircuit.invariance hs c hc himg
    (Γ := manuscriptConfigurations n D (r₀' / 2) r₁') ?_ hg2
  rintro q' ⟨P, rfl⟩
  have hρnn : 0 ≤ (c.depth : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) hs
  have hs_lt : s < r₀' / 2 := by linarith
  refine ⟨manuscriptPairConfiguration D P (r₀' / 2), ⟨P, rfl⟩, ?_⟩
  rw [manuscriptPairConfiguration_eq, manuscriptPairConfiguration_eq]
  exact circuit_data P hs_lt (by linarith) (by linarith) (by linarith)

/-- Specialization to the original disjoint-support presentation. -/
theorem circuit_invariance_global (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (D : SphereDegree (Ambient (n + 1))) (H : AmbientSpinSystem.{0, u} (Ambient (n + 1)))
      (g : GlobalState H.siteBasis) (r₀ r₁ : ℝ), 0 < r₀ → 0 < r₁ →
      r₀ ≤ (MainScales.constants (n + 1)).microscopic * r₁ →
      ManuscriptMicroExtendible D H g r₀ r₁ →
    ∀ (s rU : ℝ) (hs : 0 ≤ s) (c : List (GlobalLayer H.siteBasis)),
      (∀ L ∈ c, ∀ γ ∈ L.gates, γ.Local (siteCone H s hs)) →
      s ≤ rU → c.length * s ≤ rU →
    ∀ g' : GlobalState H.siteBasis, IsCircuitImage (siteCone H s hs) c g g' →
    ∀ r₀' r₁' : ℝ, 0 < r₁' → r₀' / r₁' = r₀ / r₁ →
      (2 * C / (r₀ / r₁)) * r₀ ≤ r₀' → 6 * rU ≤ r₀' →
      ManuscriptMicroExtendible D H g' r₀' r₁' := by
  obtain ⟨C, hC, hmain⟩ := WindowCircuit.invariance_at_scales.{u} n
  refine ⟨C, hC, ?_⟩
  intro D H g r₀ r₁ hr₀ hr₁ hmicro hg s rU hs c hc hsr hρ g' himg
  exact hmain D H g r₀ r₁ hr₀ hr₁ hmicro hg s rU hs (globalWindows c)
    (globalWindows_local hc) hsr hρ g' himg

/-- The class `𝒞` of the manuscript: global states that are extendible on `Λ(r₀, r₁)` for
some pair of scales `r₀ ≪ r₁` (`r₀ ≤ micro · r₁`), possibly depending on the state. -/
def ExtendibleOnSomeScale {n : ℕ} (D : SphereDegree (Ambient (n + 1)))
    (H : AmbientSpinSystem.{0, u} (Ambient (n + 1))) (g : GlobalState H.siteBasis) : Prop :=
  ∃ r₀ r₁ : ℝ, 0 < r₀ ∧ 0 < r₁ ∧
    r₀ ≤ (MainScales.constants (n + 1)).microscopic * r₁ ∧
    ManuscriptMicroExtendible D H g r₀ r₁

/-- **Circuit-invariant class** (manuscript `cor:circ-invariant-class`): the class of
states extendible on some scale is closed under finite-depth local circuits
whose finite-window layers have the stated light cone. -/
theorem WindowCircuit.invariant_class {n : ℕ} (D : SphereDegree (Ambient (n + 1)))
    (H : AmbientSpinSystem.{0, u} (Ambient (n + 1))) (g : GlobalState H.siteBasis)
    (s rU : ℝ) (hs : 0 ≤ s) (c : WindowCircuit H.siteBasis)
    (hc : c.Local (siteCone H s hs)) (hsr : s ≤ rU)
    (hρ : c.depth * s ≤ rU) (g' : GlobalState H.siteBasis)
    (himg : c.IsImage (siteCone H s hs) g g')
    (hg : ExtendibleOnSomeScale D H g) :
    ExtendibleOnSomeScale D H g' := by
  obtain ⟨C, hC, hmain⟩ := WindowCircuit.invariance_at_scales.{u} n
  obtain ⟨r₀, r₁, hr₀, hr₁, hmicro, hext⟩ := hg
  set α : ℝ := r₀ / r₁ with hα
  have hαpos : 0 < α := div_pos hr₀ hr₁
  have hαμ : α ≤ (MainScales.constants (n + 1)).microscopic := by
    rw [hα, div_le_iff₀ hr₁]; exact hmicro
  set r₀' : ℝ := max ((2 * C / α) * r₀) (6 * rU) with hr₀'
  have hpos : 0 < r₀' :=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set r₁' : ℝ := r₀' / α with hr₁'
  have hr₁'pos : 0 < r₁' := div_pos hpos hαpos
  have hratio : r₀' / r₁' = r₀ / r₁ := by
    rw [hr₁', ← hα]; field_simp
  refine ⟨r₀', r₁', hpos, hr₁'pos, ?_, ?_⟩
  · calc r₀' = α * r₁' := by rw [hr₁']; field_simp
      _ ≤ (MainScales.constants (n + 1)).microscopic * r₁' :=
        mul_le_mul_of_nonneg_right hαμ hr₁'pos.le
  · exact hmain D H g r₀ r₁ hr₀ hr₁ hmicro hext s rU hs c hc hsr hρ g' himg r₀' r₁' hr₁'pos
      hratio (le_max_left _ _) (le_max_right _ _)

/-- Closure for the original disjoint-support presentation. -/
theorem circuit_invariant_class {n : ℕ} (D : SphereDegree (Ambient (n + 1)))
    (H : AmbientSpinSystem.{0, u} (Ambient (n + 1))) (g : GlobalState H.siteBasis)
    (s rU : ℝ) (hs : 0 ≤ s) (c : List (GlobalLayer H.siteBasis))
    (hc : ∀ L ∈ c, ∀ γ ∈ L.gates, γ.Local (siteCone H s hs)) (hsr : s ≤ rU)
    (hρ : c.length * s ≤ rU) (g' : GlobalState H.siteBasis)
    (himg : IsCircuitImage (siteCone H s hs) c g g')
    (hg : ExtendibleOnSomeScale D H g) :
    ExtendibleOnSomeScale D H g' := by
  exact WindowCircuit.invariant_class D H g s rU hs (globalWindows c) (globalWindows_local hc)
    hsr hρ g' himg hg

end Manuscript

end ExtendibilityPaper.CircuitGlobal

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance.gateChannel_entry,
      ``ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance.gateChannel_comm_of_disjoint,
      ``ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance.Gate.apply_comm_of_disjoint,
      ``ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance.Layer.ofDisjoint,
      ``ExtendibilityPaper.LocallyRecoverable.transport_general,
      ``ExtendibilityPaper.locallyRecoverable_reindex_iff,
      ``ExtendibilityPaper.purifiableAux,
      ``ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance.purifiableOn_iff_locallyPurifiable,
      ``ExtendibilityPaper.CircuitGlobal.circuit_invariance_geometric,
      ``ExtendibilityPaper.CircuitGlobal.circuit_data,
      ``ExtendibilityPaper.CircuitGlobal.GlobalLayer.restrict_apply,
      ``ExtendibilityPaper.CircuitGlobal.applyList_marginal,
      ``ExtendibilityPaper.CircuitGlobal.layer_marginal,
      ``ExtendibilityPaper.CircuitGlobal.evolve_marginal,
      ``ExtendibilityPaper.CircuitGlobal.circuitImage_isCircuitImage,
      ``ExtendibilityPaper.CircuitGlobal.IsCircuitImage.unique,
      ``ExtendibilityPaper.CircuitGlobal.circuit_invariance_globalSource,
      ``ExtendibilityPaper.CircuitGlobal.circuit_invariance_global,
      ``ExtendibilityPaper.CircuitGlobal.circuit_invariant_class] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
