import ExtendibilityPaper.Quantum.MicroMonotonicity
import ExtendibilityPaper.Quantum.FiniteSystemLocality
import Lean.Util.CollectAxioms

/-!
# Circuit invariance of local extendibility and purifiability (finite systems)

Manuscript: `thm:circuit-invariance-A0` and `thm:circuit-invariance`
(`main.tex` ~603 and ~618), together with the basic invariance of
`(B,C,D,E)`-extendibility under unitaries supported in `B`, `C`, `D`, `E` or outside
`BCDE` (proof of `thm:circuit-invariance`), on concrete finite spin systems
(`FiniteLocalAxioms.Configuration`, `Extendible`).

## Contents

* `gateChannel`, `Gate`: a local channel on sites `S ⊆ V` extended by the identity
  to the finite source region `V`; a `Gate` carries a two-sided channel inverse
  (`Gate.ofUnitary` for conjugation by `U`, inverse `U†`).  Locality lemmas:
  `gateChannel_restrict_disjoint` (marginal on a region disjoint from `S`
  is unchanged), `gateChannel_restrict_contains` (marginal on a region containing
  `S` is acted on by the gate restricted to that region).
* `LocallyRecoverable.transport`: a recovery map `R` for `σ` yields `Go ∘ R ∘ Gi`
  for `σ'`, whenever `σ` and `σ'` are related by a channel `Φ'` that
  intertwines the readouts (`Gi`, `Go` local channels).
* `Gate.extendible_apply_iff`: **basic invariance** -- for a gate supported in
  `B`, `C`, `D`, `E` or disjoint from `BCDE`, extendibility of the actual
  `BCDE` marginal is unchanged.  `ExtendibleOn p V σ` packages "the `p`-reference of
  a state on the larger source `V` is extendible".
* `Layer`, `applyCircuit`: layers of *commuting* gates (the manuscript's hypothesis)
  and circuits; `LightCone` (abstract thickening `X ↦ X^{+s}` with monotonicity,
  extensivity, union; `LightCone.ofRel` is the relational/metric model);
  `Gate.Local lc g`: `supp g` meets `X` ⇒ `supp g ⊆ X^{+s}`.
  `X^{+ℓ s}` is `lc.iter ℓ X`.
* `Layer.extendibleOn_of_classes`: three-phase reordering lemma (the
  `U₀,U₁ / U₂ / U₃` splitting in the manuscript proof).
* `Layer.extendibleOn_step`, `Layer.extendibleOn_circuit` (= `circuit_invariance`):
  the circuit-invariance theorem for extendibility, with the manuscript's hypotheses
  `(BE)^{+2r} ⊆ B'E'`, `(DE)^{+2r} ⊆ D'E'`, `C' ⊆ C`, `(BCDE)^{+2r} ⊆ B'C'D'E'`,
  `C^{+s} ⊆ BCDE`.  `ℓ > 1` is proved by induction on the list of layers (not
  via a separate "ℓ times the one-layer case" argument): the intermediate
  configuration is `ofCovers (BE^{+2s}) (DE^{+2s}) C`.
* `Layer.purifiableOn_step`, `Layer.purifiableOn_circuit`: the A0 version, for the
  configuration `puri B C` (`D = E = ∅`) with hypotheses
  `B^{+r} ⊆ B'`, `C' ⊆ C`, `(BC)^{+r} ⊆ B'C'`, `C^{+s} ⊆ BC`.

Deviations from the printed statement: the state lives on an arbitrary finite
source `V` containing the support of the target configuration (hence containing
`(B'C'D'E')^{+r}` when the printed hypothesis is imposed); gates are channels with
channel inverses (unitary gates are the special case `Gate.ofUnitary`); disjoint
supports are not required but commutation within a layer is (as in the manuscript).
-/

set_option linter.unusedSimpArgs false

noncomputable section

open Matrix

namespace ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance

open FiniteSystem

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {S V : Finset Ω}

theorem sdiff_union_subset' (h : S ⊆ V) : V \ S ∪ S ⊆ V :=
  Finset.union_subset Finset.sdiff_subset h

theorem subset_sdiff_union' (h : S ⊆ V) : V ⊆ V \ S ∪ S :=
  (Finset.sdiff_union_of_subset h).ge

/-- A channel acting on the sites `S`, extended by the identity to `V ⊇ S`. -/
def gateChannel (h : S ⊆ V) (R : QChannel (Basis H S) (Basis H S)) :
    QChannel (Basis H V) (Basis H V) :=
  (restriction (H := H) (subset_sdiff_union' h)).comp
    ((extendOnUnion (H := H) (Finset.sdiff_disjoint (s := S) (t := V))
        (Finset.sdiff_disjoint (s := S) (t := V)) R).comp
      (restriction (H := H) (sdiff_union_subset' h)))

theorem gateChannel_apply (h : S ⊆ V) (R : QChannel (Basis H S) (Basis H S))
    (X : Operator (Basis H V)) :
    (gateChannel h R).toLinearMap X =
      (restriction (H := H) (subset_sdiff_union' h)).toLinearMap
        ((extendOnUnion (H := H) (Finset.sdiff_disjoint (s := S) (t := V))
          (Finset.sdiff_disjoint (s := S) (t := V)) R).toLinearMap
          ((restriction (H := H) (sdiff_union_subset' h)).toLinearMap X)) := rfl

/-- A gate does not change the marginal on a region disjoint from its support. -/
theorem gateChannel_restrict_disjoint (h : S ⊆ V) (R : QChannel (Basis H S) (Basis H S))
    {T : Finset Ω} (hT : T ⊆ V) (hST : Disjoint S T) (X : Operator (Basis H V)) :
    (restriction (H := H) hT).toLinearMap ((gateChannel h R).toLinearMap X) =
      (restriction (H := H) hT).toLinearMap X := by
  have hTD : T ⊆ V \ S := fun x hx =>
    Finset.mem_sdiff.mpr ⟨hT hx, fun hxS => Finset.disjoint_left.mp hST hxS hx⟩
  have h1 := extendOnUnion_restrict_exterior_only (H := H)
    (Finset.sdiff_disjoint (s := S) (t := V)) (Finset.sdiff_disjoint (s := S) (t := V))
    hTD R ((restriction (H := H) (sdiff_union_subset' h)).toLinearMap X)
  rw [gateChannel_apply, restriction_comp, h1, restriction_comp]

/-- A gate commutes with restriction to any region containing its support. -/
theorem gateChannel_restrict_contains (h : S ⊆ V) (R : QChannel (Basis H S) (Basis H S))
    {T : Finset Ω} (hT : T ⊆ V) (hST : S ⊆ T) (X : Operator (Basis H V)) :
    (restriction (H := H) hT).toLinearMap ((gateChannel h R).toLinearMap X) =
      (gateChannel hST R).toLinearMap ((restriction (H := H) hT).toLinearMap X) := by
  have hJD : T \ S ⊆ V \ S := Finset.sdiff_subset_sdiff hT (Finset.Subset.refl S)
  have h1 := extendOnUnion_restrict_exterior (H := H)
    (Finset.sdiff_disjoint (s := S) (t := V)) (Finset.sdiff_disjoint (s := S) (t := V))
    hJD R ((restriction (H := H) (sdiff_union_subset' h)).toLinearMap X)
  have h2 := restriction_comp (H := H) (Finset.union_subset_union hJD (Finset.Subset.refl S) :
      T \ S ∪ S ⊆ V \ S ∪ S) (subset_sdiff_union' hST)
    ((extendOnUnion (H := H) (Finset.sdiff_disjoint (s := S) (t := V))
      (Finset.sdiff_disjoint (s := S) (t := V)) R).toLinearMap
      ((restriction (H := H) (sdiff_union_subset' h)).toLinearMap X))
  rw [gateChannel_apply, restriction_comp, ← h2, h1, gateChannel_apply hST,
    restriction_comp, restriction_comp]

theorem ancilla_left_inverse {A B' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B'] [DecidableEq B'] (D : Type*) [Fintype D] [DecidableEq D]
    (R : QChannel A B') (R' : QChannel B' A)
    (hRR : ∀ X, R'.toLinearMap (R.toLinearMap X) = X) (Z : Operator (D × A)) :
    (R'.ancilla D).toLinearMap ((R.ancilla D).toLinearMap Z) = Z := by
  have hcomp : R'.toLinearMap ∘ₗ R.toLinearMap = LinearMap.id := LinearMap.ext hRR
  have h := Matrix.idTensorMapLM_comp (δ := D) R.toLinearMap R'.toLinearMap
  rw [hcomp, Matrix.idTensorMapLM_id] at h
  exact congrArg (fun f => f Z) h.symm

theorem extendOnUnion_left_inverse {D K : Finset Ω} (hDK : Disjoint D K)
    (R R' : QChannel (Basis H K) (Basis H K))
    (hRR : ∀ X, R'.toLinearMap (R.toLinearMap X) = X) (X : Operator (Basis H (D ∪ K))) :
    (extendOnUnion hDK hDK R').toLinearMap ((extendOnUnion hDK hDK R).toLinearMap X) = X := by
  apply reindex_injective (unionSplit (H := H) hDK)
  rw [extendOnUnion_tensor, extendOnUnion_tensor]
  exact ancilla_left_inverse (Basis H D) R R' hRR _

/-- Mutually inverse local channels give mutually inverse gates. -/
theorem gateChannel_left_inverse (h : S ⊆ V) (R R' : QChannel (Basis H S) (Basis H S))
    (hRR : ∀ X, R'.toLinearMap (R.toLinearMap X) = X) (X : Operator (Basis H V)) :
    (gateChannel h R').toLinearMap ((gateChannel h R).toLinearMap X) = X := by
  have hmid : ∀ Y : Operator (Basis H (V \ S ∪ S)),
      (restriction (H := H) (sdiff_union_subset' h)).toLinearMap
        ((restriction (H := H) (subset_sdiff_union' h)).toLinearMap Y) = Y := by
    intro Y
    rw [restriction_comp]
    exact restriction_self Y
  rw [gateChannel_apply h R', gateChannel_apply h R, hmid,
    extendOnUnion_left_inverse _ R R' hRR, restriction_comp]
  exact restriction_self X

end ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance

namespace ExtendibilityPaper

variable {A B C : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

/-- Transport of a recovery map along a channel `Φ'` that carries the new
reference `σ'` to the old one `σ`.  The new recovery map is
`Go ∘ R ∘ Gi`; only the intertwining relations for `Φ'` are needed. -/
theorem LocallyRecoverable.transport {σ σ' : QState A} (i : QChannel A B) (o : QChannel A C)
    (Φ' : QChannel A A) (Gi : QChannel B B) (Go : QChannel C C)
    (hσ : Φ'.mapState σ' = σ)
    (hi : ∀ X, i.toLinearMap (Φ'.toLinearMap X) = Gi.toLinearMap (i.toLinearMap X))
    (ho : ∀ X, Go.toLinearMap (o.toLinearMap (Φ'.toLinearMap X)) = o.toLinearMap X)
    (h : LocallyRecoverable σ i o) : LocallyRecoverable σ' i o := by
  obtain ⟨R, hR⟩ := h
  refine ⟨Go.comp (R.comp Gi), ?_⟩
  let ρ : QState (A × A) := (Φ'.ancilla A).mapState σ'.purification
  have hmargin : Matrix.partialTraceLeft ρ.val = σ.val := by
    change Matrix.partialTraceLeft (Matrix.idTensorMapLM Φ'.toLinearMap
      (canonicalPurification σ')) = σ.val
    have := FiniteSystem.ancilla_traceLeft Φ' (canonicalPurification σ')
    rw [canonicalPurification_marginal] at this
    rw [← hσ]
    exact this
  have hext := hR.on_extension ρ.val ρ.positive hmargin
  have hi' : i.toLinearMap ∘ₗ Φ'.toLinearMap = Gi.toLinearMap ∘ₗ i.toLinearMap :=
    LinearMap.ext hi
  have ho' : Go.toLinearMap ∘ₗ (o.toLinearMap ∘ₗ Φ'.toLinearMap) = o.toLinearMap :=
    LinearMap.ext ho
  have hρ : ρ.val = Matrix.idTensorMapLM Φ'.toLinearMap (canonicalPurification σ') := rfl
  rw [hρ] at hext
  change Matrix.idTensorMapLM ((Go.comp (R.comp Gi)).toLinearMap.comp i.toLinearMap)
      (canonicalPurification σ') = Matrix.idTensorMapLM o.toLinearMap (canonicalPurification σ')
  have hlin : (Go.comp (R.comp Gi)).toLinearMap ∘ₗ i.toLinearMap =
      Go.toLinearMap ∘ₗ (R.toLinearMap ∘ₗ (i.toLinearMap ∘ₗ Φ'.toLinearMap)) := by
    rw [hi']
    rfl
  rw [hlin, Matrix.idTensorMapLM_comp, Matrix.idTensorMapLM_comp, Matrix.idTensorMapLM_comp]
  change Matrix.idTensorMapLM Go.toLinearMap (Matrix.idTensorMap R.toLinearMap
    (Matrix.idTensorMap i.toLinearMap (Matrix.idTensorMapLM Φ'.toLinearMap
      (canonicalPurification σ')))) = _
  rw [hext]
  have := congrArg (fun f => Matrix.idTensorMapLM (δ := A) f (canonicalPurification σ')) ho'
  simp only [Matrix.idTensorMapLM_comp, LinearMap.comp_apply] at this
  exact this

end ExtendibilityPaper

namespace ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance

open FiniteSystem

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- Conjugation `X ↦ U X U†` by a unitary matrix, as a physical channel. -/
def unitaryChannel {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) : QChannel α α where
  toLinearMap := singleKrausMap (U : Matrix α α ℂ)
  cptp := singleKrausMap_isKrausCPTP _ (by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp U.2)

theorem unitaryChannel_apply {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (X : Operator α) :
    (unitaryChannel U).toLinearMap X = (U : Matrix α α ℂ) * X * (U : Matrix α α ℂ)ᴴ := rfl

theorem unitaryChannel_inv {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (X : Operator α) :
    (unitaryChannel U⁻¹).toLinearMap ((unitaryChannel U).toLinearMap X) = X := by
  have h1 : (U⁻¹ : Matrix.unitaryGroup α ℂ).1 = star U.1 := rfl
  have h2 : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have h3 : (star U.1)ᴴ = U.1 := by
    rw [← Matrix.star_eq_conjTranspose, star_star]
  have h5 : U.1ᴴ * U.1 = 1 := h2
  rw [unitaryChannel_apply, unitaryChannel_apply, h1, h3]
  calc star U.1 * (U.1 * X * U.1ᴴ) * U.1
      = (star U.1 * U.1) * X * (U.1ᴴ * U.1) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [h2, h5]; simp

/-- A gate on `V`: a local channel on the sites `supp ⊆ V`, with a two-sided
channel inverse (for a unitary gate this is conjugation by `U†`). -/
structure Gate (H : Ω → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
    (V : Finset Ω) where
  supp : Finset Ω
  supp_subset : supp ⊆ V
  fwd : QChannel (Basis H supp) (Basis H supp)
  bwd : QChannel (Basis H supp) (Basis H supp)
  bwd_fwd : ∀ X, bwd.toLinearMap (fwd.toLinearMap X) = X
  fwd_bwd : ∀ X, fwd.toLinearMap (bwd.toLinearMap X) = X

namespace Gate

/-- A unitary gate. -/
def ofUnitary {V : Finset Ω} (S : Finset Ω) (hS : S ⊆ V)
    (U : Matrix.unitaryGroup (Basis H S) ℂ) : Gate H V where
  supp := S
  supp_subset := hS
  fwd := unitaryChannel U
  bwd := unitaryChannel U⁻¹
  bwd_fwd := unitaryChannel_inv U
  fwd_bwd := by
    intro X
    have := unitaryChannel_inv U⁻¹ X
    simpa using this

variable {V : Finset Ω} (g : Gate H V)

/-- The inverse gate. -/
def symm : Gate H V where
  supp := g.supp
  supp_subset := g.supp_subset
  fwd := g.bwd
  bwd := g.fwd
  bwd_fwd := g.fwd_bwd
  fwd_bwd := g.bwd_fwd

/-- The channel on all of `V`. -/
def act : QChannel (Basis H V) (Basis H V) := gateChannel g.supp_subset g.fwd

/-- Apply the gate to a state on `V`. -/
def apply (σ : QState (Basis H V)) : QState (Basis H V) := g.act.mapState σ

theorem symm_apply_apply (σ : QState (Basis H V)) : g.symm.apply (g.apply σ) = σ := by
  apply QState.ext
  exact gateChannel_left_inverse g.supp_subset g.fwd g.bwd g.bwd_fwd σ.val

theorem apply_symm_apply (σ : QState (Basis H V)) : g.apply (g.symm.apply σ) = σ :=
  g.symm.symm_apply_apply σ

/-- The same gate regarded on a smaller ambient region containing its support. -/
def onRegion {T : Finset Ω} (h : g.supp ⊆ T) : Gate H T where
  supp := g.supp
  supp_subset := h
  fwd := g.fwd
  bwd := g.bwd
  bwd_fwd := g.bwd_fwd
  fwd_bwd := g.fwd_bwd

/-- Locality of a gate with respect to a sub-region `T`: if the support is
inside `T` or disjoint from it, then the gate and its inverse act on the
marginal on `T` through mutually inverse channels. -/
theorem local_marginal {T : Finset Ω} (hT : T ⊆ V) (hloc : g.supp ⊆ T ∨ Disjoint g.supp T) :
    ∃ Gf Gb : QChannel (Basis H T) (Basis H T),
      (∀ X, Gb.toLinearMap (Gf.toLinearMap X) = X) ∧
      (∀ X, Gf.toLinearMap (Gb.toLinearMap X) = X) ∧
      (∀ X, (restriction (H := H) hT).toLinearMap (g.act.toLinearMap X) =
        Gf.toLinearMap ((restriction (H := H) hT).toLinearMap X)) ∧
      (∀ X, (restriction (H := H) hT).toLinearMap (g.symm.act.toLinearMap X) =
        Gb.toLinearMap ((restriction (H := H) hT).toLinearMap X)) := by
  rcases hloc with hin | hdisj
  · refine ⟨gateChannel hin g.fwd, gateChannel hin g.bwd,
      gateChannel_left_inverse hin g.fwd g.bwd g.bwd_fwd,
      gateChannel_left_inverse hin g.bwd g.fwd g.fwd_bwd, ?_, ?_⟩
    · intro X
      exact gateChannel_restrict_contains g.supp_subset g.fwd hT hin X
    · intro X
      exact gateChannel_restrict_contains g.supp_subset g.bwd hT hin X
  · refine ⟨QChannel.id, QChannel.id, fun X => rfl, fun X => rfl, ?_, ?_⟩
    · intro X
      exact gateChannel_restrict_disjoint g.supp_subset g.fwd hT hdisj X
    · intro X
      exact gateChannel_restrict_disjoint g.supp_subset g.bwd hT hdisj X

end Gate

/-! ### Basic invariance of a configuration under a single gate -/

namespace Gate

variable {V : Finset Ω} (g : Gate H V)

/-- The gate is supported inside one of `B, C, D, E`, or outside the support of
the configuration: the situation in which extendibility of `p` is invariant. -/
def Preserves (p : Configuration Ω) : Prop :=
  Disjoint g.supp p.support ∨ g.supp ⊆ p.B ∨ g.supp ⊆ p.C ∨ g.supp ⊆ p.D ∨ g.supp ⊆ p.E

variable {g}

/-- Core of the basic invariance: the gate is supported inside the support of
`p`, and it is either inside or disjoint from both the input `BE` and the output
`BC`. -/
theorem extendible_apply_of_local {p : Configuration Ω} (hp : p.support ⊆ V)
    (hS : g.supp ⊆ p.support)
    (hin : g.supp ⊆ p.input ∨ Disjoint g.supp p.input)
    (hout : g.supp ⊆ p.output ∨ Disjoint g.supp p.output)
    (σ : QState (Basis H V)) (h : p.Extendible H (p.reference H hp σ)) :
    p.Extendible H (p.reference H hp (g.apply σ)) := by
  let gs : Gate H p.support := g.onRegion hS
  have href : p.reference H hp (g.apply σ) = gs.apply (p.reference H hp σ) := by
    apply QState.ext
    exact gateChannel_restrict_contains g.supp_subset g.fwd hp hS σ.val
  rw [href]
  obtain ⟨Gf_i, Gb_i, hi1, hi2, hi3, hi4⟩ := gs.local_marginal p.input_subset hin
  obtain ⟨Gf_o, Gb_o, ho1, ho2, ho3, ho4⟩ := gs.local_marginal p.output_subset hout
  refine LocallyRecoverable.transport (p.inputReadout H) (p.outputReadout H)
    gs.symm.act Gb_i Gf_o (gs.symm_apply_apply _) ?_ ?_ h
  · intro X
    exact hi4 X
  · intro X
    change Gf_o.toLinearMap ((restriction (H := H) p.output_subset).toLinearMap
      (gs.symm.act.toLinearMap X)) = _
    rw [ho4 X]
    exact ho2 _

/-- Basic invariance, one direction: a gate supported inside one of `B,C,D,E`
or outside the support preserves extendibility. -/
theorem extendible_apply {p : Configuration Ω} (hp : p.support ⊆ V) (hg : g.Preserves p)
    (σ : QState (Basis H V)) (h : p.Extendible H (p.reference H hp σ)) :
    p.Extendible H (p.reference H hp (g.apply σ)) := by
  rcases hg with hd | hB | hC | hD | hE
  · have : p.reference H hp (g.apply σ) = p.reference H hp σ := by
      apply QState.ext
      exact gateChannel_restrict_disjoint g.supp_subset g.fwd hp hd σ.val
    rw [this]
    exact h
  · refine extendible_apply_of_local hp (hB.trans ?_) (Or.inl (hB.trans ?_))
      (Or.inl (hB.trans ?_)) σ h
    · exact Finset.subset_union_left
    · exact Finset.subset_union_left
    · exact Finset.subset_union_left
  · refine extendible_apply_of_local hp ?_ (Or.inr ?_) (Or.inl ?_) σ h
    · exact hC.trans (Finset.subset_union_left.trans Finset.subset_union_right)
    · exact Finset.disjoint_of_subset_left hC
        (Finset.disjoint_union_right.mpr ⟨p.disjoint_BC.symm, p.disjoint_CE⟩)
    · exact hC.trans Finset.subset_union_right
  · refine extendible_apply_of_local hp ?_ (Or.inr ?_) (Or.inr ?_) σ h
    · exact hD.trans (Finset.subset_union_left.trans
        (Finset.subset_union_right.trans Finset.subset_union_right))
    · exact Finset.disjoint_of_subset_left hD
        (Finset.disjoint_union_right.mpr ⟨p.disjoint_BD.symm, p.disjoint_DE⟩)
    · exact Finset.disjoint_of_subset_left hD
        (Finset.disjoint_union_right.mpr ⟨p.disjoint_BD.symm, p.disjoint_CD.symm⟩)
  · refine extendible_apply_of_local hp ?_ (Or.inl ?_) (Or.inr ?_) σ h
    · exact hE.trans (Finset.subset_union_right.trans
        (Finset.subset_union_right.trans Finset.subset_union_right))
    · exact hE.trans Finset.subset_union_right
    · exact Finset.disjoint_of_subset_left hE
        (Finset.disjoint_union_right.mpr ⟨p.disjoint_BE.symm, p.disjoint_CE.symm⟩)

/-- Basic invariance: extendibility of the reference of `p` is unchanged by a
gate supported inside `B`, `C`, `D`, `E`, or outside the support of `p`. -/
theorem extendible_apply_iff {p : Configuration Ω} (hp : p.support ⊆ V) (hg : g.Preserves p)
    (σ : QState (Basis H V)) :
    p.Extendible H (p.reference H hp (g.apply σ)) ↔ p.Extendible H (p.reference H hp σ) := by
  constructor
  · intro h
    have hg' : g.symm.Preserves p := hg
    have := extendible_apply (g := g.symm) hp hg' (g.apply σ) h
    rwa [symm_apply_apply] at this
  · exact extendible_apply hp hg σ

end Gate

/-! ### Configurations tested on a larger source region -/

/-- `σ` (a state on the source region `V`) has an extendible reference for `p`:
the support of `p` lies in `V` and the actual `BCDE` marginal is extendible. -/
def ExtendibleOn (p : Configuration Ω) (V : Finset Ω) (σ : QState (Basis H V)) : Prop :=
  ∃ hp : p.support ⊆ V, p.Extendible H (p.reference H hp σ)

namespace ExtendibleOn

variable {p q : Configuration Ω} {V : Finset Ω} {σ : QState (Basis H V)}

/-- Geometric monotonicity on a common source. -/
theorem mono (hpq : p.Stronger q) (hq : q.support ⊆ V) (h : ExtendibleOn p V σ) :
    ExtendibleOn q V σ := by
  obtain ⟨hp, h⟩ := h
  exact ⟨hq, hpq.extendible_reference H hq σ h⟩

/-- Invariance under a gate supported in `B, C, D, E` or outside the support. -/
theorem apply_gate (g : Gate H V) (hg : g.Preserves p) (h : ExtendibleOn p V σ) :
    ExtendibleOn p V (g.apply σ) := by
  obtain ⟨hp, h⟩ := h
  exact ⟨hp, Gate.extendible_apply hp hg σ h⟩

theorem apply_gate_iff (g : Gate H V) (hg : g.Preserves p) :
    ExtendibleOn p V (g.apply σ) ↔ ExtendibleOn p V σ := by
  constructor
  · intro h
    have := apply_gate g.symm (p := p) hg h
    rwa [Gate.symm_apply_apply] at this
  · exact apply_gate g hg

/-- A list of gates, each preserving `p`. -/
theorem apply_list (gs : List (Gate H V)) (hgs : ∀ g ∈ gs, g.Preserves p)
    (h : ExtendibleOn p V σ) :
    ExtendibleOn p V (gs.foldl (fun τ g => g.apply τ) σ) := by
  induction gs generalizing σ with
  | nil => exact h
  | cons g gs ih =>
    exact ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
      (apply_gate g (hgs g List.mem_cons_self) h)

end ExtendibleOn

/-! ### Layers of commuting gates -/

/-- A layer: finitely many gates that commute with one another. -/
structure Layer (H : Ω → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
    (V : Finset Ω) where
  gates : List (Gate H V)
  comm : ∀ g ∈ gates, ∀ g' ∈ gates, ∀ σ : QState (Basis H V),
    g'.apply (g.apply σ) = g.apply (g'.apply σ)

namespace Layer

variable {V : Finset Ω}

/-- Apply every gate of the layer (their order is immaterial by `comm`). -/
def apply (L : Layer H V) (σ : QState (Basis H V)) : QState (Basis H V) :=
  L.gates.foldl (fun τ g => g.apply τ) σ

/-- Apply a circuit, i.e. layers in chronological order. -/
def applyCircuit (c : List (Layer H V)) (σ : QState (Basis H V)) : QState (Basis H V) :=
  c.foldl (fun τ L => L.apply τ) σ

@[simp] theorem applyCircuit_nil (σ : QState (Basis H V)) : applyCircuit ([] : List (Layer H V)) σ = σ := rfl

@[simp] theorem applyCircuit_cons (L : Layer H V) (c : List (Layer H V))
    (σ : QState (Basis H V)) : applyCircuit (L :: c) σ = applyCircuit c (L.apply σ) := rfl

/-- The two state-level facts used by the light-cone argument: geometric
monotonicity and invariance under a gate contained in one component. -/
structure ConfigurationLaws (P : Configuration Ω → QState (Basis H V) → Prop) : Prop where
  mono : ∀ {p q σ}, p.Stronger q → q.support ⊆ V → P p σ → P q σ
  gate : ∀ {p σ} (g : Gate H V), g.Preserves p → P p σ → P p (g.apply σ)

theorem ConfigurationLaws.apply_list {P : Configuration Ω → QState (Basis H V) → Prop}
    (law : ConfigurationLaws P) {p σ} (gs : List (Gate H V))
    (hgs : ∀ g ∈ gs, g.Preserves p) (h : P p σ) :
    P p (gs.foldl (fun τ g => g.apply τ) σ) := by
  induction gs generalizing σ with
  | nil => exact h
  | cons g gs ih =>
    exact ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
      (law.gate g (hgs g List.mem_cons_self) h)

theorem extendibleOnLaws : ConfigurationLaws (fun p σ => ExtendibleOn (H := H) p V σ) :=
  ⟨ExtendibleOn.mono, ExtendibleOn.apply_gate⟩

open Classical in
/-- Reorder each commuting layer by its three classes of component-preserving gates. -/
theorem property_of_classes {P : Configuration Ω → QState (Basis H V) → Prop}
    (law : ConfigurationLaws P) (L : Layer H V) {p q r : Configuration Ω}
    (hpq : p.Stronger q) (hqr : q.Stronger r) (hr : r.support ⊆ V)
    (hcls : ∀ g ∈ L.gates, g.Preserves p ∨ g.Preserves q ∨ g.Preserves r)
    (σ : QState (Basis H V)) (h : P p σ) : P r (L.apply σ) := by
  have hq : q.support ⊆ V := hqr.support_subset.trans hr
  set P0 : Gate H V → Bool := fun g => decide (g.Preserves p) with hP0
  set P1 : Gate H V → Bool := fun g => decide (g.Preserves q) with hP1
  set l' := L.gates.filter (fun g => !P0 g) with hl'
  have hperm : (L.gates.filter P0 ++ (l'.filter P1 ++ l'.filter (fun g => !P1 g))).Perm
      L.gates :=
    ((List.filter_append_perm P1 l').append_left _).trans (List.filter_append_perm P0 L.gates)
  have hfold : L.apply σ = (L.gates.filter P0 ++ (l'.filter P1 ++ l'.filter (fun g => !P1 g))).foldl
      (fun τ g => g.apply τ) σ := by
    unfold Layer.apply
    symm
    apply List.Perm.foldl_eq' hperm
    intro x hx y hy z
    exact (L.comm y (hperm.subset hy) x (hperm.subset hx) z).symm
  rw [hfold, List.foldl_append, List.foldl_append]
  have h1 := law.apply_list (L.gates.filter P0) (p := p) (σ := σ) (by
    intro g hg
    have := (List.mem_filter.mp hg).2
    simpa [hP0] using this) h
  have h1' := law.mono hpq hq h1
  have h2 := law.apply_list (l'.filter P1) (p := q) (by
    intro g hg
    have := (List.mem_filter.mp hg).2
    simpa [hP1] using this) h1'
  have h2' := law.mono hqr hr h2
  refine law.apply_list (l'.filter (fun g => !P1 g)) (p := r) ?_ h2'
  intro g hg
  obtain ⟨hgl', hnp1⟩ := List.mem_filter.mp hg
  obtain ⟨hgL, hnp0⟩ := List.mem_filter.mp hgl'
  have hn0 : ¬ g.Preserves p := by simpa [hP0] using hnp0
  have hn1 : ¬ g.Preserves q := by simpa [hP1] using hnp1
  rcases hcls g hgL with h0 | h1 | h2
  · exact absurd h0 hn0
  · exact absurd h1 hn1
  · exact h2

/-- Three-phase classification of the gates of one layer: if `p ≥ q ≥ r` in the
sense of `Stronger` and every gate preserves one of the three configurations,
then extendibility passes from `p` to `r`.  (Gates preserving `p` are applied
first, then those preserving `q`, then those preserving `r`; commutation lets us
reorder.) -/
theorem extendibleOn_of_classes (L : Layer H V) {p q r : Configuration Ω}
    (hpq : p.Stronger q) (hqr : q.Stronger r) (hr : r.support ⊆ V)
    (hcls : ∀ g ∈ L.gates, g.Preserves p ∨ g.Preserves q ∨ g.Preserves r)
    (σ : QState (Basis H V)) (h : ExtendibleOn p V σ) : ExtendibleOn r V (L.apply σ) :=
  property_of_classes extendibleOnLaws L hpq hqr hr hcls σ h

end Layer

/-! ### Abstract light cones -/

/-- An abstract thickening operation `X ↦ X^{+s}` on site sets: monotone,
extensive and compatible with unions.  A metric neighbourhood on a
finite metric space is the model case. -/
structure LightCone (Ω : Type*) [DecidableEq Ω] where
  nb : Finset Ω → Finset Ω
  mono : ∀ {X Y}, X ⊆ Y → nb X ⊆ nb Y
  subset_nb : ∀ X, X ⊆ nb X
  nb_union : ∀ X Y, nb (X ∪ Y) ⊆ nb X ∪ nb Y

namespace LightCone

variable (lc : LightCone Ω)

/-- The `k`-fold iterated thickening: the manuscript's `X^{+ k s}`. -/
def iter (k : ℕ) (X : Finset Ω) : Finset Ω := lc.nb^[k] X

@[simp] theorem iter_zero (X : Finset Ω) : lc.iter 0 X = X := rfl

theorem iter_succ (k : ℕ) (X : Finset Ω) : lc.iter (k + 1) X = lc.iter k (lc.nb X) :=
  Function.iterate_succ_apply _ _ _

theorem iter_two (X : Finset Ω) : lc.iter 2 X = lc.nb (lc.nb X) := rfl

theorem iter_add (m n : ℕ) (X : Finset Ω) : lc.iter (m + n) X = lc.iter m (lc.iter n X) :=
  Function.iterate_add_apply _ _ _ _

theorem iter_mono (k : ℕ) {X Y : Finset Ω} (h : X ⊆ Y) : lc.iter k X ⊆ lc.iter k Y := by
  induction k generalizing X Y with
  | zero => exact h
  | succ k ih => rw [iter_succ, iter_succ]; exact ih (lc.mono h)

theorem subset_iter (k : ℕ) (X : Finset Ω) : X ⊆ lc.iter k X := by
  induction k generalizing X with
  | zero => exact Finset.Subset.refl _
  | succ k ih => rw [iter_succ]; exact (lc.subset_nb X).trans (ih _)

theorem iter_mono_left {j k : ℕ} (hjk : j ≤ k) (X : Finset Ω) : lc.iter j X ⊆ lc.iter k X := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [iter_add]
  exact lc.iter_mono j (lc.subset_iter d X)

theorem iter_union (k : ℕ) (X Y : Finset Ω) :
    lc.iter k (X ∪ Y) ⊆ lc.iter k X ∪ lc.iter k Y := by
  induction k generalizing X Y with
  | zero => exact Finset.Subset.refl _
  | succ k ih =>
    rw [iter_succ, iter_succ, iter_succ]
    exact (lc.iter_mono k (lc.nb_union X Y)).trans (ih _ _)

/-- The finite-system model: sites related by a reflexive relation `adj`
(gates of "diameter `≤ s`" are those whose support is pairwise related). -/
def ofRel [Fintype Ω] (adj : Ω → Ω → Prop) [DecidableRel adj] (hrefl : ∀ x, adj x x) :
    LightCone Ω where
  nb X := Finset.univ.filter fun y => ∃ x ∈ X, adj x y
  mono := by
    intro X Y h y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨x, h hx, hxy⟩
  subset_nb := by
    intro X y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨y, hy, hrefl y⟩
  nb_union := by
    intro X Y y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hy ⊢
    obtain ⟨x, hx | hx, hxy⟩ := hy
    · exact Or.inl ⟨x, hx, hxy⟩
    · exact Or.inr ⟨x, hx, hxy⟩

end LightCone

namespace Gate

variable {V : Finset Ω}

/-- The gate has light-cone size one: its support meets `X` only if it lies inside
the thickening of `X` (e.g. its support has diameter at most `s`). -/
def Local (lc : LightCone Ω) (g : Gate H V) : Prop :=
  ∀ X : Finset Ω, (g.supp ∩ X).Nonempty → g.supp ⊆ lc.nb X

/-- In the relational model, a gate whose support is pairwise related is local. -/
theorem local_ofRel [Fintype Ω] (adj : Ω → Ω → Prop) [DecidableRel adj] (hrefl : ∀ x, adj x x)
    (g : Gate H V) (hg : ∀ x ∈ g.supp, ∀ y ∈ g.supp, adj x y) :
    g.Local (LightCone.ofRel adj hrefl) := by
  intro X hX y hy
  obtain ⟨x, hx⟩ := hX
  rw [Finset.mem_inter] at hx
  simp only [LightCone.ofRel, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨x, hx.2, hg x hx.1 y hy⟩

end Gate

namespace Layer

variable {V : Finset Ω}

/-- All gates of the layer are local for the light cone. -/
def Local (lc : LightCone Ω) (L : Layer H V) : Prop := ∀ g ∈ L.gates, g.Local lc

end Layer

/-! ### Configurations from composite regions -/

theorem _root_.ExtendibilityPaper.FiniteLocalAxioms.Configuration.C_subset_support
    (p : Configuration Ω) : p.C ⊆ p.support :=
  Finset.subset_union_left.trans Finset.subset_union_right

/-- The configuration whose composite regions are `B∪E = BE` and `D∪E = DE`
(so `E = BE ∩ DE`) and whose interior is `C₀` with the boundary removed. -/
def ofCovers (BE DE C₀ : Finset Ω) : Configuration Ω where
  B := BE \ DE
  C := C₀ \ (BE ∪ DE)
  D := DE \ BE
  E := BE ∩ DE
  disjoint_BC := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at h1 h2; tauto
  disjoint_BD := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at h1 h2; tauto
  disjoint_BE := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at h1 h2; tauto
  disjoint_CD := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at h1 h2; tauto
  disjoint_CE := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at h1 h2; tauto
  disjoint_DE := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at h1 h2; tauto

theorem mem_ofCovers_input (BE DE C₀ : Finset Ω) (x : Ω) :
    x ∈ (ofCovers BE DE C₀).input ↔ x ∈ BE := by
  simp only [Configuration.input, ofCovers, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_inter]; tauto

theorem mem_ofCovers_disc (BE DE C₀ : Finset Ω) (x : Ω) :
    x ∈ (ofCovers BE DE C₀).D ∪ (ofCovers BE DE C₀).E ↔ x ∈ DE := by
  simp only [ofCovers, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto

theorem mem_ofCovers_support (BE DE C₀ : Finset Ω) (x : Ω) :
    x ∈ (ofCovers BE DE C₀).support ↔ x ∈ BE ∨ x ∈ DE ∨ x ∈ C₀ := by
  simp only [Configuration.support, ofCovers, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_inter]; tauto

theorem ofCovers_C_subset (BE DE C₀ : Finset Ω) : (ofCovers BE DE C₀).C ⊆ C₀ :=
  Finset.sdiff_subset

theorem mem_ofCovers_C (BE DE C₀ : Finset Ω) (x : Ω) :
    x ∈ (ofCovers BE DE C₀).C ↔ x ∈ C₀ ∧ x ∉ BE ∧ x ∉ DE := by
  simp only [ofCovers, Finset.mem_sdiff, Finset.mem_union]; tauto

/-! ### One layer of a light-cone circuit -/

namespace Layer

variable {V : Finset Ω}

/-- Classify the gates in one layer using the intermediate thickened configuration. -/
theorem property_step {P : Configuration Ω → QState (Basis H V) → Prop}
    (law : ConfigurationLaws P) (lc : LightCone Ω) (L : Layer H V) (hL : L.Local lc)
    {p p' : Configuration Ω}
    (hBE : lc.iter 2 (p.B ∪ p.E) ⊆ p'.B ∪ p'.E)
    (hDE : lc.iter 2 (p.D ∪ p.E) ⊆ p'.D ∪ p'.E)
    (hC : p'.C ⊆ p.C) (hCs : p.C ⊆ p'.support) (hnbC : lc.nb p.C ⊆ p.support)
    (hp' : p'.support ⊆ V) (σ : QState (Basis H V)) (h : P p σ) :
    P p' (L.apply σ) := by
  set BE1 := lc.nb (p.B ∪ p.E) with hBE1
  set DE1 := lc.nb (p.D ∪ p.E) with hDE1
  set p1 := ofCovers BE1 DE1 p.C with hp1
  have hBE1' : BE1 ⊆ p'.B ∪ p'.E := (lc.mono (lc.subset_nb _)).trans hBE
  have hDE1' : DE1 ⊆ p'.D ∪ p'.E := (lc.mono (lc.subset_nb _)).trans hDE
  have hpq : p.Stronger p1 := by
    refine ⟨?_, ?_, ofCovers_C_subset _ _ _, ?_⟩
    · intro x hx
      exact (mem_ofCovers_input BE1 DE1 p.C x).mpr (lc.subset_nb _ hx)
    · intro x hx
      exact (mem_ofCovers_disc BE1 DE1 p.C x).mpr (lc.subset_nb _ hx)
    · intro x hx
      rw [mem_ofCovers_support]
      simp only [Configuration.support, Finset.mem_union] at hx
      rcases hx with hx | hx | hx | hx
      · exact Or.inl (lc.subset_nb _ (Finset.mem_union_left _ hx))
      · exact Or.inr (Or.inr hx)
      · exact Or.inr (Or.inl (lc.subset_nb _ (Finset.mem_union_left _ hx)))
      · exact Or.inr (Or.inl (lc.subset_nb _ (Finset.mem_union_right _ hx)))
  have hqr : p1.Stronger p' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      exact hBE1' ((mem_ofCovers_input BE1 DE1 p.C x).mp hx)
    · intro x hx
      exact hDE1' ((mem_ofCovers_disc BE1 DE1 p.C x).mp hx)
    · intro x hx
      rw [mem_ofCovers_C]
      refine ⟨hC hx, fun hb => ?_, fun hd => ?_⟩
      · rcases Finset.mem_union.mp (hBE1' hb) with h1 | h1
        · exact Finset.disjoint_left.mp p'.disjoint_BC h1 hx
        · exact Finset.disjoint_left.mp p'.disjoint_CE hx h1
      · rcases Finset.mem_union.mp (hDE1' hd) with h1 | h1
        · exact Finset.disjoint_left.mp p'.disjoint_CD hx h1
        · exact Finset.disjoint_left.mp p'.disjoint_CE hx h1
    · intro x hx
      rcases (mem_ofCovers_support BE1 DE1 p.C x).mp hx with h1 | h1 | h1
      · exact p'.input_subset (hBE1' h1)
      · have := hDE1' h1
        simp only [Configuration.support, Finset.mem_union] at this ⊢
        tauto
      · exact hCs h1
  have hr : p'.support ⊆ V := hp'
  -- classification of the gates
  have hcls : ∀ g ∈ L.gates, g.Preserves p ∨ g.Preserves p1 ∨ g.Preserves p' := by
    intro g hg
    have hloc := hL g hg
    -- S meets E1 ⇒ S ⊆ E'
    have hE1 : (g.supp ∩ p1.E).Nonempty → g.supp ⊆ p'.E := by
      intro hne
      have hS := hloc _ hne
      intro y hy
      have hy' := hS hy
      have hyB : y ∈ p'.B ∪ p'.E :=
        hBE (lc.mono (Finset.inter_subset_left : p1.E ⊆ BE1) hy')
      have hyD : y ∈ p'.D ∪ p'.E :=
        hDE (lc.mono (Finset.inter_subset_right : p1.E ⊆ DE1) hy')
      rcases Finset.mem_union.mp hyB with hb | hb
      · rcases Finset.mem_union.mp hyD with hd | hd
        · exact absurd hd (Finset.disjoint_left.mp p'.disjoint_BD hb)
        · exact absurd hd (Finset.disjoint_left.mp p'.disjoint_BE hb)
      · exact hb
    have hpre : ∀ X : Finset Ω, ¬ (g.supp ∩ X).Nonempty → ∀ y ∈ g.supp, y ∉ X :=
      fun X hX y hy hyX => hX ⟨y, Finset.mem_inter.mpr ⟨hy, hyX⟩⟩
    by_cases hE : (g.supp ∩ p.E).Nonempty
    · have hS := hloc _ hE
      have hSE : g.supp ⊆ p1.E := fun y hy =>
        Finset.mem_inter.mpr ⟨lc.mono Finset.subset_union_right (hS hy),
          lc.mono Finset.subset_union_right (hS hy)⟩
      exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr hSE)))))
    by_cases hB : (g.supp ∩ p.B).Nonempty
    · have hS := hloc _ hB
      have hSBE : g.supp ⊆ BE1 := fun y hy => lc.mono Finset.subset_union_left (hS hy)
      by_cases hSB1 : g.supp ⊆ p1.B
      · exact Or.inr (Or.inl (Or.inr (Or.inl hSB1)))
      · obtain ⟨y, hy, hyn⟩ := Finset.not_subset.mp hSB1
        have hyBE := hSBE hy
        have hyDE : y ∈ DE1 := by
          by_contra hn
          exact hyn (Finset.mem_sdiff.mpr ⟨hyBE, hn⟩)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (hE1 ⟨y, Finset.mem_inter.mpr ⟨hy, Finset.mem_inter.mpr ⟨hyBE, hyDE⟩⟩⟩))))))
    by_cases hD : (g.supp ∩ p.D).Nonempty
    · have hS := hloc _ hD
      have hSDE : g.supp ⊆ DE1 := fun y hy => lc.mono Finset.subset_union_left (hS hy)
      by_cases hSD1 : g.supp ⊆ p1.D
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hSD1)))))
      · obtain ⟨y, hy, hyn⟩ := Finset.not_subset.mp hSD1
        have hyDE := hSDE hy
        have hyBE : y ∈ BE1 := by
          by_contra hn
          exact hyn (Finset.mem_sdiff.mpr ⟨hyDE, hn⟩)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (hE1 ⟨y, Finset.mem_inter.mpr ⟨hy, Finset.mem_inter.mpr ⟨hyBE, hyDE⟩⟩⟩))))))
    by_cases hCn : (g.supp ∩ p.C).Nonempty
    · have hS := hloc _ hCn
      have hSC : g.supp ⊆ p.C := by
        intro y hy
        have hys := hnbC (hS hy)
        simp only [Configuration.support, Finset.mem_union] at hys
        rcases hys with hb | hc | hd | he
        · exact absurd hb (hpre _ hB y hy)
        · exact hc
        · exact absurd hd (hpre _ hD y hy)
        · exact absurd he (hpre _ hE y hy)
      exact Or.inl (Or.inr (Or.inr (Or.inl hSC)))
    · apply Or.inl
      apply Or.inl
      refine Finset.disjoint_left.mpr fun y hy hys => ?_
      simp only [Configuration.support, Finset.mem_union] at hys
      rcases hys with hb | hc | hd | he
      · exact hpre _ hB y hy hb
      · exact hpre _ hCn y hy hc
      · exact hpre _ hD y hy hd
      · exact hpre _ hE y hy he
  exact property_of_classes law L hpq hqr hr hcls σ h

/-- **Single-layer circuit invariance of extendibility** (manuscript
`thm:circuit-invariance`, `ℓ = 1`).  Thickenings `X^{+2s}` are
`lc.iter 2 X`. -/
theorem extendibleOn_step (lc : LightCone Ω) (L : Layer H V) (hL : L.Local lc)
    {p p' : Configuration Ω}
    (hBE : lc.iter 2 (p.B ∪ p.E) ⊆ p'.B ∪ p'.E)
    (hDE : lc.iter 2 (p.D ∪ p.E) ⊆ p'.D ∪ p'.E)
    (hC : p'.C ⊆ p.C) (hCs : p.C ⊆ p'.support) (hnbC : lc.nb p.C ⊆ p.support)
    (hp' : p'.support ⊆ V) (σ : QState (Basis H V)) (h : ExtendibleOn p V σ) :
    ExtendibleOn p' V (L.apply σ) :=
  property_step extendibleOnLaws lc L hL hBE hDE hC hCs hnbC hp' σ h

/-- Iterate the one-layer argument for any configuration property satisfying the two local laws. -/
theorem property_circuit {P : Configuration Ω → QState (Basis H V) → Prop}
    (law : ConfigurationLaws P) (lc : LightCone Ω) :
    ∀ (c : List (Layer H V)), (∀ L ∈ c, L.Local lc) →
    ∀ {p p' : Configuration Ω},
    lc.iter (2 * c.length) (p.B ∪ p.E) ⊆ p'.B ∪ p'.E →
    lc.iter (2 * c.length) (p.D ∪ p.E) ⊆ p'.D ∪ p'.E →
    p'.C ⊆ p.C → lc.iter (2 * c.length) p.support ⊆ p'.support →
    lc.nb p.C ⊆ p.support → p'.support ⊆ V →
    ∀ (σ : QState (Basis H V)), P p σ →
    P p' (applyCircuit c σ) := by
  intro c
  induction c with
  | nil =>
    intro _ p p' hBE hDE hC hsupp _ hp' σ h
    simp only [List.length_nil, Nat.mul_zero, LightCone.iter_zero] at hBE hDE hsupp
    exact law.mono ⟨hBE, hDE, hC, hsupp⟩ hp' h
  | cons L c ih =>
    intro hc p p' hBE hDE hC hsupp hnbC hp' σ h
    have hL : L.Local lc := hc L List.mem_cons_self
    have hc' : ∀ L' ∈ c, L'.Local lc := fun L' hL' => hc L' (List.mem_cons_of_mem _ hL')
    have hlen : 2 * (c.length + 1) = 2 * c.length + 2 := by ring
    simp only [List.length_cons, hlen] at hBE hDE hsupp
    set p'' := ofCovers (lc.iter 2 (p.B ∪ p.E)) (lc.iter 2 (p.D ∪ p.E)) p.C with hp''
    have k2 : ∀ X : Finset Ω, lc.iter 2 X ⊆ lc.iter (2 * c.length + 2) X :=
      fun X => lc.iter_mono_left (by omega) X
    have hBE2 : lc.iter 2 (p.B ∪ p.E) ⊆ p'.B ∪ p'.E := (k2 _).trans hBE
    have hDE2 : lc.iter 2 (p.D ∪ p.E) ⊆ p'.D ∪ p'.E := (k2 _).trans hDE
    have hsupp_p : p.support ⊆ p'.support :=
      (lc.subset_iter (2 * c.length + 2) _).trans hsupp
    have hBEs : p'.B ∪ p'.E ⊆ p'.support := p'.input_subset
    have hDEs : p'.D ∪ p'.E ⊆ p'.support := by
      intro x hx
      simp only [Configuration.support, Finset.mem_union] at hx ⊢
      tauto
    have hpsup : p.support ⊆ p''.support := by
      intro x hx
      rw [hp'', mem_ofCovers_support]
      simp only [Configuration.support, Finset.mem_union] at hx
      rcases hx with hx | hx | hx | hx
      · exact Or.inl (lc.subset_iter _ _ (Finset.mem_union_left _ hx))
      · exact Or.inr (Or.inr hx)
      · exact Or.inr (Or.inl (lc.subset_iter _ _ (Finset.mem_union_left _ hx)))
      · exact Or.inr (Or.inl (lc.subset_iter _ _ (Finset.mem_union_right _ hx)))
    have hp''V : p''.support ⊆ V := by
      intro x hx
      apply hp'
      rw [hp'', mem_ofCovers_support] at hx
      rcases hx with hx | hx | hx
      · exact hBEs (hBE2 hx)
      · exact hDEs (hDE2 hx)
      · exact hsupp_p (p.C_subset_support hx)
    have hstep : P p'' (L.apply σ) := by
      refine property_step law lc L hL ?_ ?_ (ofCovers_C_subset _ _ _) ?_ hnbC hp''V σ h
      · intro x hx
        exact (mem_ofCovers_input _ _ _ x).mpr hx
      · intro x hx
        exact (mem_ofCovers_disc _ _ _ x).mpr hx
      · intro x hx
        exact (mem_ofCovers_support _ _ _ x).mpr (Or.inr (Or.inr hx))
    have hin : p''.B ∪ p''.E = lc.iter 2 (p.B ∪ p.E) :=
      Finset.ext fun x => mem_ofCovers_input _ _ _ x
    have hdisc : p''.D ∪ p''.E = lc.iter 2 (p.D ∪ p.E) :=
      Finset.ext fun x => mem_ofCovers_disc _ _ _ x
    refine ih hc' ?_ ?_ ?_ ?_ ?_ hp' (L.apply σ) hstep
    · rw [hin, ← lc.iter_add]; exact hBE
    · rw [hdisc, ← lc.iter_add]; exact hDE
    · intro x hx
      rw [hp'', mem_ofCovers_C]
      refine ⟨hC hx, fun hb => ?_, fun hd => ?_⟩
      · rcases Finset.mem_union.mp (hBE2 hb) with h1 | h1
        · exact Finset.disjoint_left.mp p'.disjoint_BC h1 hx
        · exact Finset.disjoint_left.mp p'.disjoint_CE hx h1
      · rcases Finset.mem_union.mp (hDE2 hd) with h1 | h1
        · exact Finset.disjoint_left.mp p'.disjoint_CD hx h1
        · exact Finset.disjoint_left.mp p'.disjoint_CE hx h1
    · intro x hx
      have hx' : x ∈ lc.iter (2 * c.length) (lc.iter 2 (p.B ∪ p.E) ∪
          (lc.iter 2 (p.D ∪ p.E) ∪ p.C)) := by
        refine lc.iter_mono _ ?_ hx
        intro y hy
        rw [hp'', mem_ofCovers_support] at hy
        simp only [Finset.mem_union]
        tauto
      rcases Finset.mem_union.mp (lc.iter_union _ _ _ hx') with h1 | h1
      · rw [← lc.iter_add] at h1
        exact hBEs (hBE h1)
      · rcases Finset.mem_union.mp (lc.iter_union _ _ _ h1) with h2 | h2
        · rw [← lc.iter_add] at h2
          exact hDEs (hDE h2)
        · apply hsupp
          exact lc.iter_mono_left (by omega) _
            (lc.iter_mono _ (p.C_subset_support) h2)
    · exact (lc.mono (ofCovers_C_subset _ _ _)).trans (hnbC.trans hpsup)

/-- **Circuit invariance of extendibility** (manuscript `thm:circuit-invariance`),
for a circuit of `ℓ = c.length` layers, each local for the light cone `lc`
(each gate's support has size `s`, and `X^{+ℓ s}` is `lc.iter ℓ X`).

Hypotheses (manuscript numbering): `(BE)^{+2r} ⊆ B'E'`, `(DE)^{+2r} ⊆ D'E'`,
`C' ⊆ C`, `(BCDE)^{+2r} ⊆ B'C'D'E'`, `C^{+s} ⊆ BCDE`.  The source region `V`
of the state contains the support of `p'`. -/
theorem extendibleOn_circuit (lc : LightCone Ω) :
    ∀ (c : List (Layer H V)), (∀ L ∈ c, L.Local lc) →
    ∀ {p p' : Configuration Ω},
    lc.iter (2 * c.length) (p.B ∪ p.E) ⊆ p'.B ∪ p'.E →
    lc.iter (2 * c.length) (p.D ∪ p.E) ⊆ p'.D ∪ p'.E →
    p'.C ⊆ p.C → lc.iter (2 * c.length) p.support ⊆ p'.support →
    lc.nb p.C ⊆ p.support → p'.support ⊆ V →
    ∀ (σ : QState (Basis H V)), ExtendibleOn p V σ →
    ExtendibleOn p' V (applyCircuit c σ) :=
  property_circuit extendibleOnLaws lc

end Layer

/-! ### Local purifiability (axiom A0) on finite physical regions -/

/-- The `(B, C)`-purifiability configuration: `(B, C, D, E)` with `D = E = ∅`.
Extendibility of this configuration is exactly the repair `R_{B → BC}` of
`def:loc_puri` (3). -/
def puri (B C : Finset Ω) (h : Disjoint B C) : Configuration Ω where
  B := B
  C := C
  D := ∅
  E := ∅
  disjoint_BC := h
  disjoint_BD := Finset.disjoint_empty_right _
  disjoint_BE := Finset.disjoint_empty_right _
  disjoint_CD := Finset.disjoint_empty_right _
  disjoint_CE := Finset.disjoint_empty_right _
  disjoint_DE := Finset.disjoint_empty_right _

/-- `(B, C)`-purifiability of the actual `BC` marginal of `σ` (a state on `V`). -/
def PurifiableOn (B C : Finset Ω) (h : Disjoint B C) (V : Finset Ω) (σ : QState (Basis H V)) :
    Prop := ExtendibleOn (puri B C h) V σ

theorem mem_puri_support {B C : Finset Ω} (h : Disjoint B C) (x : Ω) :
    x ∈ (puri B C h).support ↔ x ∈ B ∨ x ∈ C := by
  simp [Configuration.support, puri]

theorem puri_stronger {B C B₂ C₂ : Finset Ω} (h : Disjoint B C) (h₂ : Disjoint B₂ C₂)
    (h1 : B ⊆ B₂) (h2 : C₂ ⊆ C) (h3 : B ∪ C ⊆ B₂ ∪ C₂) :
    (puri B C h).Stronger (puri B₂ C₂ h₂) := by
  refine ⟨?_, ?_, h2, ?_⟩
  · intro x hx
    simpa [Configuration.input, puri] using h1 (by simpa [Configuration.input, puri] using hx)
  · intro x hx
    simp [puri] at hx
  · intro x hx
    rw [mem_puri_support] at hx ⊢
    simpa using h3 (by simpa using hx)

/-- Gates inside `B`, inside `C`, or outside `BC` preserve `(B,C)`-purifiability. -/
theorem Gate.preserves_puri {V : Finset Ω} (g : Gate H V) {B C : Finset Ω} (h : Disjoint B C)
    (hg : Disjoint g.supp (B ∪ C) ∨ g.supp ⊆ B ∨ g.supp ⊆ C) : g.Preserves (puri B C h) := by
  rcases hg with hg | hg | hg
  · refine Or.inl (Finset.disjoint_left.mpr fun x hx hxs => ?_)
    rw [mem_puri_support] at hxs
    exact Finset.disjoint_left.mp hg hx (Finset.mem_union.mpr hxs)
  · exact Or.inr (Or.inl hg)
  · exact Or.inr (Or.inr (Or.inl hg))

namespace Layer

variable {V : Finset Ω}

/-- **Single-layer circuit invariance of local purifiability**
(manuscript `thm:circuit-invariance-A0`, `ℓ = 1`). -/
theorem purifiableOn_step (lc : LightCone Ω) (L : Layer H V) (hL : L.Local lc)
    {B C B' C' : Finset Ω} (h : Disjoint B C) (h' : Disjoint B' C')
    (hB : lc.nb B ⊆ B') (hC : C' ⊆ C) (hBC : lc.nb B ∪ C ⊆ B' ∪ C')
    (hnbC : lc.nb C ⊆ B ∪ C) (hV : B' ∪ C' ⊆ V) (σ : QState (Basis H V))
    (hσ : PurifiableOn B C h V σ) : PurifiableOn B' C' h' V (L.apply σ) := by
  have h1 : Disjoint (lc.nb B) (C \ lc.nb B) := Finset.disjoint_sdiff
  have hpq : (puri B C h).Stronger (puri (lc.nb B) (C \ lc.nb B) h1) :=
    puri_stronger h h1 (lc.subset_nb B) Finset.sdiff_subset (by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (lc.subset_nb B hx)
      · by_cases hb : x ∈ lc.nb B
        · exact Finset.mem_union_left _ hb
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hb⟩))
  have hqr : (puri (lc.nb B) (C \ lc.nb B) h1).Stronger (puri B' C' h') :=
    puri_stronger h1 h' hB (by
      intro x hx
      have hxC := hC hx
      refine Finset.mem_sdiff.mpr ⟨hxC, fun hb => ?_⟩
      exact Finset.disjoint_left.mp h'.symm hx (hB hb)) (by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hBC (Finset.mem_union_left _ hx)
      · exact hBC (Finset.mem_union_right _ (Finset.sdiff_subset hx)))
  have hr : (puri B' C' h').support ⊆ V := by
    intro x hx
    rw [mem_puri_support] at hx
    exact hV (Finset.mem_union.mpr hx)
  have hcls : ∀ g ∈ L.gates, g.Preserves (puri B C h) ∨
      g.Preserves (puri (lc.nb B) (C \ lc.nb B) h1) ∨ g.Preserves (puri B' C' h') := by
    intro g hg
    have hloc := hL g hg
    by_cases hB' : (g.supp ∩ B).Nonempty
    · right; left
      exact Or.inr (Or.inl (hloc _ hB'))
    by_cases hC' : (g.supp ∩ C).Nonempty
    · left
      apply Gate.preserves_puri
      right; right
      intro y hy
      have := hnbC (hloc _ hC' hy)
      rcases Finset.mem_union.mp this with hb | hc
      · exact absurd ⟨y, Finset.mem_inter.mpr ⟨hy, hb⟩⟩ hB'
      · exact hc
    · left
      apply Gate.preserves_puri
      left
      refine Finset.disjoint_left.mpr fun y hy hyBC => ?_
      rcases Finset.mem_union.mp hyBC with hb | hc
      · exact hB' ⟨y, Finset.mem_inter.mpr ⟨hy, hb⟩⟩
      · exact hC' ⟨y, Finset.mem_inter.mpr ⟨hy, hc⟩⟩
  exact L.extendibleOn_of_classes hpq hqr hr hcls σ hσ

/-- **Circuit invariance of local purifiability** (manuscript
`thm:circuit-invariance-A0`) for `ℓ = c.length` local layers; `X^{+ℓ s}` is
`lc.iter ℓ X`.  Hypotheses: `B^{+r} ⊆ B'`, `C' ⊆ C`, `(BC)^{+r} ⊆ B'C'`,
`C^{+s} ⊆ BC`. -/
theorem purifiableOn_circuit (lc : LightCone Ω) :
    ∀ (c : List (Layer H V)), (∀ L ∈ c, L.Local lc) →
    ∀ {B C B' C' : Finset Ω} (h : Disjoint B C) (h' : Disjoint B' C'),
    lc.iter c.length B ⊆ B' → C' ⊆ C → lc.iter c.length (B ∪ C) ⊆ B' ∪ C' →
    lc.nb C ⊆ B ∪ C → B' ∪ C' ⊆ V →
    ∀ (σ : QState (Basis H V)), PurifiableOn B C h V σ →
    PurifiableOn B' C' h' V (applyCircuit c σ) := by
  intro c
  induction c with
  | nil =>
    intro _ B C B' C' h h' hB hC hBC _ hV σ hσ
    simp only [List.length_nil, LightCone.iter_zero] at hB hBC
    refine ExtendibleOn.mono (puri_stronger h h' hB hC hBC) ?_ hσ
    intro x hx
    rw [mem_puri_support] at hx
    exact hV (Finset.mem_union.mpr hx)
  | cons L c ih =>
    intro hc B C B' C' h h' hB hC hBC hnbC hV σ hσ
    have hL : L.Local lc := hc L List.mem_cons_self
    have hc' : ∀ L' ∈ c, L'.Local lc := fun L' hL' => hc L' (List.mem_cons_of_mem _ hL')
    simp only [List.length_cons] at hB hBC
    have h1 : Disjoint (lc.nb B) (C \ lc.nb B) := Finset.disjoint_sdiff
    have hnbB : lc.nb B ⊆ B' := by
      intro x hx
      apply hB
      rw [LightCone.iter_succ]
      exact lc.iter_mono_left (Nat.zero_le _) _ hx
    have hBCs : B ∪ C ⊆ B' ∪ C' := fun x hx =>
      hBC (lc.subset_iter _ _ hx)
    have hnbB' : lc.nb B ⊆ B' ∪ C' := fun x hx => Finset.mem_union_left _ (hnbB hx)
    have hBC' : lc.iter (c.length + 1) (B ∪ C) ⊆ B' ∪ C' := hBC
    have hV1 : lc.nb B ∪ C \ lc.nb B ⊆ V := by
      intro x hx
      apply hV
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hnbB' hx
      · exact hBCs (Finset.mem_union_right _ (Finset.sdiff_subset hx))
    have hstep : PurifiableOn (lc.nb B) (C \ lc.nb B) h1 V (L.apply σ) := by
      refine purifiableOn_step lc L hL (B' := lc.nb B) (C' := C \ lc.nb B) h h1
        (Finset.Subset.refl _) Finset.sdiff_subset ?_ hnbC hV1 σ hσ
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ hx
      · by_cases hb : x ∈ lc.nb B
        · exact Finset.mem_union_left _ hb
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hb⟩)
    refine ih hc' h1 h' ?_ ?_ ?_ ?_ hV (L.apply σ) hstep
    · rw [← LightCone.iter_succ]; exact hB
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨hC hx, fun hb =>
        Finset.disjoint_left.mp h'.symm hx (hnbB hb)⟩
    · intro x hx
      have hx' : x ∈ lc.iter c.length (lc.nb B ∪ C) := by
        refine lc.iter_mono _ ?_ hx
        intro y hy
        rcases Finset.mem_union.mp hy with hy | hy
        · exact Finset.mem_union_left _ hy
        · exact Finset.mem_union_right _ (Finset.sdiff_subset hy)
      rcases Finset.mem_union.mp (lc.iter_union _ _ _ hx') with h2 | h2
      · rw [← LightCone.iter_succ] at h2
        exact hBC' (lc.iter_mono _ Finset.subset_union_left h2)
      · exact hBC' (lc.iter_mono_left (Nat.le_succ _) _
          (lc.iter_mono _ Finset.subset_union_right h2))
    · intro x hx
      have := hnbC (lc.mono Finset.sdiff_subset hx)
      rcases Finset.mem_union.mp this with hb | hc
      · exact Finset.mem_union_left _ (lc.subset_nb _ hb)
      · by_cases hb : x ∈ lc.nb B
        · exact Finset.mem_union_left _ hb
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hc, hb⟩)

end Layer

/-! ### Manuscript-shaped statements -/

/-- Basic invariance for a unitary gate `X ↦ U X U†` on the sites `S`
(`S ⊆ B`, `C`, `D`, `E`, or disjoint from `BCDE`). -/
theorem extendible_unitary_iff {V : Finset Ω} {p : Configuration Ω} (hp : p.support ⊆ V)
    (S : Finset Ω) (hS : S ⊆ V) (U : Matrix.unitaryGroup (Basis H S) ℂ)
    (hg : (Gate.ofUnitary S hS U).Preserves p) (σ : QState (Basis H V)) :
    p.Extendible H (p.reference H hp ((Gate.ofUnitary S hS U).apply σ)) ↔
      p.Extendible H (p.reference H hp σ) :=
  Gate.extendible_apply_iff hp hg σ

/-- **Circuit-invariance of extendibility** (manuscript `thm:circuit-invariance`).

`c` has `ℓ = c.length` layers of commuting gates; supports in one layer may overlap.
One application of `lc.nb` represents a gate's light cone of size `s`, so
`lc.iter ℓ X` represents `X^{+ℓ s}`. The comparison inclusions use `2 * ℓ`
iterations. The state `σ` lives on a region `V ⊇ (B'C'D'E')^{+ℓ s}`. -/
theorem circuit_invariance (lc : LightCone Ω) {V : Finset Ω} (c : List (Layer H V))
    (hc : ∀ L ∈ c, L.Local lc) {p p' : Configuration Ω}
    (hBE : lc.iter (2 * c.length) (p.B ∪ p.E) ⊆ p'.B ∪ p'.E)
    (hDE : lc.iter (2 * c.length) (p.D ∪ p.E) ⊆ p'.D ∪ p'.E)
    (hC : p'.C ⊆ p.C) (hsupp : lc.iter (2 * c.length) p.support ⊆ p'.support)
    (hnbC : lc.nb p.C ⊆ p.support) (hV : lc.iter c.length p'.support ⊆ V)
    (σ : QState (Basis H V)) (hσ : ExtendibleOn p V σ) :
    ExtendibleOn p' V (Layer.applyCircuit c σ) :=
  Layer.extendibleOn_circuit lc c hc hBE hDE hC hsupp hnbC
    ((lc.subset_iter _ _).trans hV) σ hσ

/-- The same, with the extendibility of the actual `BCDE` marginals spelled out. -/
theorem circuit_invariance_reference (lc : LightCone Ω) {V : Finset Ω} (c : List (Layer H V))
    (hc : ∀ L ∈ c, L.Local lc) {p p' : Configuration Ω}
    (hBE : lc.iter (2 * c.length) (p.B ∪ p.E) ⊆ p'.B ∪ p'.E)
    (hDE : lc.iter (2 * c.length) (p.D ∪ p.E) ⊆ p'.D ∪ p'.E)
    (hC : p'.C ⊆ p.C) (hsupp : lc.iter (2 * c.length) p.support ⊆ p'.support)
    (hnbC : lc.nb p.C ⊆ p.support) (hV : lc.iter c.length p'.support ⊆ V)
    (σ : QState (Basis H V)) (hp : p.support ⊆ V)
    (hσ : p.Extendible H (p.reference H hp σ)) :
    ∃ hp' : p'.support ⊆ V,
      p'.Extendible H (p'.reference H hp' (Layer.applyCircuit c σ)) :=
  circuit_invariance lc c hc hBE hDE hC hsupp hnbC hV σ ⟨hp, hσ⟩

/-- **Circuit-invariance of local purifiability** (manuscript
`thm:circuit-invariance-A0`).

With `r = ℓ s`, the geometric hypotheses are `B^{+r} ⊆ B'`, `C' ⊆ C`,
`(BC)^{+r} ⊆ B'C'`, and `C^{+s} ⊆ BC`. The host contains `(B'C')^{+r}`.
As in `circuit_invariance`, gates in one layer may have overlapping supports. -/
theorem circuit_invariance_A0 (lc : LightCone Ω) {V : Finset Ω} (c : List (Layer H V))
    (hc : ∀ L ∈ c, L.Local lc) {B C B' C' : Finset Ω} (h : Disjoint B C)
    (h' : Disjoint B' C') (hB : lc.iter c.length B ⊆ B') (hC : C' ⊆ C)
    (hBC : lc.iter c.length (B ∪ C) ⊆ B' ∪ C') (hnbC : lc.nb C ⊆ B ∪ C)
    (hV : lc.iter c.length (B' ∪ C') ⊆ V) (σ : QState (Basis H V))
    (hσ : PurifiableOn B C h V σ) :
    PurifiableOn B' C' h' V (Layer.applyCircuit c σ) :=
  Layer.purifiableOn_circuit lc c hc h h' hB hC hBC hnbC ((lc.subset_iter _ _).trans hV) σ hσ

/-- Basic invariance of `(B,C)`-purifiability under a gate inside `B`, inside `C`
or outside `BC`. -/
theorem purifiableOn_apply_gate_iff {V : Finset Ω} (g : Gate H V) {B C : Finset Ω}
    (h : Disjoint B C) (hg : Disjoint g.supp (B ∪ C) ∨ g.supp ⊆ B ∨ g.supp ⊆ C)
    (σ : QState (Basis H V)) :
    PurifiableOn B C h V (g.apply σ) ↔ PurifiableOn B C h V σ :=
  ExtendibleOn.apply_gate_iff g (Gate.preserves_puri g h hg)

end ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance.gateChannel_restrict_disjoint,
      ``ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance.gateChannel_restrict_contains,
      ``ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance.gateChannel_left_inverse,
      ``ExtendibilityPaper.LocallyRecoverable.transport,
      ``ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance.Gate.extendible_apply_iff,
      ``ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance.extendible_unitary_iff,
      ``ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance.Layer.extendibleOn_of_classes,
      ``ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance.Layer.extendibleOn_step,
      ``ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance.circuit_invariance,
      ``ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance.circuit_invariance_reference,
      ``ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance.Layer.purifiableOn_step,
      ``ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance.circuit_invariance_A0,
      ``ExtendibilityPaper.FiniteLocalAxioms.CircuitInvariance.purifiableOn_apply_gate_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
