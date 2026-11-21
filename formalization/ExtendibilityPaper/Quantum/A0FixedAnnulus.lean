import ExtendibilityPaper.Quantum.LocalPurifiability
import ExtendibilityPaper.Quantum.Ancilla
import ExtendibilityPaper.Quantum.ImmersedStateRecovery
import ExtendibilityPaper.Quantum.TameRelativeStateFamily
import ExtendibilityPaper.Quantum.RoundAnnulusRecovery
import ExtendibilityPaper.MainRoundPathRecovery
import ExtendibilityPaper.Quantum.LocalPurifiabilityPurifications

/-!
# A0 on larger scales: the fixed-boundary annulus step

Manuscript `thm:extend-A0` (`main.tex`, "Purifiability on larger scales"), first case
`B'C' = BC`, `C^{+2r_2} ⊆ C'`.  With `σ̄_{AY}` a purification of `σ|_Y`, the initial
hypothesis is `σ̄_{AC} = σ̄_A ⊗ σ̄_C`.  Put `X := C' ∖ C⁻`, `Ã := A C⁻`, and let
`τ` be the actual state on `Ã K` (`K = C ∖ C⁻` the fixed collar).  The relative
information convex set `IC_rel(X, τ)` contains the actual `σ̄_{Ã X}` and the product
`σ̄_A ⊗ σ̄_{C⁻ X}`; by `cor:fixed-boundary-annulus` it is a singleton, so
`σ̄_{AC'} = σ̄_A ⊗ σ̄_{C'}`, i.e. `(B',C')`-purifiability.

This file is the geometry-free quantum core of that step:

* `prodState`, `decoupledProduct`: the product `ρ_A ⊗ ρ_D` of the marginals.
* `relFiber`: an abstract relative fiber on `A × D` (system constraint `P` on the `D`
  marginal, plus a prescribed readout image `τ` of the full joint state).
* `decoupledProduct_mem_relFiber`: the product belongs to the fiber of the actual state
  as soon as the readout image of the actual state is already decoupled from `A`
  (the initial A0 hypothesis, read through the collar).
* `eq_decoupledProduct_of_subsingleton`, `locallyPurifiable_of_relFiber_subsingleton`:
  subsingleton fiber implies decoupling implies `LocallyPurifiable` for the canonical
  `BC`-marginal of any pure state.
* `relFiber_groupLeft_*`: transport to the manuscript's form (ancilla `A × K₀`,
  system `X`), the shape of `TameRelativeStateFamily.stateSetWithAncilla`.
-/

noncomputable section

open Matrix
open scoped ComplexOrder Kronecker

namespace ExtendibilityPaper
namespace A0FixedAnnulus

variable {A D G B C : Type*}
variable [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
variable [Fintype G] [DecidableEq G] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

/-- The product state of two states. -/
def prodState (σ : QState A) (ω : QState D) : QState (A × D) where
  val := σ.val ⊗ₖ ω.val
  positive := σ.positive.kronecker ω.positive
  trace_one := by rw [Matrix.trace_kronecker, σ.trace_one, ω.trace_one, one_mul]

@[simp] theorem prodState_val (σ : QState A) (ω : QState D) :
    (prodState σ ω).val = σ.val ⊗ₖ ω.val := rfl

/-- The product of the two marginals of a bipartite state. -/
def decoupledProduct (ρ : QState (A × D)) : QState (A × D) :=
  prodState ((QChannel.traceRight A D).mapState ρ) ((QChannel.traceLeft A D).mapState ρ)

theorem decoupledProduct_val (ρ : QState (A × D)) :
    (decoupledProduct ρ).val = partialTraceRight ρ.val ⊗ₖ partialTraceLeft ρ.val := by
  simp [decoupledProduct, QChannel.mapState, QChannel.traceLeft_apply]
  rfl

theorem traceRight_prodState (σ : QState A) (ω : QState D) :
    (QChannel.traceRight A D).mapState (prodState σ ω) = σ := by
  apply QState.ext
  change partialTraceRight (σ.val ⊗ₖ ω.val) = σ.val
  rw [partialTraceRight_kronecker, ω.trace_one, one_smul]

theorem traceLeft_prodState (σ : QState A) (ω : QState D) :
    (QChannel.traceLeft A D).mapState (prodState σ ω) = ω := by
  apply QState.ext
  change (QChannel.traceLeft A D).toLinearMap (σ.val ⊗ₖ ω.val) = ω.val
  rw [QChannel.traceLeft_apply, partialTraceLeft_kronecker, σ.trace_one, one_smul]

/-- A channel on the second factor commutes with taking a product. -/
theorem ancilla_mapState_prodState (Ψ : QChannel D G) (σ : QState A) (ω : QState D) :
    (Ψ.ancilla A).mapState (prodState σ ω) = prodState σ (Ψ.mapState ω) := by
  apply QState.ext
  change Matrix.idTensorMapLM Ψ.toLinearMap (σ.val ⊗ₖ ω.val) = σ.val ⊗ₖ Ψ.toLinearMap ω.val
  exact Matrix.idTensorMap_kronecker _ _ _

theorem decoupledProduct_eq_self_iff (ρ : QState (A × D)) :
    decoupledProduct ρ = ρ ↔
      ρ.val = partialTraceRight ρ.val ⊗ₖ partialTraceLeft ρ.val := by
  constructor
  · intro h
    rw [← decoupledProduct_val, h]
  · intro h
    apply QState.ext
    rw [decoupledProduct_val]
    exact h.symm

/-! ### The abstract relative fiber -/

/-- Relative fiber: states on `A × D` whose `D`-marginal satisfies the system constraint
`P` and whose image under the readout `Ψ` (acting on `D`, with `A` as spectator) is the
prescribed joint state `τ`.  This is the shape of
`TameRelativeStateFamily.stateSetWithAncilla`. -/
def relFiber (P : Set (QState D)) (Ψ : QChannel D G) (τ : QState (A × G)) :
    Set (QState (A × D)) :=
  {ω | (QChannel.traceLeft A D).mapState ω ∈ P ∧ (Ψ.ancilla A).mapState ω = τ}

/-- The readout image of `ρ` is already decoupled from `A`. -/
def ReadoutDecoupled (Ψ : QChannel D G) (ρ : QState (A × D)) : Prop :=
  (Ψ.ancilla A).mapState ρ =
    prodState ((QChannel.traceRight A D).mapState ρ)
      (Ψ.mapState ((QChannel.traceLeft A D).mapState ρ))

/-- The product of the marginals lies in the relative fiber of the actual state. -/
theorem decoupledProduct_mem_relFiber {P : Set (QState D)} {Ψ : QChannel D G}
    {τ : QState (A × G)} {ρ : QState (A × D)} (hρ : ρ ∈ relFiber P Ψ τ)
    (hdec : ReadoutDecoupled Ψ ρ) : decoupledProduct ρ ∈ relFiber P Ψ τ := by
  refine ⟨?_, ?_⟩
  · rw [decoupledProduct, traceLeft_prodState]
    exact hρ.1
  · rw [decoupledProduct, ancilla_mapState_prodState, ← hρ.2]
    exact hdec.symm

/-- Decoupling of the readout follows from decoupling of any larger marginal
through which the readout factors (here: the initial A0 hypothesis on `C`). -/
theorem ReadoutDecoupled.of_factor {E : Type*} [Fintype E] [DecidableEq E]
    (Λ : QChannel D E) (Θ : QChannel E G) {ρ : QState (A × D)}
    (h : ReadoutDecoupled Λ ρ) : ReadoutDecoupled (Θ.comp Λ) ρ := by
  unfold ReadoutDecoupled at h ⊢
  rw [QChannel.mapState_ancilla_comp, h, ancilla_mapState_prodState,
    QChannel.mapState_comp]

/-! ### Core lemma: a subsingleton fiber forces decoupling -/

/-- Abstract core of the A0 step: a subsingleton set containing both the state and the
product of its marginals forces the state to be decoupled. -/
theorem eq_decoupledProduct_of_subsingleton {S : Set (QState (A × D))}
    (hS : S.Subsingleton) {ρ : QState (A × D)} (hρ : ρ ∈ S)
    (hprod : decoupledProduct ρ ∈ S) : ρ = decoupledProduct ρ :=
  hS hρ hprod

theorem val_eq_of_subsingleton {S : Set (QState (A × D))}
    (hS : S.Subsingleton) {ρ : QState (A × D)} (hρ : ρ ∈ S)
    (hprod : decoupledProduct ρ ∈ S) :
    ρ.val = partialTraceRight ρ.val ⊗ₖ partialTraceLeft ρ.val := by
  rw [← decoupledProduct_val, ← eq_decoupledProduct_of_subsingleton hS hρ hprod]

/-- Same, for the relative fiber: if the fiber is a subsingleton and the readout image
of the actual state is already decoupled from `A`, the actual state is decoupled. -/
theorem eq_decoupledProduct_of_relFiber_subsingleton {P : Set (QState D)}
    {Ψ : QChannel D G} {τ : QState (A × G)}
    (hS : (relFiber P Ψ τ).Subsingleton) {ρ : QState (A × D)}
    (hρ : ρ ∈ relFiber P Ψ τ) (hdec : ReadoutDecoupled Ψ ρ) :
    ρ = decoupledProduct ρ :=
  eq_decoupledProduct_of_subsingleton hS hρ (decoupledProduct_mem_relFiber hρ hdec)

/-! ### Connection to local purifiability -/

/-- If `ψ` is a pure state on `A × B × C` purifying `σ = ψ|_{BC}`, and the relative fiber
of `ψ|_{AC}` is a subsingleton with decoupled readout, then `σ` is locally purifiable
(`def:loc_puri`, via `locallyPurifiable_iff_product_of_purification`). -/
theorem locallyPurifiable_of_relFiber_subsingleton
    {ψ : QState (A × B × C)} (hψ : LocalPurifiabilityEntropy.IsPure ψ)
    {P : Set (QState C)} {Ψ : QChannel C G}
    (hS : (relFiber P Ψ ((Ψ.ancilla A).mapState (LocalPurifiabilityEntropy.marginalAC ψ))).Subsingleton)
    (hP : (QChannel.traceLeft A C).mapState (LocalPurifiabilityEntropy.marginalAC ψ) ∈ P)
    (hdec : ReadoutDecoupled Ψ (LocalPurifiabilityEntropy.marginalAC ψ)) :
    LocallyPurifiable (MarkovTensor.marginalBC ψ) := by
  rw [locallyPurifiable_iff_product_of_purification _ ψ hψ rfl]
  have hmem : LocalPurifiabilityEntropy.marginalAC ψ ∈
      relFiber P Ψ ((Ψ.ancilla A).mapState (LocalPurifiabilityEntropy.marginalAC ψ)) :=
    ⟨hP, rfl⟩
  exact val_eq_of_subsingleton hS hmem
    (decoupledProduct_mem_relFiber hmem hdec)

/-! ### Reading the initial hypothesis through the collar -/

theorem traceRight_ancilla_mapState (Λ : QChannel D G) (ρ : QState (A × D)) :
    (QChannel.traceRight A G).mapState ((Λ.ancilla A).mapState ρ) =
      (QChannel.traceRight A D).mapState ρ := by
  apply QState.ext
  exact ImmersedStateRecovery.partialTraceRight_ancilla Λ ρ.val

theorem traceLeft_ancilla_mapState (Λ : QChannel D G) (ρ : QState (A × D)) :
    (QChannel.traceLeft A G).mapState ((Λ.ancilla A).mapState ρ) =
      Λ.mapState ((QChannel.traceLeft A D).mapState ρ) := by
  apply QState.ext
  ext g g'
  change (QChannel.traceLeft A G).toLinearMap (Matrix.idTensorMapLM Λ.toLinearMap ρ.val) g g' =
    Λ.toLinearMap ((QChannel.traceLeft A D).toLinearMap ρ.val) g g'
  simp only [QChannel.traceLeft_apply, partialTraceLeft_apply, idTensorMapLM_apply,
    idTensorMap_apply]
  have hsum : partialTraceLeft ρ.val = ∑ x, bipartiteBlock ρ.val x x := by
    ext i j
    simp [partialTraceLeft_apply, bipartiteBlock_apply, Matrix.sum_apply]
  rw [hsum, ← Matrix.sum_apply, ← map_sum]

/-- The initial A0 hypothesis, in the form "the readout image of the state is a product of
`A` with something", is exactly readout decoupling. -/
theorem ReadoutDecoupled.of_image_product (Λ : QChannel D G) {ρ : QState (A × D)}
    {ω : QState G} (h : (Λ.ancilla A).mapState ρ = prodState ((QChannel.traceRight A D).mapState ρ) ω) :
    ReadoutDecoupled Λ ρ := by
  unfold ReadoutDecoupled
  have h2 := congrArg (QChannel.traceLeft A G).mapState h
  rw [traceLeft_ancilla_mapState, traceLeft_prodState] at h2
  rw [h, h2]

/-! ### Witnessed relative fibers (the actual shape of the project's relative sets) -/

section Witnessed
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Witnessed relative fiber: `ω` is the `Res`-image of a positive witness `w` on `A × W`
whose system marginal is consistent (`Cons`), and the readout `Ψ` of `ω` is the prescribed
joint state `τ`.  By `TameRelativeStateFamily.mem_stateSetWithAncilla_iff_witness` this is
the project's `TameRelativeStateFamily.stateSetWithAncilla`
(`Cons = witnessSet`, `Res = witnessReadout`, `Ψ = readout`). -/
def witFiber (Cons : Set (QState W)) (Res : QChannel W D) (Ψ : QChannel D G)
    (τ : QState (A × G)) : Set (QState (A × D)) :=
  {ω | (∃ w : QState (A × W), (QChannel.traceLeft A W).mapState w ∈ Cons ∧
      (Res.ancilla A).mapState w = ω) ∧ (Ψ.ancilla A).mapState ω = τ}

/-- The product of the marginals of a witnessed element is again witnessed (by the product of
the marginals of the witness), with the same marginal on the system. -/
theorem decoupledProduct_mem_witFiber {Cons : Set (QState W)} {Res : QChannel W D}
    {Ψ : QChannel D G} {τ : QState (A × G)} {ρ : QState (A × D)}
    (hρ : ρ ∈ witFiber Cons Res Ψ τ) (hdec : ReadoutDecoupled Ψ ρ) :
    decoupledProduct ρ ∈ witFiber Cons Res Ψ τ := by
  obtain ⟨⟨w, hwC, hwρ⟩, hτ⟩ := hρ
  refine ⟨⟨prodState ((QChannel.traceRight A W).mapState w)
      ((QChannel.traceLeft A W).mapState w), ?_, ?_⟩, ?_⟩
  · rw [traceLeft_prodState]; exact hwC
  · rw [ancilla_mapState_prodState, decoupledProduct, ← hwρ,
      traceRight_ancilla_mapState, traceLeft_ancilla_mapState]
  · rw [decoupledProduct, ancilla_mapState_prodState, ← hτ]
    exact hdec.symm

theorem eq_decoupledProduct_of_witFiber_subsingleton {Cons : Set (QState W)}
    {Res : QChannel W D} {Ψ : QChannel D G} {τ : QState (A × G)}
    (hS : (witFiber Cons Res Ψ τ).Subsingleton) {ρ : QState (A × D)}
    (hρ : ρ ∈ witFiber Cons Res Ψ τ) (hdec : ReadoutDecoupled Ψ ρ) :
    ρ = decoupledProduct ρ :=
  eq_decoupledProduct_of_subsingleton hS hρ (decoupledProduct_mem_witFiber hρ hdec)

end Witnessed

/-! ### Transport to the manuscript's form: ancilla `A × K`, system `X` -/

section Paper
variable {K X F : Type*}
variable [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype F] [DecidableEq F]

theorem groupLeft_injective : Function.Injective
    (MarkovTensor.groupLeft : QState (A × K × X) → QState ((A × K) × X)) := by
  intro ω ω' h
  apply QState.ext
  have := congrArg QState.val h
  simp only [MarkovTensor.groupLeft_val] at this
  ext ⟨a, k, x⟩ ⟨a', k', x'⟩
  exact congrFun (congrFun this ((a, k), x)) ((a', k'), x')

theorem traceLeft_groupLeft (ω : QState (A × K × X)) :
    (QChannel.traceLeft (A × K) X).mapState (MarkovTensor.groupLeft ω) =
      (QChannel.traceLeft K X).mapState ((QChannel.traceLeft A (K × X)).mapState ω) := by
  apply QState.ext
  ext x x'
  change (QChannel.traceLeft (A × K) X).toLinearMap (MarkovTensor.groupLeft ω).val x x' =
    (QChannel.traceLeft K X).toLinearMap ((QChannel.traceLeft A (K × X)).toLinearMap ω.val) x x'
  simp [QChannel.traceLeft_apply, partialTraceLeft_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem ancilla_groupLeft (Φ : QChannel X F) (ω : QState (A × K × X)) :
    (Φ.ancilla (A × K)).mapState (MarkovTensor.groupLeft ω) =
      MarkovTensor.groupLeft (((Φ.ancilla K).ancilla A).mapState ω) := by
  apply QState.ext
  ext ⟨⟨a, k⟩, f⟩ ⟨⟨a', k'⟩, f'⟩
  rfl

/-- A subsingleton relative fiber in the manuscript's form (ancilla `Ã = A K`, system `X`
with constraint `P`, readout `Φ`, prescribed joint collar state `τ`) gives a subsingleton
fiber in the regrouped form (ancilla `A`, system `K X`). -/
theorem relFiber_subsingleton_regroup (P : Set (QState X)) (Φ : QChannel X F)
    (τ' : QState (A × K × F))
    (hS : (relFiber (A := A × K) P Φ (MarkovTensor.groupLeft τ')).Subsingleton) :
    (relFiber (A := A) {υ : QState (K × X) | (QChannel.traceLeft K X).mapState υ ∈ P}
      (Φ.ancilla K) τ').Subsingleton := by
  intro ω hω ω' hω'
  apply groupLeft_injective
  apply hS
  · refine ⟨?_, ?_⟩
    · rw [traceLeft_groupLeft]; exact hω.1
    · rw [ancilla_groupLeft, hω.2]
  · refine ⟨?_, ?_⟩
    · rw [traceLeft_groupLeft]; exact hω'.1
    · rw [ancilla_groupLeft, hω'.2]

/-- **A0 step** (manuscript `thm:extend-A0`, case `B'C' = BC`).  `ψ` is a pure state on
`A × B' × (K × X)` (`K = C⁻`, `X = C' ∖ C⁻`, `C' ≅ K × X`) purifying `σ|_{B'C'}`.
`Φ : X → F` is the fixed-collar readout of the annulus, `P` the system constraint of the
relative set.  Assume

* the relative fiber `IC_rel(X, τ)` with `τ` the actual readout image on `(A K) F` is a
  subsingleton (fixed-boundary annulus uniqueness);
* the actual `X`-marginal satisfies the system constraint `P` (the actual state is in the
  set);
* the readout image of the actual state is decoupled from `A`
  (from `σ̄_{AC} = σ̄_A ⊗ σ̄_C`).

Then `σ|_{B'C'}` is locally purifiable. -/
theorem locallyPurifiable_of_paper_fiber_subsingleton
    {ψ : QState (A × B × (K × X))} (hψ : LocalPurifiabilityEntropy.IsPure ψ)
    {P : Set (QState X)} {Φ : QChannel X F}
    (hS : (relFiber (A := A × K) P Φ ((Φ.ancilla (A × K)).mapState
      (MarkovTensor.groupLeft (LocalPurifiabilityEntropy.marginalAC ψ)))).Subsingleton)
    (hP : (QChannel.traceLeft K X).mapState ((QChannel.traceLeft A (K × X)).mapState
      (LocalPurifiabilityEntropy.marginalAC ψ)) ∈ P)
    (hdec : ReadoutDecoupled (Φ.ancilla K) (LocalPurifiabilityEntropy.marginalAC ψ)) :
    LocallyPurifiable (MarkovTensor.marginalBC ψ) := by
  refine locallyPurifiable_of_relFiber_subsingleton (A := A) (B := B) (C := K × X)
    (G := K × F) (Ψ := Φ.ancilla K)
    (P := {υ : QState (K × X) | (QChannel.traceLeft K X).mapState υ ∈ P}) hψ ?_ hP hdec
  apply relFiber_subsingleton_regroup
  rwa [ancilla_groupLeft] at hS

/-- Regrouping for witnessed fibers: ancilla `A × K`, system `D` with witness `W` becomes
ancilla `A`, system `K × D` with witness `K × W`. -/
theorem witFiber_subsingleton_regroup {W : Type*} [Fintype W] [DecidableEq W]
    (Cons : Set (QState W)) (Res : QChannel W D) (Ψ : QChannel D G)
    (τ' : QState (A × K × G))
    (hS : (witFiber (A := A × K) Cons Res Ψ (MarkovTensor.groupLeft τ')).Subsingleton) :
    (witFiber (A := A) {υ : QState (K × W) | (QChannel.traceLeft K W).mapState υ ∈ Cons}
      (Res.ancilla K) (Ψ.ancilla K) τ').Subsingleton := by
  have key : ∀ ω ∈ witFiber (A := A) {υ : QState (K × W) |
      (QChannel.traceLeft K W).mapState υ ∈ Cons} (Res.ancilla K) (Ψ.ancilla K) τ',
      MarkovTensor.groupLeft ω ∈ witFiber (A := A × K) Cons Res Ψ (MarkovTensor.groupLeft τ') := by
    rintro ω ⟨⟨w, hwC, hwω⟩, hτ⟩
    refine ⟨⟨MarkovTensor.groupLeft w, ?_, ?_⟩, ?_⟩
    · rw [traceLeft_groupLeft]; exact hwC
    · rw [ancilla_groupLeft, hwω]
    · rw [ancilla_groupLeft, hτ]
  intro ω hω ω' hω'
  exact groupLeft_injective (hS (key ω hω) (key ω' hω'))

/-- **A0 step, witnessed form** (manuscript `thm:extend-A0`, case `B'C' = BC`).
`ψ` is a pure state on `A × B' × (K × D)` (`K = C⁻`, `D` the annulus `X = C' ∖ C⁻`,
`C' ≅ K × D`), purifying `σ|_{B'C'}`.  `Cons`, `Res`, `Φ` are the witness constraint set,
the witness-to-annulus restriction and the fixed-collar readout of the relative set.
Hypotheses:

* `hS`: `IC_rel(X, τ)` is a subsingleton, ancilla `Ã = A K`, `τ` the actual readout image
  (fixed-boundary annulus uniqueness);
* `hmem`: the actual state `ψ|_{AC'}` has a witness `σ̄_{Ã X^{+2r_1}}` (regrouped form);
* `hdec`: the readout image of the actual state is decoupled from `A`, which is what the
  initial hypothesis `σ̄_{AC} = σ̄_A ⊗ σ̄_C` gives (see `ReadoutDecoupled.of_image_product`,
  `ReadoutDecoupled.of_factor`).

Conclusion: `σ|_{B'C'}` is locally purifiable. -/
theorem locallyPurifiable_of_paper_witFiber_subsingleton
    {W : Type*} [Fintype W] [DecidableEq W]
    {ψ : QState (A × B × (K × D))} (hψ : LocalPurifiabilityEntropy.IsPure ψ)
    {Cons : Set (QState W)} {Res : QChannel W D} {Φ : QChannel D F}
    (hS : (witFiber (A := A × K) Cons Res Φ (MarkovTensor.groupLeft
      (((Φ.ancilla K).ancilla A).mapState (LocalPurifiabilityEntropy.marginalAC ψ)))).Subsingleton)
    (hmem : ∃ w : QState (A × K × W),
      (QChannel.traceLeft K W).mapState ((QChannel.traceLeft A (K × W)).mapState w) ∈ Cons ∧
        ((Res.ancilla K).ancilla A).mapState w = LocalPurifiabilityEntropy.marginalAC ψ)
    (hdec : ReadoutDecoupled (Φ.ancilla K) (LocalPurifiabilityEntropy.marginalAC ψ)) :
    LocallyPurifiable (MarkovTensor.marginalBC ψ) := by
  rw [locallyPurifiable_iff_product_of_purification _ ψ hψ rfl]
  have hmem' : LocalPurifiabilityEntropy.marginalAC ψ ∈ witFiber (A := A)
      {υ : QState (K × W) | (QChannel.traceLeft K W).mapState υ ∈ Cons}
      (Res.ancilla K) (Φ.ancilla K)
      (((Φ.ancilla K).ancilla A).mapState (LocalPurifiabilityEntropy.marginalAC ψ)) := by
    obtain ⟨w, hw, hwψ⟩ := hmem
    exact ⟨⟨w, hw, hwψ⟩, rfl⟩
  have hS' := witFiber_subsingleton_regroup Cons Res Φ _ hS
  exact val_eq_of_subsingleton hS' hmem' (decoupledProduct_mem_witFiber hmem' hdec)

end Paper

/-! ### The project's relative sets are witnessed fibers -/

section Geometric
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Geometry Geometry.TameParameterSpace Geometry.TameRelative
open TameStateFamily
universe u v w uE

variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} (F : Reference b R fixed)
variable {U : Set (Ambient d)} (data : BallDataOn H U R) (a : ℝ) (ha : 0 ≤ a) (haR : a < R)
variable {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2 * r < a)

/-- `TameRelativeStateFamily.stateSetWithAncilla` is the witnessed fiber with the witness
constraint set `witnessSet`, restriction `witnessReadout` and readout `readout`. -/
theorem stateSetWithAncilla_eq_witFiber (E : Type uE) [Fintype E] [DecidableEq E]
    (τ : QState (E × TameRelativeStateFamily.FixedBasis H F)) (p : Region F) :
    TameRelativeStateFamily.stateSetWithAncilla F data a ha haR hr hrR hw E τ p =
      witFiber (A := E)
        (TameSelectedStateFamily.witnessSet data a ha haR fixed r hrR p.val)
        (TameSelectedStateFamily.witnessReadout a ha haR fixed r p.val)
        (TameRelativeStateFamily.readout H F p) τ := by
  ext ρ
  rw [TameRelativeStateFamily.mem_stateSetWithAncilla_iff_witness F data a ha haR hr hrR hw E τ p]
  constructor
  · rintro ⟨σ, hσ, he, hτ⟩
    exact ⟨⟨σ, hσ, he⟩, he ▸ hτ⟩
  · rintro ⟨⟨σ, hσ, he⟩, hτ⟩
    exact ⟨σ, hσ, he, he ▸ hτ⟩

/-- **A0 on larger scales, geometric instance.**  Let `p` be an annulus point of the fixed
reference `F` and `K` the type of the inner ball `C⁻`.  If the genuine relative information
convex set `stateSetWithAncilla … (A × K) …` (prescribed joint collar state: the actual one)
is a subsingleton — which `RoundPathRecovery.relative_subsingleton` provides for round
shells with arbitrary ancilla — and the actual state is witnessed and has decoupled collar
readout, then the purified state `ψ` of `B' C'` is locally purifiable. -/
theorem locallyPurifiable_of_stateSetWithAncilla_subsingleton
    {A K B : Type*} [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
    [Fintype B] [DecidableEq B] (p : Region F)
    {ψ : QState (A × B × (K × OriginalBasis (H := H) p.val))}
    (hψ : LocalPurifiabilityEntropy.IsPure ψ)
    (hS : (TameRelativeStateFamily.stateSetWithAncilla F data a ha haR hr hrR hw (A × K)
      (MarkovTensor.groupLeft
        ((((TameRelativeStateFamily.readout H F p).ancilla K).ancilla A).mapState
          (LocalPurifiabilityEntropy.marginalAC ψ))) p).Subsingleton)
    (hmem : ∃ w : QState (A × K × TameSelectedStateFamily.WitnessBasis (H := H) a ha haR p.val fixed r),
      (QChannel.traceLeft K _).mapState ((QChannel.traceLeft A _).mapState w) ∈
          TameSelectedStateFamily.witnessSet data a ha haR fixed r hrR p.val ∧
        (((TameSelectedStateFamily.witnessReadout a ha haR fixed r p.val).ancilla K).ancilla A).mapState w =
          LocalPurifiabilityEntropy.marginalAC ψ)
    (hdec : ReadoutDecoupled ((TameRelativeStateFamily.readout H F p).ancilla K)
      (LocalPurifiabilityEntropy.marginalAC ψ)) :
    LocallyPurifiable (MarkovTensor.marginalBC ψ) := by
  rw [stateSetWithAncilla_eq_witFiber F data a ha haR hr hrR hw] at hS
  exact locallyPurifiable_of_paper_witFiber_subsingleton hψ hS hmem hdec

end Geometric

section Round
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
open Geometry Geometry.RoundAnnulus Geometry.TameRelative Geometry.MicroRecipe
open TameRelativeFiniteSource TameStateFamily
universe uR uAnc

variable {d : ℕ} [NeZero d]
variable (center : Ambient d) (L R : ℝ) (hR : 0 < R) (hL : 4 * R ≤ L)
variable (p : Region (terminalReference d center L R hR hL))
variable (γ : Path p (Region.basePoint (terminalReference d center L R hR hL)))
variable {r : ℝ} (hr : 0 < r)
variable (hceiling : r ≤ (RoundPathRecovery.guard center L R hR hL p γ).ceiling)
variable {V : Set (Ambient d)}
variable (hguard : closedBall 0 (RoundPathRecovery.guard center L R hR hL p γ).radius ⊆ V)
variable (H : AmbientSpinSystem.{0, uR} (Ambient d))
variable (hV : Bornology.IsBounded V) (σ : H.RegionState V hV)
variable {micro : ℝ} (hmicro : 0 < micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic * r)
variable (hσ : FiniteSource.IsExtendible hV σ (standardScheduledConfigurations d micro r))

include hguard hmicro hsmall hσ in
/-- **Large-scale local purifiability (A0), round terminal-shell instance, conditional on
the identification of the data with the physical region.**  For the round annulus point `p`
joined to the terminal shell by a path `γ` (finite data `σ` extendible on the scheduled
scale), a pure `ψ` on `A × B' × (K × OriginalBasis p)` purifying `σ|_{B'C'}` with
`C' ≅ K × OriginalBasis p`, a witness `w` for the actual `ψ|_{AC'}`, and decoupled collar
readout (consequence of the initial A0 hypothesis `σ̄_{AC} = σ̄_A ⊗ σ̄_C`), the state on
`B'C'` is locally purifiable.  The fixed-boundary annulus uniqueness input is
`RoundPathRecovery.relative_subsingleton`, applied with the ancilla `A × K`. -/
theorem round_locallyPurifiable
    {A K B : Type uAnc} [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
    [Fintype B] [DecidableEq B]
    {ψ : QState (A × B × (K × OriginalBasis (H := H) p.val))}
    (hψ : LocalPurifiabilityEntropy.IsPure ψ)
    (hmem : ∃ w : QState (A × K × TameSelectedStateFamily.WitnessBasis (H := H) (8 * r)
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hr.le) (MainScales.constants_working_width_lt hr
          (hceiling.trans (RoundPathRecovery.guard center L R hR hL p γ).scale_bound))
        p.val (fixedOuter d) r),
      (QChannel.traceLeft K _).mapState ((QChannel.traceLeft A _).mapState w) ∈
          TameSelectedStateFamily.witnessSet (BallDataOn.ofFiniteState (H := H) (R := R) hV σ)
            (8 * r) (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hr.le) (MainScales.constants_working_width_lt hr
              (hceiling.trans (RoundPathRecovery.guard center L R hR hL p γ).scale_bound))
            (fixedOuter d) r (MainScales.constants_reference_le_data hr
              (hceiling.trans (RoundPathRecovery.guard center L R hR hL p γ).scale_bound)) p.val ∧
        (((TameSelectedStateFamily.witnessReadout (8 * r) (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hr.le)
          (MainScales.constants_working_width_lt hr
            (hceiling.trans (RoundPathRecovery.guard center L R hR hL p γ).scale_bound))
          (fixedOuter d) r p.val).ancilla K).ancilla A).mapState w =
          LocalPurifiabilityEntropy.marginalAC ψ)
    (hdec : ReadoutDecoupled
      ((TameRelativeStateFamily.readout H (terminalReference d center L R hR hL) p).ancilla K)
      (LocalPurifiabilityEntropy.marginalAC ψ)) :
    LocallyPurifiable (MarkovTensor.marginalBC ψ) := by
  refine locallyPurifiable_of_stateSetWithAncilla_subsingleton
    (terminalReference d center L R hR hL)
    (BallDataOn.ofFiniteState (H := H) (R := R) hV σ) (8 * r) (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hr.le)
    (MainScales.constants_working_width_lt hr
      (hceiling.trans (RoundPathRecovery.guard center L R hR hL p γ).scale_bound)) hr
    (MainScales.constants_reference_le_data hr
      (hceiling.trans (RoundPathRecovery.guard center L R hR hL p γ).scale_bound))
    (by linarith) p hψ ?_ hmem hdec
  exact RoundPathRecovery.relative_subsingleton center L R hR hL p γ hr hceiling hguard
    H hV σ hmicro hsmall hσ (A × K) _

end Round

end A0FixedAnnulus
end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.A0FixedAnnulus.eq_decoupledProduct_of_subsingleton,
      ``ExtendibilityPaper.A0FixedAnnulus.decoupledProduct_mem_relFiber,
      ``ExtendibilityPaper.A0FixedAnnulus.locallyPurifiable_of_relFiber_subsingleton,
      ``ExtendibilityPaper.A0FixedAnnulus.decoupledProduct_mem_witFiber,
      ``ExtendibilityPaper.A0FixedAnnulus.ReadoutDecoupled.of_factor,
      ``ExtendibilityPaper.A0FixedAnnulus.ReadoutDecoupled.of_image_product,
      ``ExtendibilityPaper.A0FixedAnnulus.witFiber_subsingleton_regroup,
      ``ExtendibilityPaper.A0FixedAnnulus.locallyPurifiable_of_paper_witFiber_subsingleton,
      ``ExtendibilityPaper.A0FixedAnnulus.stateSetWithAncilla_eq_witFiber,
      ``ExtendibilityPaper.A0FixedAnnulus.locallyPurifiable_of_stateSetWithAncilla_subsingleton,
      ``ExtendibilityPaper.A0FixedAnnulus.round_locallyPurifiable] do
    unless (← getEnv).contains decl do
      throwError "Missing declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
