import ExtendibilityPaper.SectionNine.Reverse
import ExtendibilityPaper.Quantum.LocalPurifiabilityRecovery
import ExtendibilityPaper.Quantum.FiniteConfigurationCoordinates

/-! # Reverse recovery from forward recovery when E is trivial

Let the register E be one-dimensional. Forward recovery on a state of
ABCDE is then a channel from B to BC which reconstructs the ABC marginal
from its AB marginal. Reverse recovery is a channel from B to BA which
reconstructs the same ABC marginal from its BC marginal. Both discard D.

The first forces equality in strong subadditivity for the ABC marginal
(`isMarkov_of_right_recovery`). Equality in strong subadditivity gives the
second through the completed Petz channel of the left endpoint
(`leftRecovery_recovers`). The state on ABCDE need not be pure.
-/

noncomputable section
open Matrix
open scoped ComplexOrder
namespace ExtendibilityPaper.SectionNine
open MarkovTensor LocalPurifiabilityEntropy ImmersedStateRecovery

variable {A B C D E : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable [Fintype E] [DecidableEq E]

/-- The ABC marginal of a state on ABCDE. It is the target of the forward
recovery equation. -/
def lineMarginal (ψ : QState (A × B × C × D × E)) : QState (A × B × C) :=
  (readBC.ancilla A).mapState ψ

theorem lineMarginal_apply (ψ : QState (A × B × C × D × E))
    (a a' : A) (b b' : B) (c c' : C) :
    (lineMarginal ψ).val (a,b,c) (a',b',c') =
      ∑ z : D × E, ψ.val (a,b,c,z) (a',b',c',z) := rfl

/-- The ABE input of the forward recovery equation. -/
theorem forwardInput_apply (ψ : QState (A × B × C × D × E))
    (a a' : A) (b b' : B) (e e' : E) :
    ((readBE.ancilla A).mapState ψ).val (a,b,e) (a',b',e') =
      ∑ d : D, ∑ c : C, ψ.val (a,b,c,d,e) (a',b',c,d,e') := by
  simp [readBE, QChannel.comp, QChannel.ancilla, QChannel.mapState,
    idTensorMapLM_apply, idTensorMap_apply, bipartiteBlock_apply,
    partialTraceLeft_apply]

/-- The CBE input of the reverse recovery equation. -/
theorem reverseInput_apply (ψ : QState (A × B × C × D × E))
    (c c' : C) (b b' : B) (e e' : E) :
    ((readBE.ancilla C).mapState (relabel swapAC ψ)).val (c,b,e) (c',b',e') =
      ∑ d : D, ∑ a : A, ψ.val (a,b,c,d,e) (a,b',c',d,e') := by
  simp [readBE, QChannel.comp, QChannel.ancilla, QChannel.mapState,
    idTensorMapLM_apply, idTensorMap_apply, bipartiteBlock_apply,
    partialTraceLeft_apply, relabel, equivReindexMap,
    Matrix.reindex_apply, Matrix.submatrix_apply, swapAC]

/-- The CBA target of the reverse recovery equation is the ABC marginal
read in the opposite order. -/
theorem reverseTarget_apply (ψ : QState (A × B × C × D × E))
    (c c' : C) (b b' : B) (a a' : A) :
    ((readBC.ancilla C).mapState (relabel swapAC ψ)).val (c,b,a) (c',b',a') =
      (lineMarginal ψ).val (a,b,c) (a',b',c') := rfl

/-- With E trivial, a forward recovery channel reconstructs the ABC
marginal from its AB marginal, so that marginal saturates strong
subadditivity. -/
theorem lineMarginal_isMarkov_of_forward [Unique E] (ψ : QState (A × B × C × D × E))
    (R : QChannel (B × E) (B × C))
    (hR : (R.ancilla A).mapState ((readBE.ancilla A).mapState ψ) =
      (readBC.ancilla A).mapState ψ) :
    IsMarkov (lineMarginal ψ).val (lineMarginal ψ).positive.isHermitian := by
  let R' : QChannel B (B × C) := R.comp (QChannel.reindex (Equiv.prodUnique B E).symm)
  refine isMarkov_of_right_recovery _ ⟨(lineMarginal ψ).positive,(lineMarginal ψ).trace_one⟩
    R'.toLinearMap R'.cptp ?_
  ext ⟨a,b,c⟩ ⟨a',b',c'⟩
  have h := congrArg (fun τ : QState (A × B × C) => τ.val (a,b,c) (a',b',c')) hR
  change R.toLinearMap (bipartiteBlock ((readBE.ancilla A).mapState ψ).val a a') (b,c) (b',c') =
    (lineMarginal ψ).val (a,b,c) (a',b',c') at h
  rw [← h]
  change R.toLinearMap (equivReindexMap (Equiv.prodUnique B E).symm
    (bipartiteBlock (partialTraceRight ((lineMarginal ψ).val.submatrix
      (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C))) a a')) (b,c) (b',c') = _
  apply congrArg (fun X => R.toLinearMap X (b,c) (b',c'))
  ext ⟨b₁,e₁⟩ ⟨b₂,e₂⟩
  rw [Subsingleton.elim e₁ default, Subsingleton.elim e₂ default]
  change (∑ c : C, (lineMarginal ψ).val (a,b₁,c) (a',b₂,c)) =
    ((readBE.ancilla A).mapState ψ).val (a,b₁,default) (a',b₂,default)
  rw [forwardInput_apply, Finset.sum_comm]
  simp only [lineMarginal_apply, Fintype.sum_prod_type, Fintype.sum_unique]

/-- With E trivial, equality in strong subadditivity for the ABC marginal
gives reverse recovery: the completed Petz channel of the left endpoint
reconstructs the purifier A from B beside the spectator C. -/
theorem reverseRecoveryOn_of_lineMarginal_isMarkov [Unique E]
    (ψ : QState (A × B × C × D × E))
    (hM : IsMarkov (lineMarginal ψ).val (lineMarginal ψ).positive.isHermitian) :
    ReverseRecoveryOn ψ := by
  let L := leftRecovery (lineMarginal ψ)
  have hL := leftRecovery_recovers (lineMarginal ψ) hM
  refine ⟨(QChannel.reindex (Equiv.prodComm A B)).comp
    (L.comp (QChannel.reindex (Equiv.prodUnique B E))), QState.ext ?_⟩
  ext ⟨c,b,a⟩ ⟨c',b',a'⟩
  have h := congrArg (fun M => M ((a,b),c) ((a',b'),c')) hL
  change L.toLinearMap (bipartiteSlice (partialTraceLeft (lineMarginal ψ).val) c c')
    (a,b) (a',b') = (lineMarginal ψ).val (a,b,c) (a',b',c') at h
  rw [reverseTarget_apply, ← h]
  change L.toLinearMap (equivReindexMap (Equiv.prodUnique B E)
    (bipartiteBlock ((readBE.ancilla C).mapState (relabel swapAC ψ)).val c c'))
    (a,b) (a',b') = _
  apply congrArg (fun X => L.toLinearMap X (a,b) (a',b'))
  ext b₁ b₂
  change ((readBE.ancilla C).mapState (relabel swapAC ψ)).val (c,b₁,default) (c',b₂,default) =
    ∑ a : A, (lineMarginal ψ).val (a,b₁,c) (a,b₂,c')
  rw [reverseInput_apply, Finset.sum_comm]
  simp only [lineMarginal_apply, Fintype.sum_prod_type, Fintype.sum_unique]

/-- With E trivial, forward recovery on a state of ABCDE gives reverse
recovery on the same state. -/
theorem reverseRecoveryOn_of_forward_of_unique [Unique E] (ψ : QState (A × B × C × D × E))
    (R : QChannel (B × E) (B × C))
    (hR : (R.ancilla A).mapState ((readBE.ancilla A).mapState ψ) =
      (readBC.ancilla A).mapState ψ) :
    ReverseRecoveryOn ψ :=
  reverseRecoveryOn_of_lineMarginal_isMarkov ψ (lineMarginal_isMarkov_of_forward ψ R hR)

/-- With E trivial, a locally extendible state is reverse extendible. -/
theorem reverseExtendible_of_locallyExtendible_of_unique [Unique E]
    (σ : QState (B × C × D × E)) (h : LocallyExtendible σ) : ReverseExtendible σ := by
  obtain ⟨R,hR⟩ := h
  exact reverseRecoveryOn_of_forward_of_unique σ.purification R
    (hR.on_state σ.purification (canonicalPurification_marginal σ))

open FiniteSystem

/-- If the region E of a finite configuration contains no spin, every
extendible support marginal is reverse extendible. -/
theorem reverse_of_empty_site_E {Ω : Type*} [DecidableEq Ω]
    (H : Ω → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
    (p : FiniteLocalAxioms.Configuration Ω) (hE : p.E = ∅)
    (σ : QState (Basis H p.support)) (h : p.Extendible H σ) :
    ReverseExtendible ((QChannel.reindex (p.supportCoordinates H)).mapState σ) := by
  let : IsEmpty (↑p.E) := ⟨fun i => by simpa [hE] using i.property⟩
  let : Unique (Basis H p.E) := inferInstanceAs (Unique ((i : p.E) → H i))
  exact reverseExtendible_of_locallyExtendible_of_unique _
    ((FiniteLocalAxioms.Configuration.extendible_iff_coordinates H p σ).mp h)

end ExtendibilityPaper.SectionNine

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.lineMarginal_isMarkov_of_forward,
      ``ExtendibilityPaper.SectionNine.reverseRecoveryOn_of_lineMarginal_isMarkov,
      ``ExtendibilityPaper.SectionNine.reverseRecoveryOn_of_forward_of_unique,
      ``ExtendibilityPaper.SectionNine.reverseExtendible_of_locallyExtendible_of_unique,
      ``ExtendibilityPaper.SectionNine.reverse_of_empty_site_E] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
