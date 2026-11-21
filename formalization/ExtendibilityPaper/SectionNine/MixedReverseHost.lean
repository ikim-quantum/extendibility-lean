import ExtendibilityPaper.SectionNine.MixedReverseCoordinates
import ExtendibilityPaper.Quantum.FiniteSystemRelabel

/-! Identify the state used in pure-host reverse monotonicity with the
ordinary BCDE marginal. Then purify any finite mixed host on one extra site. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
namespace ExtendibilityPaper.SectionNine
open Matrix FiniteSystem FiniteLocalAxioms FiniteLocalAxioms.Configuration
open MarkovTensor LocalPurifiabilityEntropy

universe uΩ uH
variable {Ω : Type uΩ} [DecidableEq Ω] {V : Finset Ω}
variable (H : Ω → Type uH) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- The physical BCDE marginal in the four tensor factors in Definition 9.1. -/
def physicalBCDE (p : Configuration Ω) (hp : p.support ⊆ V) (σ : QState (Basis H V)) :=
  relabel (supportCoordinates H p) (p.reference H hp σ)

def relabelEqualSites {S T : Finset Ω} (h : S = T) : Basis H S ≃ Basis H T where
  toFun v i := v ⟨i, h.symm ▸ i.property⟩
  invFun v i := v ⟨i, h ▸ i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem physicalBCDE_eq_trace (p : Configuration Ω) (hp : p.support ⊆ V)
    (σ : QState (Basis H V)) :
    (QChannel.traceLeft (Basis H (V \ p.support)) _).mapState (relabel (hostCoordinates H p hp) σ) =
      physicalBCDE H p hp σ := by
  apply QState.ext
  refine (QChannel.traceLeft_apply _).trans ?_
  ext i j
  rfl

theorem reversePhysicalState_eq_relabel (p : Configuration Ω) (hp : p.support ⊆ V)
    (σ : QState (Basis H V)) :
    reversePhysicalState H p hp σ =
      relabel (factorCoordinates (Equiv.refl _) (relabelEqualSites H (dual_spectator p hp).symm)
        (Equiv.refl _) (Equiv.refl _)) (physicalBCDE H p hp σ) := by
  let f := factorCoordinates (Equiv.refl (Basis H p.B)) (relabelEqualSites H (dual_spectator p hp).symm)
    (Equiv.refl (Basis H p.D)) (Equiv.refl (Basis H p.E))
  have he : (hostCoordinates H (dual V p) (dual_support_subset p hp)).trans swapAC =
      (hostCoordinates H p hp).trans (Equiv.prodCongr (Equiv.refl _) f) := by
    ext x <;> rfl
  unfold reversePhysicalState
  rw [state_relabel_trans,he,← state_relabel_trans,traceLeft_factorCoordinates,
    physicalBCDE_eq_trace]

/-- The pure-host criterion can now be used on a literal physical marginal. -/
theorem reversePhysicalState_iff_physical (p : Configuration Ω) (hp : p.support ⊆ V)
    (σ : QState (Basis H V)) :
    ReverseExtendible (reversePhysicalState H p hp σ) ↔ ReverseExtendible (physicalBCDE H p hp σ) := by
  rw [reversePhysicalState_eq_relabel,reverseExtendible_relabel_iff]

namespace PurifiedHost

/-- One extra finite site houses the purifier. -/
def spin (V : Finset Ω) : Option Ω → Type uH
  | none => ULift.{uH} (Fin (Fintype.card (Basis H V)))
  | some i => H i
instance spinFinite (V : Finset Ω) (i : Option Ω) : Fintype (spin H V i) :=
  match i with
  | none => (inferInstance : Fintype (ULift.{uH} (Fin (Fintype.card (Basis H V)))))
  | some j => (inferInstance : Fintype (H j))
instance spinDecidable (V : Finset Ω) (i : Option Ω) : DecidableEq (spin H V i) :=
  match i with
  | none => (inferInstance : DecidableEq (ULift.{uH} (Fin (Fintype.card (Basis H V)))))
  | some j => (inferInstance : DecidableEq (H j))

abbrev sites (s : Finset Ω) := s.image some
def whole (V : Finset Ω) : Finset (Option Ω) := insert none (sites V)
theorem physical_subset (V : Finset Ω) : sites V ⊆ whole V := Finset.subset_insert _ _

def physicalBasis (V s : Finset Ω) : Basis H s ≃ Basis (spin H V) (sites s) :=
  imageBasisEquiv (spin H V) some (Option.some_injective Ω) s

def purifierBasis (V : Finset Ω) : Basis H V ≃ Basis (spin H V) (whole V \ sites V) := by
  have he : whole V \ sites V = {none} := by ext i; cases i <;> simp [whole,sites]
  let enc : Basis H V ≃ spin H V none := (Fintype.equivFin _).trans Equiv.ulift.symm
  let e : Basis H V ≃ Basis (spin H V) {none} := {
    toFun := fun ψ i => by
      rcases i with ⟨i, hi⟩
      have : i = none := Finset.mem_singleton.mp hi
      subst i
      exact enc ψ
    invFun := fun ψ => enc.symm (ψ ⟨none,Finset.mem_singleton_self _⟩)
    left_inv := fun ψ => enc.symm_apply_apply ψ
    right_inv := by
      intro ψ
      funext i
      rcases i with ⟨i,hi⟩
      have : i = none := Finset.mem_singleton.mp hi
      subst i
      exact enc.apply_symm_apply _ }
  exact e.trans (relabelEqualSites (spin H V) he.symm)

def state (σ : QState (Basis H V)) : QState (Basis (spin H V) (whole V)) :=
  relabel (split (H := spin H V) (physical_subset V)).symm
    (relabel (Equiv.prodCongr (physicalBasis H V V) (purifierBasis H V))
      (relabel (Equiv.prodComm _ _) σ.purification))

theorem pure (σ : QState (Basis H V)) : IsPure (state H σ) :=
  ((show IsPure σ.purification from ⟨purificationVector _,rfl⟩).relabel _).relabel _ |>.relabel _

theorem physical_marginal (σ : QState (Basis H V)) :
    restrictState (H := spin H V) (physical_subset V) (state H σ) = relabel (physicalBasis H V V) σ := by
  let f := Equiv.prodCongr (physicalBasis H V V) (purifierBasis H V)
  let K := split (H := spin H V) (physical_subset V)
  change (QChannel.traceRight _ _).mapState ((QChannel.reindex K).mapState
    ((QChannel.reindex K.symm).mapState (relabel f (relabel (Equiv.prodComm _ _) σ.purification)))) = _
  rw [show ∀ ζ, (QChannel.reindex K).mapState ((QChannel.reindex K.symm).mapState ζ) = ζ
    from fun ζ => QState.ext (reindex_inverse_apply K ζ.val)]
  have he : relabel (Equiv.prodComm _ _) (relabel f (relabel (Equiv.prodComm _ _) σ.purification)) =
      relabel (Equiv.prodCongr (purifierBasis H V) (physicalBasis H V V)) σ.purification := rfl
  change (QChannel.traceLeft _ _).mapState
    (relabel (Equiv.prodComm _ _) (relabel f (relabel (Equiv.prodComm _ _) σ.purification))) = _
  rw [he,traceLeft_factorCoordinates]
  exact congrArg (relabel (physicalBasis H V V)) (QState.ext
    ((QChannel.traceLeft_apply _).trans (canonicalPurification_marginal σ)))

end PurifiedHost
end ExtendibilityPaper.SectionNine
