import ExtendibilityPaper.SectionNine.MixedReverseHost
import ExtendibilityPaper.Quantum.CircuitInvarianceFinite

/-! A physical gate relabeled onto the original spin factors of a purified host. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 1024
namespace ExtendibilityPaper.SectionNine
open Matrix FiniteSystem FiniteLocalAxioms FiniteLocalAxioms.CircuitInvariance
open MarkovTensor
variable {Ω : Type*} [DecidableEq Ω] {S V : Finset Ω}
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

private theorem restriction_equal {S T : Finset Ω} (e : S = T) (h : T ⊆ S) (X : Operator (Basis H S)) :
    (restriction h).toLinearMap X = (QChannel.reindex (relabelEqualSites H e)).toLinearMap X := by
  subst T
  exact restriction_self X

def spectatorSplit (h : S ⊆ V) : Basis H V ≃ Basis H (V \ S) × Basis H S :=
  (split h).trans (Equiv.prodComm _ _)

/-- In exterior–support coordinates the physical gate is the identity tensored
with its local channel. -/
theorem gateChannel_tensor (h : S ⊆ V) (R : QChannel (Basis H S) (Basis H S))
    (X : Operator (Basis H V)) :
    (QChannel.reindex (spectatorSplit h)).toLinearMap ((gateChannel h R).toLinearMap X) =
      (R.ancilla (Basis H (V \ S))).toLinearMap ((QChannel.reindex (spectatorSplit h)).toLinearMap X) := by
  let e := Finset.sdiff_union_of_subset h
  let d : Disjoint (V \ S) S := Finset.sdiff_disjoint
  let K := relabelEqualSites H e.symm
  let L := unionSplit (H := H) d
  have he : K.trans L = spectatorSplit h := by ext x <;> rfl
  have hK (Y : Operator (Basis H (V \ S ∪ S))) :
      (QChannel.reindex (spectatorSplit h)).toLinearMap
        ((restriction (subset_sdiff_union' h)).toLinearMap Y) = (QChannel.reindex L).toLinearMap Y := by
    rw [← he,restriction_equal e]
    change (QChannel.reindex L).toLinearMap ((QChannel.reindex K).toLinearMap
      ((QChannel.reindex K.symm).toLinearMap Y)) = _
    rw [reindex_inverse_apply]
  rw [gateChannel_apply,hK,extendOnUnion_tensor,restriction_equal e.symm]
  apply congrArg (R.ancilla (Basis H (V \ S))).toLinearMap
  exact congrArg (fun F => (QChannel.reindex F).toLinearMap X) he

namespace PurifiedHost

private theorem conjugate_inverse {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (e : A ≃ B) (R T : QChannel A A) (h : ∀ X, T.toLinearMap (R.toLinearMap X) = X)
    (X : Operator B) : (QChannel.relabel e e T).toLinearMap ((QChannel.relabel e e R).toLinearMap X) = X := by
  simp only [QChannel.relabel_apply]
  have hx := reindex_inverse_apply e.symm (R.toLinearMap ((QChannel.reindex e.symm).toLinearMap X))
  simp only [Equiv.symm_symm] at hx
  rw [hx,h,reindex_inverse_apply]

def gate (g : Gate H V) : Gate (spin H V) (whole V) where
  supp := sites g.supp
  supp_subset := (Finset.image_subset_image g.supp_subset).trans (physical_subset V)
  fwd := QChannel.relabel (physicalBasis H V g.supp) (physicalBasis H V g.supp) g.fwd
  bwd := QChannel.relabel (physicalBasis H V g.supp) (physicalBasis H V g.supp) g.bwd
  bwd_fwd := conjugate_inverse _ _ _ g.bwd_fwd
  fwd_bwd := conjugate_inverse _ _ _ g.fwd_bwd

private theorem ancilla_conjugate {D D' A A' : Type*} [Fintype D] [DecidableEq D]
    [Fintype D'] [DecidableEq D'] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    (d : D ≃ D') (e : A ≃ A') (R : QChannel A A) (X : Operator (D × A)) :
    ((QChannel.relabel e e R).ancilla D').toLinearMap
      ((QChannel.reindex (Equiv.prodCongr d e)).toLinearMap X) =
    (QChannel.reindex (Equiv.prodCongr d e)).toLinearMap ((R.ancilla D).toLinearMap X) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  change R.toLinearMap _ (e.symm i) (e.symm j) = R.toLinearMap _ (e.symm i) (e.symm j)
  apply congrArg (fun m : Operator A => R.toLinearMap m (e.symm i) (e.symm j))
  ext x y
  change X (d.symm a,e.symm (e x)) (d.symm b,e.symm (e y)) = _
  simp only [Equiv.symm_apply_apply]
  rfl

/-- A physical gate acts identically on the old host after its site embedding. -/
theorem gate_image (g : Gate H V) (X : Operator (Basis H V)) :
    (gateChannel (Finset.image_subset_image g.supp_subset) (gate g).fwd).toLinearMap
        ((QChannel.reindex (physicalBasis H V V)).toLinearMap X) =
      (QChannel.reindex (physicalBasis H V V)).toLinearMap (g.act.toLinearMap X) := by
  let hs := g.supp_subset
  let ht := Finset.image_subset_image (f := some) hs
  let e := imageSiteEquiv some (Option.some_injective Ω) V
  let spinEquiv := fun i : V => Equiv.refl (H i.val)
  let hm := image_mem_iff some (Option.some_injective Ω) V g.supp
  let d := discardBasisEquiv (H' := spin H V) e spinEquiv hm
  let k := physicalBasis H V g.supp
  let F := physicalBasis H V V
  have he : F.trans (spectatorSplit ht) = (spectatorSplit hs).trans (Equiv.prodCongr d k) := by
    suffices hi : (F.trans (spectatorSplit ht)).symm =
        ((spectatorSplit hs).trans (Equiv.prodCongr d k)).symm from congrArg Equiv.symm hi
    apply Equiv.ext
    intro ⟨z,x⟩
    change F.symm (paste ht x z) = paste hs (k.symm x) (d.symm z)
    have h := relabelBasis_symm_paste (H' := spin H V) e spinEquiv hs ht hm x z
    have hk : subsetBasisEquiv (H' := spin H V) e spinEquiv hs ht hm = k :=
      subsetBasisEquiv_image (H' := spin H V) some (Option.some_injective Ω) hs
    rw [hk] at h
    exact h
  have htensor (Z : Operator (Basis H V)) :
      (QChannel.reindex (spectatorSplit ht)).toLinearMap ((QChannel.reindex F).toLinearMap Z) =
      (QChannel.reindex (Equiv.prodCongr d k)).toLinearMap
        ((QChannel.reindex (spectatorSplit hs)).toLinearMap Z) :=
    congrArg (fun e' => (QChannel.reindex e').toLinearMap Z) he
  apply reindex_injective (spectatorSplit ht)
  rw [gateChannel_tensor, htensor,htensor]
  change _ = (QChannel.reindex (Equiv.prodCongr d k)).toLinearMap
    ((QChannel.reindex (spectatorSplit hs)).toLinearMap ((gateChannel hs g.fwd).toLinearMap X))
  rw [gateChannel_tensor]
  exact ancilla_conjugate d k g.fwd _

/-- Evolving the enlarged host agrees on the old sites with the genuine gate
on the physical marginal. -/
theorem gate_marginal (g : Gate H V) (ψ : QState (Basis (spin H V) (whole V)))
    (σ : QState (Basis H V))
    (hψ : restrictState (physical_subset V) ψ = relabel (physicalBasis H V V) σ) :
    restrictState (physical_subset V) ((gate g).apply ψ) = relabel (physicalBasis H V V) (g.apply σ) := by
  apply QState.ext
  change (restriction _).toLinearMap ((gateChannel _ (gate g).fwd).toLinearMap ψ.val) = _
  rw [gateChannel_restrict_contains (gate g).supp_subset (gate g).fwd (physical_subset V)
    (Finset.image_subset_image g.supp_subset)]
  rw [show (restriction (physical_subset V)).toLinearMap ψ.val = _ from congrArg QState.val hψ]
  exact gate_image g σ.val

end PurifiedHost
end ExtendibilityPaper.SectionNine
