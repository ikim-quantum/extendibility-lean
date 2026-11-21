import ExtendibilityPaper.SectionNine.ReverseMonotonicity
import ExtendibilityPaper.Quantum.TensorProductExtendible

/-! Reverse recovery under independent relabeling of its four physical
factors. The purifier may have any dimension and its coordinates can
change independently. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace ExtendibilityPaper.SectionNine
open Matrix MarkovTensor LocalPurifiabilityEntropy
open scoped ComplexOrder

variable {A B C D E A' B' C' D' E' : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
variable [Fintype C'] [DecidableEq C'] [Fintype D'] [DecidableEq D'] [Fintype E'] [DecidableEq E']

abbrev factorCoordinates (b : B ≃ B') (c : C ≃ C') (d : D ≃ D') (e : E ≃ E') :=
  Equiv.prodCongr b (Equiv.prodCongr c (Equiv.prodCongr d e))

theorem traceLeft_factorCoordinates (a : A ≃ A') (b : B ≃ B') (σ : QState (A × B)) :
    (QChannel.traceLeft A' B').mapState (relabel (Equiv.prodCongr a b) σ) =
      relabel b ((QChannel.traceLeft A B).mapState σ) := by
  apply QState.ext
  change (QChannel.traceLeft A' B').toLinearMap _ = (QChannel.reindex b).toLinearMap
    ((QChannel.traceLeft A B).toLinearMap _)
  rw [QChannel.traceLeft_apply,QChannel.traceLeft_apply]
  ext i j
  exact Equiv.sum_comp a.symm (fun z => σ.val (z,b.symm i) (z,b.symm j))

private theorem double_sum {I J I' J' : Type*} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    (i : I' ≃ I) (j : J' ≃ J) (f : I → J → ℂ) :
    (∑ x : I', ∑ y : J', f (i x) (j y)) = ∑ x : I, ∑ y : J, f x y :=
  (Finset.sum_congr rfl (fun x _ => Equiv.sum_comp j (f (i x)))).trans
    (Equiv.sum_comp i (fun x => ∑ y, f x y))

theorem readBE_factorCoordinates (b : B ≃ B') (c : C ≃ C') (d : D ≃ D') (e : E ≃ E')
    (X : Operator (B × C × D × E)) :
    readBE.toLinearMap ((QChannel.reindex (factorCoordinates b c d e)).toLinearMap X) =
      (QChannel.reindex (Equiv.prodCongr b e)).toLinearMap (readBE.toLinearMap X) := by
  ext ⟨i,z⟩ ⟨j,z'⟩
  change _ = readBE.toLinearMap X (b.symm i,e.symm z) (b.symm j,e.symm z')
  rw [TensorExtendible.readBE_apply,TensorExtendible.readBE_apply]
  change (∑ x : C', ∑ y : D', X (b.symm i,c.symm x,d.symm y,e.symm z)
    (b.symm j,c.symm x,d.symm y,e.symm z')) = _
  exact double_sum c.symm d.symm (fun x y => X (b.symm i,x,y,e.symm z) (b.symm j,x,y,e.symm z'))

theorem readBC_factorCoordinates (b : B ≃ B') (c : C ≃ C') (d : D ≃ D') (e : E ≃ E')
    (X : Operator (B × C × D × E)) :
    readBC.toLinearMap ((QChannel.reindex (factorCoordinates b c d e)).toLinearMap X) =
      (QChannel.reindex (Equiv.prodCongr b c)).toLinearMap (readBC.toLinearMap X) := by
  ext ⟨i,z⟩ ⟨j,z'⟩
  change _ = readBC.toLinearMap X (b.symm i,c.symm z) (b.symm j,c.symm z')
  rw [TensorExtendible.readBC_apply,TensorExtendible.readBC_apply]
  change (∑ x : D', ∑ y : E', X (b.symm i,c.symm z,d.symm x,e.symm y)
    (b.symm j,c.symm z',d.symm x,e.symm y)) = _
  exact double_sum d.symm e.symm (fun x y => X (b.symm i,c.symm z,x,y) (b.symm j,c.symm z',x,y))

/-- Exchange of the purifier and C identifies reverse recovery on this
purification with ordinary local recovery of the other marginal. -/
theorem reverseRecoveryOn_iff_swapped (ψ : QState (A × B × C × D × E)) (hψ : IsPure ψ) :
    ReverseRecoveryOn ψ ↔ LocallyRecoverable
      ((QChannel.traceLeft C _).mapState (relabel swapAC ψ)) readBE readBC :=
  (PureReferenceRecovery.locallyRecoverable_iff_on_pure_extension
    _ readBE readBC (relabel swapAC ψ) (hψ.relabel _) (QChannel.traceLeft_apply _).symm).symm

theorem reverseRecoveryOn_relabel (a : A ≃ A') (b : B ≃ B') (c : C ≃ C') (d : D ≃ D') (e : E ≃ E')
    (ψ : QState (A × B × C × D × E)) (hψ : IsPure ψ) (h : ReverseRecoveryOn ψ) :
    ReverseRecoveryOn (relabel (Equiv.prodCongr a (factorCoordinates b c d e)) ψ) := by
  apply (reverseRecoveryOn_iff_swapped _ (hψ.relabel _)).mpr
  have he : relabel swapAC (relabel (Equiv.prodCongr a (factorCoordinates b c d e)) ψ) =
      relabel (Equiv.prodCongr c (factorCoordinates b a d e)) (relabel swapAC ψ) := by
    ext ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩
    rfl
  rw [he,traceLeft_factorCoordinates]
  exact ((reverseRecoveryOn_iff_swapped ψ hψ).mp h).relabel_of_naturality
    (factorCoordinates b a d e) (Equiv.prodCongr b e) (Equiv.prodCongr b a) readBE readBC
    (readBE_factorCoordinates b a d e) (readBC_factorCoordinates b a d e)

theorem ReverseExtendible.relabel (b : B ≃ B') (c : C ≃ C') (d : D ≃ D') (e : E ≃ E')
    {σ : QState (B × C × D × E)} (h : ReverseExtendible σ) :
    ReverseExtendible (MarkovTensor.relabel (factorCoordinates b c d e) σ) := by
  let a := Equiv.refl (B × C × D × E)
  let f := factorCoordinates b c d e
  let φ := MarkovTensor.relabel (Equiv.prodCongr a f) σ.purification
  have hp : IsPure σ.purification := ⟨purificationVector _, rfl⟩
  have hm : (QChannel.traceLeft _ _).mapState φ = MarkovTensor.relabel f σ := by
    rw [show φ = MarkovTensor.relabel (Equiv.prodCongr a f) σ.purification from rfl,
      traceLeft_factorCoordinates]
    exact congrArg (MarkovTensor.relabel f) (QState.ext ((QChannel.traceLeft_apply _).trans
      (canonicalPurification_marginal σ)))
  apply (reverseExtendible_iff_on_purification _ φ (hp.relabel _) _).mpr
  · exact reverseRecoveryOn_relabel a b c d e σ.purification hp h
  · exact (QChannel.traceLeft_apply _).symm.trans (congrArg QState.val hm)

theorem reverseExtendible_relabel_iff (b : B ≃ B') (c : C ≃ C') (d : D ≃ D') (e : E ≃ E')
    (σ : QState (B × C × D × E)) :
    ReverseExtendible (relabel (factorCoordinates b c d e) σ) ↔ ReverseExtendible σ := by
  refine ⟨?_,fun h => h.relabel b c d e⟩
  intro h
  have hh := h.relabel b.symm c.symm d.symm e.symm
  have he := QChannel.reindex_symm_mapState (factorCoordinates b c d e) σ
  exact he ▸ hh

theorem state_relabel_trans (f : A ≃ B) (g : B ≃ C) (ρ : QState A) :
    relabel g (relabel f ρ) = relabel (f.trans g) ρ := rfl

end ExtendibilityPaper.SectionNine
