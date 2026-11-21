import ExtendibilityPaper.SectionNine.ShorteningPatches
import ExtendibilityPaper.SectionNine.SeedReadouts

/-! Readouts of the full bridge after a channel on the distal sites. The
proximal endpoint may be only a subsystem of the elongated weak link. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace ExtendibilityPaper.SectionNine.Retraction
open FiniteSystem DoubledReadoutRecovery MarkovTensor Matrix
variable {Ω : Type*} [DecidableEq Ω] {H : Ω → Type*}
    [∀ j, Fintype (H j)] [∀ j, DecidableEq (H j)]
variable {A B C D E X Z : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z]
variable (f : Factors H D Z X) (cut : A ≃ D × E) (T : QChannel (E × B × C) X)

private def splitCap : ((Z × A) × B × C) ≃ ((D × Z) × E × B × C) where
  toFun y := (((cut y.1.2).1,y.1.1),(cut y.1.2).2,y.2)
  invFun y := ((y.1.2,cut.symm (y.1.1,y.2.1)),y.2.2)
  left_inv y := by rcases y with ⟨⟨z,a⟩,v⟩; simp
  right_inv y := by rcases y with ⟨⟨d,z⟩,e,v⟩; simp

def tubeOperation : QChannel (A × B × C) (D × X) :=
  (T.ancilla D).comp (QChannel.reindex ((cut.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))

def capOperation : QChannel (Z × A) (D × Z) :=
  (QChannel.traceRight (D × Z) E).comp (QChannel.reindex
    (((Equiv.refl Z).prodCongr cut).trans
      ((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodComm _ _).prodCongr (Equiv.refl _)))))

/-- Tensor the distal shortening with the identity on the outside and
retained endpoint, then put the result in the target occurrence basis. -/
def assemble {V : Finset Ω} (hV : V ⊆ f.support) :
    QChannel ((Z × A) × B × C) (Basis H V) :=
  (restriction hV).comp ((QChannel.reindex f.coordinates.symm).comp
    ((T.ancilla (D × Z)).comp (QChannel.reindex (splitCap (Z := Z) cut))))

private theorem left_block (m : Operator ((Z × A) × B × C)) :
    (f.leftReadout (Finset.Subset.refl _)).toLinearMap
      ((assemble f cut T (Finset.Subset.refl _)).toLinearMap m) =
      (capOperation (Z := Z) cut).toLinearMap (partialTraceRight m) := by
  rw [f.leftReadout_eq]
  simp only [assemble,QChannel.comp,LinearMap.comp_apply,restriction_self_linearMap,LinearMap.id_apply,
    reindex_inverse_apply,ancilla_traceRight]
  ext ⟨d,z⟩ ⟨d',z'⟩
  change (∑ y : E × B × C, m ((z,cut.symm (d,y.1)),y.2) ((z',cut.symm (d',y.1)),y.2)) =
    ∑ e : E, ∑ y : B × C, m ((z,cut.symm (d,e)),y) ((z',cut.symm (d',e)),y)
  exact Fintype.sum_prod_type _

private theorem right_block (m : Operator ((Z × A) × B × C)) :
    (f.rightReadout (Finset.Subset.refl _)).toLinearMap
      ((assemble f cut T (Finset.Subset.refl _)).toLinearMap m) =
      (tubeOperation cut T).toLinearMap ((removeOutside Z A (B × C)).toLinearMap m) := by
  rw [f.rightReadout_eq]
  simp only [assemble,QChannel.comp,LinearMap.comp_apply,restriction_self_linearMap,LinearMap.id_apply]
  ext ⟨d,x⟩ ⟨d',x'⟩
  let N := (T.ancilla (D × Z)).toLinearMap ((QChannel.reindex (splitCap cut)).toLinearMap m)
  change (∑ z : Z, N (f.coordinates (f.coordinates.symm ((d,z),x)))
    (f.coordinates (f.coordinates.symm ((d',z),x')))) = _
  simp only [Equiv.apply_symm_apply]
  let M (z : Z) : Operator (E × B × C) := fun i j =>
    m ((z,cut.symm (d,i.1)),i.2) ((z,cut.symm (d',j.1)),j.2)
  change (∑ z : Z, T.toLinearMap (M z) x x') = T.toLinearMap _ x x'
  rw [← Matrix.sum_apply,← map_sum]
  apply congrArg (fun N => T.toLinearMap N x x')
  ext i j
  simp only [Matrix.sum_apply]
  change (∑ z : Z, m ((z,cut.symm (d,i.1)),i.2) ((z,cut.symm (d',j.1)),j.2)) =
    (removeOutside Z A (B × C)).toLinearMap m (cut.symm (d,i.1),i.2) (cut.symm (d',j.1),j.2)
  rfl

private theorem subread {V W : Finset Ω} (hV : V ⊆ f.support) (hW : W ⊆ V)
    (m : Operator ((Z × A) × B × C)) :
    (restriction hW).toLinearMap ((assemble f cut T hV).toLinearMap m) =
      (restriction (hW.trans hV)).toLinearMap ((assemble f cut T (Finset.Subset.refl _)).toLinearMap m) := by
  simp only [assemble,QChannel.comp,LinearMap.comp_apply,restriction_self_linearMap,LinearMap.id_apply,restriction_comp]

def leftPatch {W : Finset Ω} (h : W ⊆ f.leftSites) : QChannel (Z × A) (Basis H W) :=
  (restriction h).comp ((QChannel.reindex f.leftCoordinates'.symm).comp (capOperation cut))

def rightPatch {W : Finset Ω} (h : W ⊆ f.rightSites) : QChannel (A × B × C) (Basis H W) :=
  (restriction h).comp ((QChannel.reindex f.rightCoordinates'.symm).comp (tubeOperation cut T))

theorem assemble_left {V W : Finset Ω} (hV : V ⊆ f.support) (hW : W ⊆ V) (h : W ⊆ f.leftSites) :
    (restriction hW).comp (assemble f cut T hV) =
      (leftPatch f cut h).comp (QChannel.traceRight (Z × A) (B × C)) := by
  apply QChannel.ext; apply LinearMap.ext; intro m
  change (restriction _).toLinearMap ((assemble _ _ _ _).toLinearMap m) = _
  rw [subread f cut T hV hW,←restriction_comp f.left_subset h]
  apply congrArg (restriction (H := H) h).toLinearMap
  have hh := congrArg (QChannel.reindex f.leftCoordinates'.symm).toLinearMap (left_block f cut T m)
  simp only [Factors.leftReadout,QChannel.comp,LinearMap.comp_apply] at hh
  exact (reindex_inverse_apply f.leftCoordinates'.symm _).symm.trans hh

theorem assemble_right {V W : Finset Ω} (hV : V ⊆ f.support) (hW : W ⊆ V) (h : W ⊆ f.rightSites) :
    (restriction hW).comp (assemble f cut T hV) =
      (rightPatch f cut T h).comp (removeOutside Z A (B × C)) := by
  apply QChannel.ext; apply LinearMap.ext; intro m
  change (restriction _).toLinearMap ((assemble _ _ _ _).toLinearMap m) = _
  rw [subread f cut T hV hW,←restriction_comp f.right_subset h]
  apply congrArg (restriction (H := H) h).toLinearMap
  have hh := congrArg (QChannel.reindex f.rightCoordinates'.symm).toLinearMap (right_block f cut T m)
  simp only [Factors.rightReadout,QChannel.comp,LinearMap.comp_apply] at hh
  exact (reindex_inverse_apply f.rightCoordinates'.symm _).symm.trans hh

end ExtendibilityPaper.SectionNine.Retraction
