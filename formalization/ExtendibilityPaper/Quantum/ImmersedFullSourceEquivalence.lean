import ExtendibilityPaper.Quantum.ImmersedSourcePullback

/-!
# Full states under a bijective physical source inclusion

A geometric reparametrization of an immersed source gives an actual tensor
equivalence. It transports positive joint states and commutes with literal
subsource readouts, without identifying different physical sheets.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.ImmersedConstraints.SourceEmbedding
open FiniteSystem
universe u v w z
variable {E : Type u} [MetricSpace E]
variable {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable {Q : Type z} [TopologicalSpace Q] [CompactSpace Q]
variable {s : Source H P} {t : Source H Q}
variable (e : SourceEmbedding s t) (he : Function.Surjective e.map)

include he in
omit [CompactSpace P] in
private theorem image_univ_sites : t.regionSites (e.map '' Set.univ) = t.allSites := by
  rw [Set.image_univ,he.range_eq,t.regionSites_univ]

/-- Every source occurrence is retained, even when several occurrences
have the same physical label. -/
def fullBasisEquiv : s.FullBasis ≃ t.FullBasis :=
  cast (by simp only [Source.RegionBasis,s.regionSites_univ,image_univ_sites e he,Source.FullBasis])
    (e.basisEquiv Set.univ)

def fullToTarget : QChannel s.FullBasis t.FullBasis :=
  QChannel.reindex (fullBasisEquiv e he)

def fullFromTarget : QChannel t.FullBasis s.FullBasis :=
  QChannel.reindex (fullBasisEquiv e he).symm

theorem fullFromTarget_fullToTarget (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × s.FullBasis)) :
    ((fullFromTarget e he).ancilla A).mapState (((fullToTarget e he).ancilla A).mapState ρ) = ρ := by
  apply QState.ext
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (reindex_inverse_apply (fullBasisEquiv e he).symm
    (Matrix.bipartiteBlock ρ.val a b)) x) y

theorem fullToTarget_fullFromTarget (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × t.FullBasis)) :
    ((fullToTarget e he).ancilla A).mapState (((fullFromTarget e he).ancilla A).mapState ρ) = ρ := by
  apply QState.ext
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (reindex_inverse_apply (fullBasisEquiv e he)
    (Matrix.bipartiteBlock ρ.val a b)) x) y

private theorem restriction_reindex_cast
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (K : α → Type*) (L : β → Type*) [∀i,Fintype (K i)] [∀i,DecidableEq (K i)]
    [∀i,Fintype (L i)] [∀i,DecidableEq (L i)]
    {a a' v : Finset α} {b b' w : Finset β}
    (ha : a = a') (hb : b = b') (hv : v ⊆ a) (hw : w ⊆ b)
    (f : Basis K a ≃ Basis L b) (g : Basis K v ≃ Basis L w)
    (hf : ∀ X : Operator (Basis K a),
      (restriction (H:=L) hw).toLinearMap ((QChannel.reindex f).toLinearMap X) =
        (QChannel.reindex g).toLinearMap ((restriction (H:=K) hv).toLinearMap X))
    (X : Operator (Basis K a')) :
    (restriction (H:=L) (hb ▸ hw)).toLinearMap
        ((QChannel.reindex (cast (by rw [ha,hb]) f)).toLinearMap X) =
      (QChannel.reindex g).toLinearMap ((restriction (H:=K) (ha ▸ hv)).toLinearMap X) := by
  cases ha
  cases hb
  exact hf X

set_option maxHeartbeats 1600000 in
/-- Full reparametrization commutes with the actual occurrence partial trace. -/
theorem readout_fullToTarget (V : Set P) (X : Operator s.FullBasis) :
    (t.readout (e.map '' V)).toLinearMap ((fullToTarget e he).toLinearMap X) =
      (e.toTarget V).toLinearMap ((s.readout V).toLinearMap X) := by
  exact restriction_reindex_cast s.localBasis t.localBasis
    s.regionSites_univ (image_univ_sites e he)
    (s.regionSites_mono (Set.subset_univ V))
    (t.regionSites_mono (Set.image_mono (Set.subset_univ V)))
    (e.basisEquiv Set.univ) (e.basisEquiv V)
    (fun Y => e.restriction_toTarget (Set.subset_univ V) Y) X

theorem pullback_readout_fullToTarget {V : Set P} {W : Set Q}
    (hVW : e.map '' V ⊆ W) (X : Operator s.FullBasis) :
    (e.pullback hVW).toLinearMap
      ((t.readout W).toLinearMap ((fullToTarget e he).toLinearMap X)) =
    (s.readout V).toLinearMap X := by
  change (e.fromTarget V).toLinearMap
    ((t.restriction hVW).toLinearMap
      ((t.readout W).toLinearMap ((fullToTarget e he).toLinearMap X))) = _
  rw [show (t.restriction hVW).toLinearMap
      ((t.readout W).toLinearMap ((fullToTarget e he).toLinearMap X)) =
      (t.readout (e.map '' V)).toLinearMap ((fullToTarget e he).toLinearMap X) from
        restriction_comp (H:=t.localBasis) (t.regionSites_subset_all W)
          (t.regionSites_mono hVW) _]
  rw [readout_fullToTarget,SourceEmbedding.fromTarget_toTarget]

theorem pullback_readout_fullToTarget_ancilla {V : Set P} {W : Set Q}
    (hVW : e.map '' V ⊆ W) (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × s.FullBasis)) :
    ((e.pullback hVW).ancilla A).mapState
      (((t.readout W).ancilla A).mapState (((fullToTarget e he).ancilla A).mapState ρ)) =
    ((s.readout V).ancilla A).mapState ρ := by
  apply QState.ext
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (pullback_readout_fullToTarget e he hVW
    (Matrix.bipartiteBlock ρ.val a b)) x) y

end ExtendibilityPaper.ImmersedConstraints.SourceEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fullBasisEquiv,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fullFromTarget_fullToTarget,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fullToTarget_fullFromTarget,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.readout_fullToTarget,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_readout_fullToTarget,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_readout_fullToTarget_ancilla] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
