import ExtendibilityPaper.SectionNine.ShorteningFactors

/-! Finite-site computations for shortening a cap-truncated seed and the
physical tube. Matching uses equal finite supports and basis labelings. -/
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
variable (f : Factors H D Z X) (old : Factors H A Z B) (cut : A ≃ D × E)

def cutLabels : (A × Z) ≃ (D × Z) × E where
  toFun y := (((cut y.1).1,y.2),(cut y.1).2)
  invFun y := (cut.symm (y.1.1,y.2),y.1.2)
  left_inv y := by rcases y with ⟨a,z⟩; simp
  right_inv y := by rcases y with ⟨⟨d,z⟩,e⟩; simp

/-- Retaining the proximal piece of the elongated endpoint is precisely
the indicated partial trace of the original transported witness. -/
theorem cap_on_seed {S V : Finset Ω} (hV : old.support ⊆ V)
    (hs : old.leftSites = f.leftSites ∪ S) (hd : Disjoint f.leftSites S)
    (e : Basis H S ≃ E) (labels : old.leftCoordinates'.trans (cutLabels cut) =
      (basisCast hs).trans ((unionSplit hd).trans (f.leftCoordinates'.prodCongr e)))
    (τ : QState (Basis H V)) :
    (capOperation (Z := Z) cut).mapState ((QChannel.traceRight (Z × A) B).mapState
      (TransportedSeed.truncate old hV τ)) =
    (QChannel.reindex f.leftCoordinates').mapState (restrictState
      ((show f.leftSites ⊆ old.leftSites from hs ▸ Finset.subset_union_left).trans (old.left_subset.trans hV)) τ) := by
  rw [TransportedSeed.truncate_protected]
  let m := (restriction (H := H) (old.left_subset.trans hV)).toLinearMap τ.val
  apply QState.ext
  change partialTraceRight ((QChannel.reindex (old.leftCoordinates'.trans (cutLabels cut))).toLinearMap m) = _
  rw [labels]
  have hh := split_readout hd f.leftCoordinates' e ((QChannel.reindex (basisCast hs)).toLinearMap m)
  change partialTraceRight ((QChannel.reindex ((unionSplit hd).trans (f.leftCoordinates'.prodCongr e))).toLinearMap
    ((QChannel.reindex (basisCast hs)).toLinearMap m)) = _
  rw [←hh,restriction_basisCast hs (show f.leftSites ⊆ old.leftSites from hs ▸ Finset.subset_union_left)]
  exact congrArg (QChannel.reindex f.leftCoordinates').toLinearMap (restriction_comp _ _ τ.val)

theorem leftPatch_on_seed {S V W : Finset Ω} (hV : old.support ⊆ V)
    (hs : old.leftSites = f.leftSites ∪ S) (hd : Disjoint f.leftSites S)
    (e : Basis H S ≃ E) (labels : old.leftCoordinates'.trans (cutLabels cut) =
      (basisCast hs).trans ((unionSplit hd).trans (f.leftCoordinates'.prodCongr e)))
    (τ : QState (Basis H V)) (hW : W ⊆ f.leftSites) :
    (leftPatch f cut hW).mapState ((QChannel.traceRight (Z × A) B).mapState
      (TransportedSeed.truncate old hV τ)) = restrictState
      ((hW.trans (show f.leftSites ⊆ old.leftSites from hs ▸ Finset.subset_union_left)).trans (old.left_subset.trans hV)) τ := by
  simp only [leftPatch,QChannel.mapState_comp,cap_on_seed f old cut hV hs hd e labels]
  have inv (σ : QState (Basis H f.leftSites)) :
      (QChannel.reindex f.leftCoordinates'.symm).mapState ((QChannel.reindex f.leftCoordinates').mapState σ) = σ :=
    QState.ext (reindex_inverse_apply f.leftCoordinates'.symm _)
  rw [inv]
  exact restrictState_trans _ _ _

/-- Coordinates of the entire elongated physical input, including the bend. -/
def rawLabels {I J : Finset Ω} (h : Disjoint I J) (u : Basis H I ≃ D)
    (v : Basis H J ≃ E × B × C) : Basis H (I ∪ J) ≃ A × B × C :=
  ((unionSplit h).trans (u.prodCongr v)).trans
    ((Equiv.prodAssoc D E (B × C)).symm.trans (cut.symm.prodCongr (Equiv.refl _)))

/-- Feed the distal physical channel its retained raw sites. -/
def feedDistal {J K L : Finset Ω} (v : Basis H J ≃ E × B × C) (h : K ⊆ J)
    (T : QChannel (Basis H K) (Basis H L)) : QChannel (E × B × C) (Basis H L) :=
  T.comp ((restriction h).comp (QChannel.reindex v.symm))

def siteJoint (g : GlobalState H) {I J : Finset Ω} (h : Disjoint I J) :=
  relabel (unionSplit h) (g.state (I ∪ J))

/-- A channel compiled on the distal sites can be run on a larger raw
tube after first discarding unwanted spins. The proximal/distal reference
joint state is then the global marginal on the final two site sets. -/
theorem tube_on_global (g : GlobalState H) {I J K L : Finset Ω} (hj : Disjoint I J)
    (hl : Disjoint I L) (hk : K ⊆ J) (u : Basis H I ≃ D) (v : Basis H J ≃ E × B × C)
    (T : QChannel (Basis H K) (Basis H L))
    (hT : (T.ancilla (Basis H I)).mapState (siteJoint g (hj.mono_right hk)) =
      siteJoint g hl) :
    (tubeOperation cut (feedDistal v hk T)).mapState
      (relabel (rawLabels cut hj u v) (g.state (I ∪ J))) =
    relabel ((unionSplit hl).trans (u.prodCongr (Equiv.refl _))) (g.state (I ∪ L)) := by
  let a := siteJoint g hj
  let t := (feedDistal v hk T).ancilla D
  let b := Equiv.prodCongr u v
  let k := (cut.prodCongr (Equiv.refl (B × C))).trans (Equiv.prodAssoc D E (B × C))
  have hk' : (rawLabels cut hj u v).trans k = (unionSplit hj).trans b := by
    apply Equiv.ext
    intro x
    change ((cut (cut.symm (_, _))).1,(cut (cut.symm (_, _))).2,_) = _
    simp only [Equiv.apply_symm_apply]
    rfl
  have hc : (tubeOperation cut (feedDistal v hk T)).mapState
      (relabel (rawLabels cut hj u v) (g.state (I ∪ J))) = t.mapState (relabel b a) := by
    change (t.comp (QChannel.reindex k)).mapState _ = _
    rw [QChannel.mapState_comp]
    have hbase : (QChannel.reindex k).mapState (relabel (rawLabels cut hj u v) (g.state (I ∪ J))) = relabel b a := by
      change relabel ((rawLabels cut hj u v).trans k) (g.state (I ∪ J)) = _
      rw [hk']
      rfl
    exact congrArg t.mapState hbase
  rw [hc]
  have hK : ((restriction (H := H) hk).ancilla (Basis H I)).mapState a =
      siteJoint g (hj.mono_right hk) := by
    dsimp only [a,siteJoint]
    rw [←g.consistent (Finset.union_subset_union (Finset.Subset.refl I) hk)]
    exact QState.ext (restriction_union_subregion hj hk _).symm
  have ht := (congrArg (T.ancilla (Basis H I)).mapState hK).trans hT
  apply QState.ext
  ext ⟨i,l⟩ ⟨j,l'⟩
  have hx := congrFun (congrFun (congrArg QState.val ht) (u.symm i,l)) (u.symm j,l')
  change T.toLinearMap ((restriction hk).toLinearMap ((QChannel.reindex v.symm).toLinearMap
    (bipartiteBlock (relabel b a).val i j))) l l' = _
  let M := bipartiteBlock a.val (u.symm i) (u.symm j)
  have he : (QChannel.reindex v.symm).toLinearMap (bipartiteBlock (relabel b a).val i j) = M := by
    exact reindex_inverse_apply v.symm M
  exact (congrArg (fun N => T.toLinearMap ((restriction hk).toLinearMap N) l l') he).trans hx
end ExtendibilityPaper.SectionNine.Retraction
